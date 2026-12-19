//! Checked configuration. Identity and admissibility use the original program.
//! A separate checked function specializes the library codecs to the entry type.

pub use prism_common::limits::DEFAULT_STEPS;
use std::collections::BTreeSet;
use std::io;

use super::front::{run_front, FrontRequest};
use super::identity::{layers_of, stdlib_layers};
use super::input::{field, hash_root_identities};
use super::Config;
use crate::core::{contract_digest, CoreFn, ElaboratedCore};
use crate::error::Error;
use crate::eval::{globals, EnvMap, Machine, Rv};
use crate::names::bare_name;
use crate::resolve::{resolve_modules_in, serving_root, Root, SourceBundleArtifactKind};
use crate::sym::Sym;
use crate::syntax::reflect::parse_unit;
use crate::types::{Type, SERIALIZE_CLASS, STABLE_CLASS};
use crate::verify::totality;

const RECIPE_DOMAIN: &str = "prism-config-recipe-v1";
const WIRE: &str = "Wire";
const JSON: &str = "Json";
const CODEC: &str = "prism_config_materialize";

#[derive(Debug)]
pub struct Profile {
    pub entry: String,
    pub recipe: String,
    pub shape: String,
    pub totality: String,
    core: ElaboratedCore,
    codec: Codec,
}

#[derive(Debug)]
pub struct Output {
    pub frame: Vec<u8>,
    pub projection: String,
    pub steps: usize,
    pub codec_steps: usize,
}

#[derive(Debug)]
pub enum Failure {
    Front(Error),
    Profile(String),
    Codec(String),
    Runtime(String),
    Budget { steps: usize, stack: Vec<String> },
}

impl From<Error> for Failure {
    fn from(value: Error) -> Self {
        Self::Front(value)
    }
}

fn closed(ty: &Type) -> bool {
    let mut vars = BTreeSet::new();
    let mut holes = BTreeSet::new();
    ty.free_ty_vars(&mut vars);
    ty.free_row_vars(&mut vars);
    ty.free_exist(&mut holes);
    ty.free_exist_row(&mut holes);
    ty.is_mono() && vars.is_empty() && holes.is_empty()
}

/// # Errors
/// Rejects invalid programs, configuration entries and codecs.
pub fn check(
    src: &str,
    roots: &[Root],
    cfg: &Config,
    entry: &str,
    json_output: bool,
) -> Result<Profile, Failure> {
    let resolved = resolve_modules_in(parse_unit(src)?, roots)?;
    let (program, checked, core) =
        run_front(src, roots, cfg, FrontRequest::IdentityValidated)?.into_elaborated();
    let invalid = |why: &str| Failure::Profile(format!("configuration entry `{entry}` {why}"));
    if !resolved.fns.iter().any(|d| d.name == entry && !d.konst) {
        return Err(invalid("was not found as a function"));
    }
    let decl = checked
        .defs
        .decls
        .iter()
        .find(|d| d.name == entry)
        .ok_or_else(|| invalid("was not found"))?;
    if !decl.params.is_empty()
        || !core
            .fns
            .iter()
            .any(|f| f.name.as_str() == entry && f.params.is_empty())
    {
        return Err(invalid(
            "must be a nullary function without dictionary parameters",
        ));
    }
    if !decl.pure {
        return Err(invalid(&format!(
            "requires a closed empty effect row, inferred {}",
            decl.ty.show()
        )));
    }
    let mut scheme = &decl.ty;
    while let Type::RowForall(_, body) = scheme {
        scheme = body;
    }
    let Type::Fun(_, _, result) = scheme else {
        return Err(invalid("must return a closed monomorphic value"));
    };
    if !closed(result) {
        return Err(invalid("must return a closed monomorphic value"));
    }
    let unsupported = || invalid("must return data deriving (Serialize, Stable)");
    let Type::Con(name, _) = result.as_ref() else {
        return Err(unsupported());
    };
    let data = program
        .types
        .iter()
        .find(|d| d.name == name.as_str())
        .ok_or_else(unsupported)?;
    for class in [STABLE_CLASS, SERIALIZE_CLASS] {
        if !data.deriving.iter().any(|(c, _)| bare_name(c) == class) {
            return Err(unsupported());
        }
    }
    let shape = contract_digest(data);
    let layers = layers_of(&program, &checked, &core)?;
    let hash = layers
        .defs
        .get(&Sym::from(entry))
        .ok_or_else(|| invalid("has no definition identity"))?;
    let mut h = blake3::Hasher::new();
    for part in [
        RECIPE_DOMAIN,
        layers.scheme,
        hash.as_str(),
        layers.root.as_str(),
    ] {
        field(&mut h, part.as_bytes());
    }
    hash_root_identities(&mut h, roots);
    if !roots
        .iter()
        .filter_map(Root::source_bundle_identity)
        .any(|id| id.artifact_kind == SourceBundleArtifactKind::Stdlib)
    {
        field(&mut h, stdlib_layers(cfg)?.root.as_str().as_bytes());
    }
    // The ordered input frame vector is empty for nullary entries.
    field(&mut h, &0_u64.to_le_bytes());
    let recipe = h.finalize().to_hex().to_string();
    let totality = totality::check(&resolved)
        .into_iter()
        .find(|f| f.name == entry)
        .map_or_else(|| "no claim".to_owned(), |f| f.status.badge());

    let codec = prepare_codec(src, roots, cfg, entry, json_output)?;
    Ok(Profile {
        entry: entry.into(),
        recipe,
        shape,
        totality,
        core,
        codec,
    })
}

#[derive(Debug)]
struct Codec {
    name: String,
    core: ElaboratedCore,
}

// The host codec must come from the same standard library the project pinned.
// A local module with the same name cannot establish this Wire contract.
fn require_std(module: &str, roots: &[Root]) -> Result<(), Failure> {
    if let Some(root) = serving_root(module, roots)? {
        if matches!(root, Root::Embedded(_))
            || root
                .source_bundle_identity()
                .is_some_and(|id| id.artifact_kind == SourceBundleArtifactKind::Stdlib)
        {
            return Ok(());
        }
    }
    Err(Failure::Codec(format!(
        "configuration requires the standard library's {module} module"
    )))
}

fn prepare_codec(
    src: &str,
    roots: &[Root],
    cfg: &Config,
    entry: &str,
    json_output: bool,
) -> Result<Codec, Failure> {
    let fresh = |base: &str| {
        let mut name = base.to_owned();
        while src.contains(&name) {
            name.push('_');
        }
        name
    };
    require_std(WIRE, roots)?;
    let wire = fresh("ConfigWire");
    let name = fresh(CODEC);
    let arg = fresh("config_input");
    let (imports, projection) = if json_output {
        require_std(JSON, roots)?;
        let json = fresh("ConfigJson");
        (
            format!("import {JSON} as {json}"),
            format!("{json}.to_json_string(value)"),
        )
    } else {
        (String::new(), "\"\"".into())
    };

    // The unreachable arm fixes the parameter type to the selected function's
    // actual result, including private and imported types. The host supplies the
    // completed value, so no source type rendering or second entry run is needed.
    let wrapped = format!(
        "{src}
import {WIRE} as {wire}
{imports}
fn {name}({arg}) =
  let value = if true then {arg} else {entry}()
  ({wire}.bytes_buf({wire}.wire_encode_stable(value)), {projection})
"
    );
    let (_, facts, core) = run_front(&wrapped, roots, cfg, FrontRequest::IdentityValidated)
        .map_err(|e| Failure::Codec(format!("cannot resolve configuration codecs: {e}")))?
        .into_elaborated();
    if !facts.defs.decls.iter().any(|d| d.name == name && d.pure) {
        return Err(Failure::Codec("configuration codecs must be pure".into()));
    }
    Ok(Codec { name, core })
}

fn call(
    core: &ElaboratedCore,
    name: &str,
    argument: Option<Rv>,
    budget: usize,
) -> Result<(Rv, usize), Failure> {
    let globals = globals(core);
    let function: &CoreFn = globals
        .get(&Sym::from(name))
        .ok_or_else(|| Failure::Runtime(format!("missing function {name}")))?;
    let mut env = EnvMap::default();
    match (&function.params[..], argument) {
        ([], None) => (),
        ([param], Some(value)) => {
            env.insert(*param, value);
        }
        _ => return Err(Failure::Runtime(format!("wrong entry arity for {name}"))),
    }
    let mut out = io::sink();
    let mut input = io::empty();
    let mut machine = Machine::new(&globals, &mut out, &mut input);
    let result = machine
        .bounded_call(function, env, budget)
        .map_err(Failure::Runtime)?;
    let steps = machine.steps_taken();
    match result {
        Ok(value) => Ok((value, steps)),
        Err(stack) => Err(Failure::Budget {
            steps,
            stack: stack.iter().map(ToString::to_string).collect(),
        }),
    }
}

impl Profile {
    /// # Errors
    /// Reports execution, encoding and budget failures.
    pub fn evaluate(&self, budget: usize) -> Result<Output, Failure> {
        let (value, steps) = call(&self.core, &self.entry, None, budget)?;
        let (result, codec_steps) = call(
            &self.codec.core,
            &self.codec.name,
            Some(value),
            DEFAULT_STEPS.max(budget),
        )
        .map_err(|error| match error {
            Failure::Budget { steps, .. } => {
                Failure::Codec(format!("encoding exceeded {steps} steps"))
            }
            Failure::Runtime(message) => Failure::Codec(message),
            other => other,
        })?;
        if let Rv::Tuple(pair) = result {
            if let [Rv::Buf(bytes), Rv::Str(text)] = &pair[..] {
                return Ok(Output {
                    frame: bytes.as_ref().clone(),
                    projection: text.clone(),
                    steps,
                    codec_steps,
                });
            }
        }
        Err(Failure::Codec(
            "unexpected configuration codec result".into(),
        ))
    }
}
