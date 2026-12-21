//! Rust-authoritative bootstrap shadow checking.

use crate::build_on;
use crate::core::ElaboratedCore;
use crate::pkg::trust::private_temp_dir;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use prism_common::format::FormatTag;
use serde::{Deserialize, Serialize};

use super::type_query::module_path;
use super::{file_name, resolve_input, tool_package_source, CmdError, CmdResult};
use crate::driver::{builtin_sigs, node_evidence, worker_inputs, worker_surface, PRELUDE};
use crate::error::{Error, SourceMap};
use crate::lex::{lex_raw, Token};
use crate::names::{bare_name, module_of, parse_scoped_escape, ScopedEscape, POW_METHOD};
use crate::parse::parse;
use crate::resolve::{module_source, resolve_modules_seeing};
use crate::scheme_canon::{decode_scheme, display_scheme, schemes_agree, SCHEME_CANON_CONTRACT};
use crate::syntax::ast::{Decl, ImportDecl, Ty};
use crate::syntax::desugar::entry_handler;
use crate::types::ty::{Type, EQ_CLASS, ORD_CLASS};
use crate::{with_prelude, Config, OptLevel, Root};

const NATIVE_CHECKER: &str = "prism-bootstrap";
const ARTIFACT_FILES: &str = "--artifact-files";

struct NativeChecker(PathBuf);

impl Drop for NativeChecker {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl NativeChecker {
    fn build(src: &str, roots: &[Root], cfg: &Config) -> Result<Self, Error> {
        let checker = Self(private_temp_dir(NATIVE_CHECKER).map_err(Error::Io)?);
        build_on(src, roots, &checker.0.join(NATIVE_CHECKER), cfg)?;
        Ok(checker)
    }

    fn run(&self, artifacts: &[String], cfg: &Config, source: &str) -> Result<Vec<u8>, String> {
        let write = Instant::now();
        let mut command = Command::new(self.0.join(NATIVE_CHECKER));
        command.arg(ARTIFACT_FILES);
        for (index, text) in artifacts.iter().enumerate() {
            let path = self.0.join(index.to_string());
            fs::write(&path, text).map_err(|e| format!("writing checker input: {e}"))?;
            command.arg(path);
        }
        bootstrap_timing(cfg, "packet_write", source, write.elapsed());
        let started = Instant::now();
        let output = command
            .output()
            .map_err(|e| format!("starting native checker: {e}"))?;
        if !output.status.success() {
            return Err(format!(
                "native checker failed ({}): {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        bootstrap_timing(cfg, "worker_process", source, started.elapsed());
        if cfg.timing().is_some() {
            // Only the benchmark package emits these rows. Keep worker diagnostics
            // separate from the versioned comparison protocol on stdout.
            for line in String::from_utf8_lossy(&output.stderr).lines() {
                if line.starts_with("bootstrap-mark\t") {
                    eprintln!("{line}");
                }
            }
        }
        Ok(output.stdout)
    }
}

enum Checker {
    Native(NativeChecker),
    Interpreted(Box<ElaboratedCore>),
}

impl Checker {
    fn run(&self, args: Vec<String>, cfg: &Config, source: &str) -> Result<Vec<u8>, String> {
        match self {
            Self::Native(checker) => checker.run(&args, cfg, source),
            Self::Interpreted(core) => {
                let mut output = Vec::new();
                crate::eval::run_io_with_args(core, &mut output, &mut &b""[..], args, None)
                    .map_err(|error| format!("Prism T1 shadow failed to run: {error}"))?;
                Ok(output)
            }
        }
    }
}

const REPORT_SCHEMA: FormatTag = FormatTag::new("prism-bootstrap-check-v2");
const SHADOW_NAME: &str = "prism-t1";
const AUTHORITY: &str = "rust";
const STATUS_PARITY: &str = "parity";
const STATUS_DISAGREEMENT: &str = "disagreement";
const PROTOCOL_VERSION: &str = "5";
const RECORD_HEADER: &str = "BOOTSTRAP";
const RECORD_COVERAGE: &str = "COVERAGE";
const RECORD_UNSUPPORTED: &str = "UNSUPPORTED";
const RECORD_USE: &str = "USE";
const RECORD_FACT: &str = "FACT";
const RECORD_END: &str = "END";
const RECORD_ERROR: &str = "ERROR";
const PERCENT_SCALE: f64 = 100.0;
const BUNDLE_LABEL: &str = "bootstrap checker";
const TOOL_PACKAGE: &str = "tc";
const CHECKER_MODULE: &str = "Bootstrap";
const TC_MODULE: &str = "Tc";
const CHECKER_SRC: &str = include_str!("../../../../packages/tc/src/Bootstrap.pr");
const TC_SRC: &str = include_str!("../../../../packages/tc/src/Tc.pr");

#[derive(Default)]
struct RustFacts {
    handler: Option<&'static str>,
    types: HashMap<String, Type>,
    nodes: BTreeMap<u32, Vec<String>>,
    references: HashMap<String, Vec<Reference>>,
    constraints: HashMap<String, Vec<String>>,
}

#[derive(Deserialize)]
struct Resolved {
    functions: Vec<Function>,
}

#[derive(Deserialize)]
struct Function {
    name: String,
    body: Node,
}

#[derive(Deserialize)]
struct Node {
    id: u32,
    span: [usize; 2],
    kind: String,
    #[serde(default)]
    children: Vec<Self>,
}

#[derive(Debug, PartialEq, Serialize)]
struct Reference {
    at: usize,
    target: String,
    dictionaries: Vec<String>,
}

impl Node {
    fn collect(&self, facts: &RustFacts, out: &mut Vec<Reference>) {
        let mut pending = vec![self];
        while let Some(node) = pending.pop() {
            let dictionaries = facts.nodes.get(&node.id).cloned().unwrap_or_default();
            if (node.kind == "var" && node.span[0] < node.span[1]) || !dictionaries.is_empty() {
                out.push(Reference {
                    at: node.span[0],
                    target: if node.kind == "var" {
                        String::new()
                    } else {
                        format!("<{}>", node.kind)
                    },
                    dictionaries,
                });
            }
            pending.extend(node.children.iter().rev());
        }
    }
}

fn signature_vars(ty: &Ty, vars: &mut Vec<String>) {
    for ty in ty.walk() {
        if let Ty::Var(name) | Ty::App(name, _) = ty {
            if !vars.contains(name) {
                vars.push(name.clone());
            }
        }
    }
}

fn constraints(d: &Decl) -> Vec<String> {
    let mut vars = Vec::new();
    for ty in d
        .params
        .iter()
        .filter_map(|p| p.ty.as_ref())
        .chain(&d.ret)
        .chain(d.eff.iter().flatten().flat_map(|label| &label.args))
    {
        signature_vars(ty, &mut vars);
    }
    let mut keys: Vec<_> = d
        .constraints
        .iter()
        .map(|c| {
            let index = vars
                .iter()
                .position(|name| matches!(&c.ty, Ty::Var(v) if v == name));
            index.map_or_else(
                || format!("{}(?)", c.class),
                |i| format!("{}(${i})", c.class),
            )
        })
        .collect();
    keys.sort_unstable();
    keys
}

// Join node facts inside Rust. Only lexical relationships and dictionary
// trees cross the comparison boundary. A local's number is its first use.
fn references(
    src: &str,
    roots: &[Root],
    module: &str,
    resolved: Resolved,
    facts: &mut RustFacts,
) -> Result<HashMap<String, Vec<Reference>>, Error> {
    let base = if module.is_empty() {
        SourceMap::new(src).prelude_len()
    } else {
        0
    };
    let program = parse(src)?.program;
    let (program, seen) = resolve_modules_seeing(program, src, roots)?;
    facts.constraints = program
        .fns
        .iter()
        .filter(|d| module_of(&d.name) == module && d.span.start >= base)
        .map(|d| (bare_name(&d.name).to_owned(), constraints(d)))
        .collect();
    facts.handler = entry_handler(program).map_err(Error::Type)?;
    let mut result = HashMap::new();
    for f in resolved.functions {
        let mut refs = Vec::new();
        f.body.collect(facts, &mut refs);
        refs.sort_by_key(|r| (r.at, !r.target.is_empty()));
        let mut locals = HashMap::new();
        let mut occurrences = seen
            .refs
            .iter()
            .filter(|r| {
                r.module == module
                    && bare_name(&r.owner) == f.name
                    && r.binder != Some(r.span.start)
            })
            .collect::<Vec<_>>();
        occurrences.sort_by_key(|r| r.span.start);
        let mut occurrences = occurrences.into_iter().peekable();
        for row in refs.iter_mut().filter(|r| r.target.is_empty()) {
            let start = base + row.at;
            while occurrences.peek().is_some_and(|r| r.span.start < start) {
                occurrences.next();
            }
            if let Some(r) = occurrences.next_if(|r| r.span.start == start) {
                row.target = r.binder.map_or_else(
                    || {
                        if !module.is_empty() && module_of(&r.target) == module {
                            bare_name(&r.target).to_owned()
                        } else {
                            r.target.clone()
                        }
                    },
                    |binder| {
                        let index = locals.len();
                        format!("#{}", locals.entry(binder).or_insert(index))
                    },
                );
            }
        }
        // Desugaring introduces temporaries without source occurrences.
        refs.retain(|r| !r.target.is_empty() || !r.dictionaries.is_empty());
        result.insert(f.name, refs);
    }
    Ok(result)
}

#[derive(Debug, Serialize)]
struct BootstrapReport {
    schema: FormatTag,
    scheme_contract: FormatTag,
    authority: &'static str,
    shadow: &'static str,
    status: &'static str,
    source: String,
    coverage: Coverage,
    unsupported: Vec<Unsupported>,
    facts: Vec<FactReport>,
    first_divergence: Option<Divergence>,
}

#[derive(Debug, Serialize)]
struct Coverage {
    supported_nodes: u32,
    total_nodes: u32,
    percent: f64,
}

#[derive(Debug, Serialize)]
struct Unsupported {
    function: String,
    kind: String,
    span: [usize; 2],
    nodes: u32,
    reason: String,
}

#[derive(Debug, Serialize)]
struct ShadowFact {
    #[serde(skip)]
    ty: Option<Type>,
    constraints: Vec<String>,
    rules: Vec<String>,
    uses: Vec<Reference>,
    name: String,
    error: String,
}

#[derive(Debug, Serialize)]
struct FactReport {
    constraints: Vec<String>,
    rules: Vec<String>,
    uses: Vec<Reference>,
    name: String,
    rust: Option<String>,
    prism: String,
    agrees: bool,
}

#[derive(Debug, Serialize)]
struct Divergence {
    index: usize,
    kind: String,
    rust: Option<String>,
    prism: Option<String>,
}

#[derive(Default)]
struct Protocol {
    supported_nodes: u32,
    total_nodes: u32,
    unsupported: Vec<Unsupported>,
    facts: Vec<ShadowFact>,
}

struct TargetEvidence {
    src: String,
    name: String,
    report_source: String,
    rust_facts: RustFacts,
    args: Vec<String>,
}

/// Run the pure Prism T1 checker as evidence after Rust has accepted `files`.
///
/// Unsupported declarations count against coverage. Disagreements fail the check.
pub fn check_cmd(
    files: &[PathBuf],
    json: bool,
    native: bool,
    library_root: Option<&Path>,
    cfg: &Config,
) -> CmdResult {
    if files.is_empty() {
        return Err(command_error(
            "bootstrap check requires at least one target".into(),
            "",
            "bootstrap check",
        ));
    }
    let mut targets = Vec::with_capacity(files.len());
    for file in files {
        let started = Instant::now();
        let target = target_evidence(file, library_root, cfg)?;
        bootstrap_timing(
            cfg,
            "target_artifacts",
            &target.report_source,
            started.elapsed(),
        );
        targets.push(target);
    }
    let first = targets.first().expect("non-empty targets");
    let first_src = first.src.clone();
    let first_name = first.name.clone();

    let (checker_src, checker_roots) =
        checker_input(cfg).map_err(|error| (error, first_src.clone(), first_name.clone()))?;

    let mut shadow_cfg = cfg.clone();
    shadow_cfg.set_timing(None);
    let started = Instant::now();
    let full = with_prelude(&checker_src);
    let checker = if native {
        // This private executable is reused whole across target edits. Avoid
        // compiling thousands of separate objects on its first build.
        shadow_cfg.update_flags(|flags| flags.scc_backend = false);
        NativeChecker::build(&full, &checker_roots, &shadow_cfg).map(Checker::Native)
    } else {
        crate::driver::prepared_oracle_core(
            &full,
            &checker_roots,
            &shadow_cfg.use_level(OptLevel::O0),
        )
        .map(|core| Checker::Interpreted(Box::new(core)))
    }
    .map_err(|error| {
        command_error(
            format!("Prism T1 shadow failed to prepare: {error}"),
            &first_src,
            &first_name,
        )
    })?;
    bootstrap_timing(
        cfg,
        if native {
            "checker_native_build"
        } else {
            "checker_front_prepare"
        },
        BUNDLE_LABEL,
        started.elapsed(),
    );

    let mut reports = Vec::with_capacity(targets.len());
    for target in targets {
        reports.push(run_target(&checker, target, cfg)?);
    }

    let render = Instant::now();
    if json {
        let rendered = if reports.len() == 1 {
            serde_json::to_string_pretty(&reports[0])
        } else {
            serde_json::to_string_pretty(&reports)
        }
        .map_err(|error| {
            command_error(
                format!("could not encode bootstrap report: {error}"),
                &first_src,
                &first_name,
            )
        })?;
        println!("{rendered}");
    } else {
        for (index, report) in reports.iter().enumerate() {
            if index != 0 {
                println!();
            }
            if reports.len() > 1 {
                println!("{}:", report.source);
            }
            render_text(report);
        }
    }
    bootstrap_timing(cfg, "render", BUNDLE_LABEL, render.elapsed());
    if let Some(timer) = cfg.timing() {
        // The normal timing sink prints only the first invocation of each
        // phase. Report the complete batch, including repeated frontend work.
        for (phase, tally) in timer.tallies() {
            bootstrap_timing(cfg, phase, BUNDLE_LABEL, tally.wall);
        }
    }
    if let Some(report) = reports.iter().find(|r| r.first_divergence.is_some()) {
        return Err(command_error(
            format!("bootstrap disagreement in {}", report.source),
            &first_src,
            &first_name,
        ));
    }
    Ok(())
}

// Close over private helpers before selecting the type, effect and primitive
// declarations their bodies need. A recursive call never expands twice.
fn function_dependencies(
    text: &str,
    functions: &[Decl],
    mut pending: Vec<String>,
    needed: &mut BTreeSet<String>,
) -> Result<BTreeSet<String>, Error> {
    let mut selected = BTreeSet::new();
    while let Some(name) = pending.pop() {
        let Some(d) = functions.iter().find(|d| d.name == name) else {
            continue;
        };
        if selected.insert(name) {
            let refs = identifiers(&text[d.span.start..d.span.end])?;
            pending.extend(refs.iter().cloned());
            needed.extend(refs);
        }
    }
    Ok(selected)
}

// Follow source dependencies within a module, including private helpers.
// The checker still infers the selected bodies and opens imports itself.
fn support_imports(
    imports: Vec<ImportDecl>,
    roots: &[Root],
    referenced: &BTreeSet<String>,
    seen: &mut BTreeSet<(String, String)>,
    out: &mut Vec<(String, String)>,
) -> Result<(), Error> {
    for import in imports {
        let path = import.path.join(".");
        let Some(text) = module_source(&path, roots) else {
            continue;
        };
        let module = parse(&text)?.program;
        let mut pending = import.names.unwrap_or_default();
        if import.glob || import.alias.is_some() || pending.is_empty() {
            pending.extend(module.exports.intersection(referenced).cloned());
        }
        let classes: Vec<_> = module
            .classes
            .iter()
            .filter(|class| module.exports.contains(&class.name) && pending.contains(&class.name))
            .collect();
        let mut needed = BTreeSet::new();
        let mut selected = function_dependencies(&text, &module.fns, pending, &mut needed)?;
        for class in &classes {
            selected.insert(class.name.clone());
            needed.extend(identifiers(&text[class.span.start..class.span.end])?);
        }
        let effects: Vec<_> = module
            .effects
            .iter()
            .filter(|effect| {
                let used = |name: &String| needed.contains(name) || referenced.contains(name);
                used(&effect.name) || effect.ops.iter().any(|op| used(&op.name))
            })
            .collect();
        for effect in &effects {
            selected.insert(effect.name.clone());
            needed.extend(identifiers(&text[effect.span.start..effect.span.end])?);
        }
        // Helpers can construct a private type whose fields refer to another
        // imported type. Close this set before pruning the dependency imports.
        // Keep alias bodies in the source packet. Their parameters can
        // determine the sort of a variable in a helper signature.
        let aliases: Vec<_> = module
            .synonyms
            .iter()
            .map(|d| (&d.name, d.span))
            .chain(module.aliases.iter().map(|d| (&d.name, d.span)))
            .collect();
        let mut data = BTreeSet::new();
        loop {
            let before = data.len();
            for decl in &module.types {
                let used = |name: &String| {
                    needed.contains(name)
                        || (module.exports.contains(&decl.name) && referenced.contains(name))
                };
                if (used(&decl.name) || decl.ctors.iter().any(|ctor| used(&ctor.name)))
                    && data.insert(&decl.name)
                {
                    needed.extend(identifiers(&text[decl.span.start..decl.span.end])?);
                }
            }
            for &(name, span) in &aliases {
                if needed.contains(name) && data.insert(name) {
                    needed.extend(identifiers(&text[span.start..span.end])?);
                }
            }
            if before == data.len() {
                break;
            }
        }
        selected.extend(data.iter().copied().cloned());
        if selected.is_empty()
            || selected
                .iter()
                .all(|key| seen.contains(&(path.clone(), key.clone())))
        {
            continue;
        }
        seen.extend(selected.iter().map(|key| (path.clone(), key.clone())));
        let mut parts = Vec::new();
        let mut dependencies = module.imports;
        for dep in &mut dependencies {
            let body = &text[dep.span.start..dep.span.end];
            parts.push(if dep.reexport {
                needed.extend(referenced.iter().cloned());
                format!("{} {body}", Token::Pub.text())
            } else {
                body.to_owned()
            });
            if let Some(names) = &mut dep.names {
                names.retain(|name| needed.contains(name));
            }
        }
        dependencies.retain(|dep| dep.names.as_ref().is_none_or(|names| !names.is_empty()));
        support_imports(dependencies, roots, &needed, seen, out)?;
        for (name, span) in aliases {
            if data.contains(name) {
                parts.push(text[span.start..span.end].to_owned());
            }
        }
        for class in &classes {
            let body = &text[class.span.start..class.span.end];
            parts.push(format!("{} {body}", Token::Pub.text()));
        }
        for effect in effects {
            let body = &text[effect.span.start..effect.span.end];
            parts.push(if module.exports.contains(&effect.name) {
                format!("{} {body}", Token::Pub.text())
            } else {
                body.to_owned()
            });
        }
        // Instances on the module's own exported types are in scope even
        // when the importer only names a value returning that type.
        for instance in &module.instances {
            if matches!(&instance.head, Ty::Con(name, _) if data.contains(name))
                || classes.iter().any(|class| class.name == instance.class)
            {
                parts.push(text[instance.span.start..instance.span.end].to_owned());
            }
        }
        for decl in module.types.iter().filter(|decl| data.contains(&decl.name)) {
            // Data spans start at the type keyword. Preserve visibility so
            // the worker opens constructors only for transparent exports.
            let body = &text[decl.span.start..decl.span.end];
            parts.push(if module.opaques.contains(&decl.name) {
                format!("{} {body}", Token::Opaque.text())
            } else if module.exports.contains(&decl.name) {
                format!("{} {body}", Token::Pub.text())
            } else {
                body.to_owned()
            });
        }
        for decl in module.fns.iter().filter(|d| selected.contains(&d.name)) {
            let body = &text[decl.span.start..decl.span.end];
            parts.push(if module.exports.contains(&decl.name) {
                format!("{} {body}", Token::Pub.text())
            } else {
                body.to_owned()
            });
        }
        out.push((path, parts.join("\n")));
    }
    Ok(())
}

fn identifiers(src: &str) -> Result<BTreeSet<String>, Error> {
    Ok(lex_raw(src)?
        .0
        .into_iter()
        .filter_map(|(_, token, _)| match token {
            Token::Ident(name) | Token::UIdent(name) => Some(name),
            Token::QualName(name) => Some(bare_name(&name).to_owned()),
            Token::Lt | Token::Gt | Token::Le | Token::Ge => Some(ORD_CLASS.to_owned()),
            Token::Caret => Some(POW_METHOD.to_owned()),
            Token::EqEq | Token::Ne => Some(EQ_CLASS.to_owned()),
            _ => None,
        })
        .collect())
}

// The private effect can remain visible in a callback's row after the
// cell handler discharges it. Send only declaration identities. Repeated
// spellings are ambiguous, so never guess which shadowed binder was meant.
fn cell_identities<'a>(
    labels: impl Iterator<Item = &'a str>,
) -> BTreeMap<&'a str, Option<&'a str>> {
    let mut cells = BTreeMap::new();
    for label in labels {
        if let Some(ScopedEscape::Var { name }) = parse_scoped_escape(label) {
            let entry = cells.entry(name).or_insert(Some(label));
            if *entry != Some(label) {
                *entry = None;
            }
        }
    }
    cells
}

// Keep module sources separate. The same spelling may have unrelated
// schemes in two imports, and neither module opens the other's helpers.
fn support_declarations(
    src: &str,
    roots: &[Root],
    cfg: &Config,
    cells: &BTreeMap<&str, Option<&str>>,
    handler: Option<&str>,
    module: &str,
) -> Result<Vec<String>, Error> {
    let src = SourceMap::new(src).user();
    let mut modules = Vec::new();
    let mut referenced = identifiers(src)?;
    referenced.extend(handler.map(str::to_owned));
    let mut seen = BTreeSet::new();
    support_imports(
        parse(src)?.program.imports,
        roots,
        &referenced,
        &mut seen,
        &mut modules,
    )?;
    for (_, text) in &modules {
        referenced.extend(identifiers(text)?);
    }
    let prelude = parse(PRELUDE)?.program;
    let mut helpers = BTreeSet::new();
    let selected = function_dependencies(
        PRELUDE,
        &prelude.fns,
        referenced.iter().cloned().collect(),
        &mut helpers,
    )?;
    referenced.extend(helpers.iter().cloned());
    let offset = modules.len();
    if !helpers.is_empty() {
        support_imports(
            prelude.imports.clone(),
            roots,
            &helpers,
            &mut seen,
            &mut modules,
        )?;
        for (_, text) in &modules[offset..] {
            referenced.extend(identifiers(text)?);
        }
    }
    let functions = prelude
        .fns
        .iter()
        .filter(|d| selected.contains(&d.name))
        .map(|d| &PRELUDE[d.span.start..d.span.end]);
    let mut classes = BTreeSet::new();
    let mut pending: Vec<_> = prelude
        .classes
        .iter()
        .filter(|c| {
            referenced.contains(&c.name) || c.methods.iter().any(|m| referenced.contains(&m.name))
        })
        .map(|c| &c.name)
        .collect();
    while let Some(name) = pending.pop() {
        if classes.insert(name) {
            if let Some(class) = prelude.classes.iter().find(|c| &c.name == name) {
                pending.extend(&class.supers);
            }
        }
    }
    let declarations = prelude
        .imports
        .iter()
        .map(|d| &PRELUDE[d.span.start..d.span.end])
        .chain(
            prelude
                .types
                .iter()
                .map(|d| &PRELUDE[d.span.start..d.span.end]),
        )
        .chain(functions)
        .chain(
            prelude
                .effects
                .iter()
                .filter(|d| d.ops.iter().any(|op| referenced.contains(&op.name)))
                .map(|d| &PRELUDE[d.span.start..d.span.end]),
        )
        .chain(
            prelude
                .classes
                .iter()
                .filter(|c| classes.contains(&c.name))
                .map(|c| &PRELUDE[c.span.start..c.span.end]),
        )
        .chain(
            prelude
                .instances
                .iter()
                .filter(|i| classes.contains(&i.class))
                .map(|i| &PRELUDE[i.span.start..i.span.end]),
        )
        .collect::<Vec<_>>()
        .join("\n");
    // Only declared primitive signatures cross this boundary. The worker
    // parses them and instantiates their quantifiers independently.
    referenced.extend(identifiers(&declarations)?);
    let builtins: BTreeMap<_, _> = builtin_sigs()
        .filter(|(name, _)| referenced.contains(*name))
        .collect();
    let encoding = Instant::now();
    let mut args = vec![
        worker_surface(&declarations)?,
        if module.is_empty() {
            serde_json::to_string(&(builtins, cells, handler))
        } else {
            serde_json::to_string(&(builtins, cells, handler, module))
        }
        .expect("declaration maps"),
    ];
    for (path, text) in modules {
        args.push(path);
        args.push(worker_surface(&text)?);
    }
    bootstrap_timing(cfg, "support_encode", module, encoding.elapsed());
    Ok(args)
}

fn target_evidence(
    file: &Path,
    library_root: Option<&Path>,
    cfg: &Config,
) -> Result<TargetEvidence, CmdError> {
    let load = Instant::now();
    let (src, mut roots, name, _out) = resolve_input(file, cfg)?;
    let user = SourceMap::new(&src).user();
    let module = match library_root {
        None => String::new(),
        Some(root) => {
            let path = module_path(root, file)
                .filter(|m| {
                    m.split('.').all(|part| {
                        part.starts_with(char::is_uppercase)
                            && part.chars().all(|c| c.is_alphanumeric() || c == '_')
                    })
                })
                .ok_or_else(|| {
                    command_error(
                        "expected a module under the library root".into(),
                        &src,
                        &name,
                    )
                })?;
            roots.insert(0, Root::Dir(root.to_owned()));
            if module_source(&path, &roots).as_deref() != Some(user) {
                return Err(command_error(
                    "module does not resolve to the supplied source".into(),
                    &src,
                    &name,
                ));
            }
            path
        }
    };
    let client = if module.is_empty() {
        src.clone()
    } else {
        with_prelude(&format!("import {module}\n"))
    };
    bootstrap_timing(cfg, "source_load", &name, load.elapsed());
    let library = library_root.map(|_| (module.as_str(), user));
    let (checked, inputs) = worker_inputs(&client, &roots, cfg, library)
        .map_err(|error| (error, client.clone(), name.clone()))?;
    let surface_started = Instant::now();
    let (tc_input, resolved) = (inputs.declarations, inputs.resolved);
    let surface = worker_surface(&src).map_err(|error| (error, src.clone(), name.clone()))?;

    bootstrap_timing(cfg, "surface_packet", &name, surface_started.elapsed());
    let evidence = Instant::now();
    let mut rust_facts = RustFacts {
        types: checked
            .defs
            .decls
            .iter()
            .filter(|d| module_of(&d.name) == module)
            .map(|d| (bare_name(&d.name).to_owned(), d.ty.clone()))
            .collect(),
        nodes: node_evidence(&checked),
        ..RustFacts::default()
    };
    let tree = serde_json::from_str(&resolved)
        .map_err(|e| command_error(format!("invalid resolved syntax: {e}"), &src, &name))?;
    rust_facts.references = references(&client, &roots, &module, tree, &mut rust_facts)
        .map_err(|error| (error, src.clone(), name.clone()))?;
    let cells = cell_identities(
        checked
            .defs
            .eff_ops
            .values()
            .map(|op| op.effect_name.as_str()),
    );
    bootstrap_timing(cfg, "reference_evidence", &name, evidence.elapsed());
    let dependencies = Instant::now();
    let support = support_declarations(&src, &roots, cfg, &cells, rust_facts.handler, &module)
        .map_err(|error| (error, src.clone(), name.clone()))?;
    bootstrap_timing(cfg, "support_packets", &name, dependencies.elapsed());
    let mut args = vec![tc_input, resolved, surface];
    args.extend(support);
    if cfg.timing().is_some() {
        let bytes: usize = args.iter().map(String::len).sum();
        eprintln!("bootstrap-bytes\t{bytes}\tsource={name}");
    }
    Ok(TargetEvidence {
        src,
        name,
        report_source: file_name(file),
        rust_facts,
        args,
    })
}

fn run_target(
    checker: &Checker,
    target: TargetEvidence,
    cfg: &Config,
) -> Result<BootstrapReport, CmdError> {
    let TargetEvidence {
        src,
        name,
        report_source,
        rust_facts,
        args,
    } = target;
    let started = Instant::now();
    let output = checker
        .run(args, cfg, &report_source)
        .map_err(|message| command_error(message, &src, &name))?;
    let phase = match checker {
        Checker::Native(_) => "shadow_native",
        Checker::Interpreted(_) => "shadow_eval",
    };
    bootstrap_timing(cfg, phase, &report_source, started.elapsed());
    let comparison = Instant::now();
    let protocol_text = String::from_utf8(output).map_err(|error| {
        command_error(
            format!("Prism T1 shadow emitted non-UTF-8 output: {error}"),
            &src,
            &name,
        )
    })?;
    let protocol =
        parse_protocol(&protocol_text).map_err(|message| command_error(message, &src, &name))?;
    let report = report_for(report_source, &rust_facts, protocol);
    bootstrap_timing(cfg, "comparison", &report.source, comparison.elapsed());
    Ok(report)
}

fn checker_input(cfg: &Config) -> Result<(String, Vec<Root>), Error> {
    // Target roots end at `target_evidence`: the checker and every module it
    // imports are compiler-owned, even when the explicit development override
    // loads the checker package from disk.
    let checker = tool_package_source(TOOL_PACKAGE, CHECKER_MODULE, CHECKER_SRC, cfg)?;
    let tc = tool_package_source(TOOL_PACKAGE, TC_MODULE, TC_SRC, cfg)?;
    let mut modules = BTreeMap::new();
    modules.insert(TC_MODULE.to_owned(), tc);
    Ok((
        checker,
        vec![
            Root::source_bundle(BUNDLE_LABEL.into(), modules),
            Root::Embedded(crate::stdlib::STDLIB),
        ],
    ))
}

fn report_for(
    report_source: String,
    rust_facts: &RustFacts,
    protocol: Protocol,
) -> BootstrapReport {
    let mut first = None;
    let fact_reports = protocol
        .facts
        .into_iter()
        .enumerate()
        .map(|(index, mut fact)| {
            let authority = rust_facts.types.get(&fact.name);
            let rust = authority.map(display_scheme);
            let prism = fact
                .ty
                .as_ref()
                .map_or_else(|| fact.error.clone(), display_scheme);
            fact.uses.sort_by_key(|r| r.at);
            let expected = rust_facts
                .references
                .get(&fact.name)
                .map_or_default(Vec::as_slice);
            let constraints = rust_facts.constraints.get(&fact.name);
            fact.constraints.sort_unstable();
            let structural = authority
                .zip(fact.ty.as_ref())
                .is_some_and(|(a, b)| schemes_agree(a, b));
            let agrees =
                structural && fact.uses == expected && constraints == Some(&fact.constraints);
            if !agrees && first.is_none() {
                let (kind, left, right) = if !structural {
                    ("scheme", rust.clone(), Some(prism.clone()))
                } else if constraints != Some(&fact.constraints) {
                    (
                        "constraints",
                        constraints.map(|cs| cs.join(", ")),
                        Some(fact.constraints.join(", ")),
                    )
                } else {
                    let i = expected
                        .iter()
                        .zip(&fact.uses)
                        .take_while(|(a, b)| a == b)
                        .count();
                    (
                        "reference",
                        expected.get(i).map(|r| format!("{r:?}")),
                        fact.uses.get(i).map(|r| format!("{r:?}")),
                    )
                };
                first = Some(Divergence {
                    index,
                    kind: format!("{kind} in {}", fact.name),
                    rust: left,
                    prism: right,
                });
            }
            FactReport {
                constraints: fact.constraints,
                rules: fact.rules,
                uses: fact.uses,
                name: fact.name,
                rust,
                prism,
                agrees,
            }
        })
        .collect();
    let percent = if protocol.total_nodes == 0 {
        PERCENT_SCALE
    } else {
        f64::from(protocol.supported_nodes) * PERCENT_SCALE / f64::from(protocol.total_nodes)
    };
    BootstrapReport {
        schema: REPORT_SCHEMA,
        scheme_contract: SCHEME_CANON_CONTRACT,
        authority: AUTHORITY,
        shadow: SHADOW_NAME,
        status: if first.is_none() {
            STATUS_PARITY
        } else {
            STATUS_DISAGREEMENT
        },
        source: report_source,
        coverage: Coverage {
            supported_nodes: protocol.supported_nodes,
            total_nodes: protocol.total_nodes,
            percent,
        },
        unsupported: protocol.unsupported,
        facts: fact_reports,
        first_divergence: first,
    }
}

fn bootstrap_timing(cfg: &Config, phase: &str, source: &str, elapsed: Duration) {
    if cfg.timing().is_some() {
        eprintln!(
            "bootstrap-time\t{phase}\t{:.4}ms\tsource={source}",
            elapsed.as_secs_f64() * 1_000.0
        );
    }
}

fn command_error(message: String, src: &str, name: &str) -> CmdError {
    (
        Error::ResolveCommand(message),
        src.to_owned(),
        name.to_owned(),
    )
}

fn parse_protocol(text: &str) -> Result<Protocol, String> {
    let mut report = Protocol::default();
    let mut saw_header = false;
    let mut saw_coverage = false;
    let mut saw_end = false;
    for line in text.lines() {
        let fields: Vec<_> = line.split('\t').collect();
        match fields.as_slice() {
            // The header carries the shadow's scheme-contract version; refusing
            // a mismatch is what keeps "agrees" one comparison, not two
            // conventions that drifted apart.
            [RECORD_HEADER, PROTOCOL_VERSION, contract] if !saw_header => {
                if SCHEME_CANON_CONTRACT.expect(contract).is_err() {
                    return Err(format!(
                        "Prism T1 shadow speaks scheme contract {contract}, expected {SCHEME_CANON_CONTRACT}"
                    ));
                }
                saw_header = true;
            }
            [RECORD_COVERAGE, supported, total] if !saw_coverage => {
                saw_coverage = true;
                report.supported_nodes = parse_u32(supported, "supported node count")?;
                report.total_nodes = parse_u32(total, "total node count")?;
            }
            [RECORD_UNSUPPORTED, function, kind, lo, hi, nodes, reason] => {
                report.unsupported.push(Unsupported {
                    function: (*function).to_owned(),
                    kind: (*kind).to_owned(),
                    span: [
                        parse_usize(lo, "unsupported span start")?,
                        parse_usize(hi, "unsupported span end")?,
                    ],
                    nodes: parse_u32(nodes, "unsupported node count")?,
                    reason: (*reason).to_owned(),
                });
            }
            [RECORD_USE, name, at, target, ds] => {
                let fact = report
                    .facts
                    .last_mut()
                    .filter(|f| f.name == *name)
                    .ok_or_else(|| format!("orphan use in {name}"))?;
                fact.uses.push(Reference {
                    at: parse_usize(at, "reference offset")?,
                    target: (*target).to_owned(),
                    dictionaries: ds.split_terminator(';').map(str::to_owned).collect(),
                });
            }
            [RECORD_FACT, name, error, wire, goals, rules] => {
                let ty = decode_scheme(wire)?;
                if ty.is_some() != error.is_empty() {
                    return Err("expected one shadow scheme or checker error".into());
                }
                report.facts.push(ShadowFact {
                    ty,
                    constraints: goals.split_terminator(';').map(str::to_owned).collect(),
                    rules: rules.split_terminator(';').map(str::to_owned).collect(),
                    uses: Vec::new(),
                    name: (*name).to_owned(),
                    error: (*error).to_owned(),
                });
            }
            [RECORD_END] if !saw_end => saw_end = true,
            [RECORD_ERROR, message] => {
                return Err(format!("Prism T1 artifact decode failed: {message}"));
            }
            [""] => {}
            _ => return Err(format!("invalid Prism T1 protocol line: {line}")),
        }
    }
    if !saw_header || !saw_coverage || !saw_end {
        return Err("incomplete Prism T1 protocol".into());
    }
    if report.supported_nodes > report.total_nodes {
        return Err(format!(
            "invalid Prism T1 coverage: {} supported nodes exceeds {} total nodes",
            report.supported_nodes, report.total_nodes
        ));
    }
    Ok(report)
}

fn parse_usize(text: &str, label: &str) -> Result<usize, String> {
    text.parse()
        .map_err(|_| format!("invalid {label} in Prism T1 protocol: {text}"))
}

fn parse_u32(text: &str, label: &str) -> Result<u32, String> {
    text.parse()
        .map_err(|_| format!("invalid {label} in Prism T1 protocol: {text}"))
}

fn render_text(report: &BootstrapReport) {
    println!("Rust check: accepted (authoritative)");
    println!("Prism T1 shadow: {}", report.status);
    println!(
        "Coverage: {}/{} nodes ({:.1}%)",
        report.coverage.supported_nodes, report.coverage.total_nodes, report.coverage.percent
    );
    for row in &report.unsupported {
        println!(
            "  coverage {}: {} at {}..{} ({})",
            row.function, row.kind, row.span[0], row.span[1], row.reason
        );
    }
    if let Some(first) = &report.first_divergence {
        println!("First divergent fact: {} ({})", first.index, first.kind);
        println!("  Rust: {}", first.rust.as_deref().unwrap_or("<ended>"));
        println!("  Prism: {}", first.prism.as_deref().unwrap_or("<ended>"));
        println!("Shadow evidence only; Rust acceptance is unchanged.");
    }
}

#[cfg(test)]
mod tests {
    use super::{
        cell_identities, fs, parse_protocol, report_for, target_evidence, Config, Path, RustFacts,
        Type, STATUS_DISAGREEMENT,
    };
    use crate::names::var_effect;

    #[test]
    fn private_cell_labels_do_not_merge_shadowed_binders() {
        let first = var_effect("counter", 0);
        let second = var_effect("counter", 1);
        // Read and write both name the same effect.
        let repeated = cell_identities([first.as_str(), first.as_str()].into_iter());
        assert_eq!(repeated["counter"], Some(first.as_str()));
        let shadowed = cell_identities([first.as_str(), second.as_str()].into_iter());
        assert_eq!(shadowed["counter"], None);
    }

    // Measure the native worker without charging the Rust producer or clang.
    #[test]
    #[ignore = "writes the input packet for just bootstrap-perf"]
    fn capture_checker_packet() {
        let root = Path::new("../..");
        let coverage =
            fs::read_to_string(root.join("tests/fixtures/bootstrap/coverage.tsv")).unwrap();
        for line in coverage.lines() {
            let (source, _) = line.split_once('\t').unwrap();
            if !source.starts_with("lib/std/") {
                continue;
            }
            let target = target_evidence(&root.join(source), None, &Config::default()).unwrap();
            let dir = root.join("target/checker-packet").join(source);
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join("count"), target.args.len().to_string()).unwrap();
            for (index, data) in target.args.iter().enumerate() {
                fs::write(dir.join(index.to_string()), data).unwrap();
            }
        }
    }

    const HEADER: &str = "BOOTSTRAP\t5\tprism-scheme-structural-v6";

    #[test]
    fn protocol_requires_and_decodes_every_singleton_record() {
        let protocol = parse_protocol(&format!(
            "{HEADER}\nCOVERAGE\t7\t9\nFACT\tmain\t\t[[],[],\"Int\"]\t\tInt\nEND\n"
        ))
        .expect("complete protocol");
        assert_eq!(protocol.supported_nodes, 7);
        assert_eq!(protocol.total_nodes, 9);
        assert_eq!(protocol.facts.len(), 1);
        assert_eq!(protocol.facts[0].ty, Some(Type::Int));
    }

    #[test]
    fn matching_scheme_cannot_mask_missing_evidence() {
        let mut facts = RustFacts::default();
        facts.types.insert("f".into(), Type::Int);
        facts.constraints.insert("f".into(), Vec::new());
        facts.references.insert("f".into(), Vec::new());
        let output = format!(
            "{HEADER}\nCOVERAGE\t1\t1\nFACT\tf\t\t[[],[],\"Int\"]\t\tInt\nUSE\tf\t0\tcmp\tParam(0)\nEND\n"
        );
        let report = report_for(String::new(), &facts, parse_protocol(&output).unwrap());
        assert_eq!(report.status, STATUS_DISAGREEMENT);
        assert!(!report.facts[0].agrees);
    }

    #[test]
    fn protocol_rejects_missing_or_duplicate_singleton_records() {
        let missing_coverage = format!("{HEADER}\nEND\n");
        assert!(parse_protocol(&missing_coverage).is_err());

        let duplicate_end = format!("{HEADER}\nCOVERAGE\t1\t1\nEND\nEND\n");
        assert!(parse_protocol(&duplicate_end).is_err());

        let impossible_coverage = format!("{HEADER}\nCOVERAGE\t2\t1\nEND\n");
        assert!(parse_protocol(&impossible_coverage).is_err());
    }

    #[test]
    fn protocol_rejects_a_foreign_scheme_contract() {
        let foreign = "BOOTSTRAP\t5\tprism-scheme-canon-v0\nCOVERAGE\t1\t1\nEND\n";
        let Err(error) = parse_protocol(foreign) else {
            panic!("mismatched contract must refuse");
        };
        assert!(
            error.contains("scheme contract"),
            "unexpected error: {error}"
        );
    }
}
