//! Rust-authoritative bootstrap shadow checking.

use crate::core::ElaboratedCore;
use crate::pkg::trust::private_temp_dir;
use crate::{build_on, DumpPhase};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use prism_common::format::FormatTag;
use serde::{Deserialize, Serialize};

use super::{file_name, resolve_input, tool_package_source, CmdError, CmdResult};
use crate::driver::PRELUDE;
use crate::error::{Error, SourceMap};
use crate::lex::{lex_raw, Token};
use crate::names::bare_name;
use crate::parse::parse;
use crate::resolve::{module_source, resolve_modules_seeing};
use crate::scheme_canon::{canonical_scheme, SCHEME_CANON_CONTRACT};
use crate::syntax::ast::{Decl, ImportDecl, Ty};
use crate::{dump_on, with_prelude, Config, OptLevel, Root};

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

    fn run(&self, artifacts: &[String]) -> Result<Vec<u8>, String> {
        let mut command = Command::new(self.0.join(NATIVE_CHECKER));
        command.arg(ARTIFACT_FILES);
        for (index, text) in artifacts.iter().enumerate() {
            let path = self.0.join(index.to_string());
            fs::write(&path, text).map_err(|e| format!("writing checker input: {e}"))?;
            command.arg(path);
        }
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
        Ok(output.stdout)
    }
}

enum Checker {
    Native(NativeChecker),
    Interpreted(Box<ElaboratedCore>),
}

impl Checker {
    fn run(&self, args: Vec<String>) -> Result<Vec<u8>, String> {
        match self {
            Self::Native(checker) => checker.run(&args),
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
const PROTOCOL_VERSION: &str = "3";
const RECORD_HEADER: &str = "BOOTSTRAP";
const RECORD_COVERAGE: &str = "COVERAGE";
const RECORD_UNSUPPORTED: &str = "UNSUPPORTED";
const RECORD_USE: &str = "USE";
const RECORD_FACT: &str = "FACT";
const RECORD_DIFF: &str = "DIFF";
const RECORD_ERROR: &str = "ERROR";
const DIFF_NONE: &str = "NONE";
const DIFF_AT: &str = "AT";
const DIFF_LEFT_END: &str = "LEFT_END";
const DIFF_RIGHT_END: &str = "RIGHT_END";
const PERCENT_SCALE: f64 = 100.0;
const BUNDLE_LABEL: &str = "bootstrap checker";
const TOOL_PACKAGE: &str = "tc";
const CHECKER_MODULE: &str = "Bootstrap";
const TC_MODULE: &str = "Tc";
const CHECKER_SRC: &str = include_str!("../../../../packages/tc/src/Bootstrap.pr");
const TC_SRC: &str = include_str!("../../../../packages/tc/src/Tc.pr");

#[derive(Deserialize)]
struct RustFacts {
    decls: Vec<RustDecl>,
    nodes: HashMap<u32, NodeFacts>,
    #[serde(skip)]
    references: HashMap<String, Vec<Reference>>,
    #[serde(skip)]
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

#[derive(Deserialize)]
struct NodeFacts {
    #[serde(default)]
    evidence: Vec<String>,
}

#[derive(Debug, PartialEq, Serialize)]
struct Reference {
    at: usize,
    target: String,
    dictionaries: Vec<String>,
}

impl Node {
    fn collect(&self, facts: &RustFacts, out: &mut Vec<Reference>) {
        let dictionaries = facts
            .nodes
            .get(&self.id)
            .map_or_default(|f| f.evidence.clone());
        if (self.kind == "var" && self.span[0] < self.span[1]) || !dictionaries.is_empty() {
            out.push(Reference {
                at: self.span[0],
                target: if self.kind == "var" {
                    String::new()
                } else {
                    format!("<{}>", self.kind)
                },
                dictionaries,
            });
        }
        for child in &self.children {
            child.collect(facts, out);
        }
    }
}

fn signature_vars(ty: &Ty, vars: &mut Vec<String>) {
    if let Ty::Var(name) | Ty::App(name, _) = ty {
        if !vars.contains(name) {
            vars.push(name.clone());
        }
    }
    ty.each_child(&mut |child| signature_vars(child, vars));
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
    resolved: Resolved,
    facts: &mut RustFacts,
) -> Result<HashMap<String, Vec<Reference>>, Error> {
    let base = SourceMap::new(src).prelude_len();
    let program = parse(src)?.program;
    let (program, seen) = resolve_modules_seeing(program, src, roots)?;
    facts.constraints = program
        .fns
        .iter()
        .filter(|d| d.span.start >= base)
        .map(|d| (d.name.clone(), constraints(d)))
        .collect();
    let mut result = HashMap::new();
    for f in resolved.functions {
        let mut refs = Vec::new();
        f.body.collect(facts, &mut refs);
        refs.sort_by_key(|r| (r.at, !r.target.is_empty()));
        let mut locals = HashMap::new();
        let mut occurrences = seen
            .refs
            .iter()
            .filter(|r| r.module.is_empty() && r.owner == f.name && r.binder != Some(r.span.start))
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
                    || r.target.clone(),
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

#[derive(Deserialize)]
struct RustDecl {
    name: String,
    scheme: String,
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
    constraints: Vec<String>,
    uses: Vec<Reference>,
    name: String,
    scheme: String,
}

#[derive(Debug, Serialize)]
struct FactReport {
    constraints: Vec<String>,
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
    first: Option<Divergence>,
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
pub fn check_cmd(files: &[PathBuf], json: bool, native: bool, cfg: &Config) -> CmdResult {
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
        let target = target_evidence(file, cfg)?;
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
    if let Some(report) = reports.iter().find(|r| r.first_divergence.is_some()) {
        return Err(command_error(
            format!("bootstrap disagreement in {}", report.source),
            &first_src,
            &first_name,
        ));
    }
    Ok(())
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
        let mut selected = BTreeSet::new();
        let mut needed = BTreeSet::new();
        while let Some(name) = pending.pop() {
            let Some(d) = module.fns.iter().find(|d| d.name == name) else {
                continue;
            };
            if !selected.insert(name) {
                continue;
            }
            let refs = identifiers(&text[d.span.start..d.span.end])?;
            pending.extend(refs.iter().cloned());
            needed.extend(refs);
        }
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
            parts.push(&text[dep.span.start..dep.span.end]);
            if let Some(names) = &mut dep.names {
                names.retain(|name| needed.contains(name));
            }
        }
        dependencies.retain(|dep| dep.names.as_ref().is_none_or(|names| !names.is_empty()));
        support_imports(dependencies, roots, &needed, seen, out)?;
        for decl in module.fns.iter().filter(|d| selected.contains(&d.name)) {
            parts.push(&text[decl.span.start..decl.span.end]);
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
            _ => None,
        })
        .collect())
}

// Keep module sources separate. The same spelling may have unrelated
// schemes in two imports, and neither module opens the other's helpers.
fn support_declarations(src: &str, roots: &[Root], cfg: &Config) -> Result<Vec<String>, Error> {
    let src = SourceMap::new(src).user();
    let mut modules = Vec::new();
    let mut referenced = identifiers(src)?;
    support_imports(
        parse(src)?.program.imports,
        roots,
        &referenced,
        &mut BTreeSet::new(),
        &mut modules,
    )?;
    for (_, text) in &modules {
        referenced.extend(identifiers(text)?);
    }
    let prelude = parse(PRELUDE)?.program;
    let declarations = prelude
        .types
        .iter()
        .map(|d| &PRELUDE[d.span.start..d.span.end])
        .chain(
            prelude
                .fns
                .iter()
                .filter(|d| referenced.contains(&d.name))
                .map(|d| &PRELUDE[d.span.start..d.span.end]),
        )
        .chain(
            prelude
                .classes
                .iter()
                .filter(|c| {
                    c.methods
                        .iter()
                        .any(|m| referenced.contains(&m.name) || referenced.contains(&c.name))
                })
                .map(|c| &PRELUDE[c.span.start..c.span.end]),
        )
        .chain(
            prelude
                .instances
                .iter()
                .filter(|i| {
                    prelude.classes.iter().any(|c| {
                        c.name == i.class && c.methods.iter().any(|m| referenced.contains(&m.name))
                    })
                })
                .map(|i| &PRELUDE[i.span.start..i.span.end]),
        )
        .collect::<Vec<_>>()
        .join("\n");
    let mut args = vec![dump_on(DumpPhase::SurfaceSyntax, &declarations, &[], cfg)?];
    for (path, text) in modules {
        args.push(path);
        args.push(dump_on(DumpPhase::SurfaceSyntax, &text, &[], cfg)?);
    }
    Ok(args)
}

fn target_evidence(file: &Path, cfg: &Config) -> Result<TargetEvidence, CmdError> {
    let (src, roots, name, _out) = resolve_input(file, cfg)?;

    // These dumps all pass through the normal Rust checker. If it refuses, the
    // command stops here: the shadow never grants or denies compilation.
    let tc_input = dump_on(DumpPhase::TcInput, &src, &roots, cfg)
        .map_err(|error| (error, src.clone(), name.clone()))?;
    let resolved = dump_on(DumpPhase::ResolvedSyntax, &src, &roots, cfg)
        .map_err(|error| (error, src.clone(), name.clone()))?;
    let surface = dump_on(DumpPhase::SurfaceSyntax, &src, &roots, cfg)
        .map_err(|error| (error, src.clone(), name.clone()))?;
    let facts_text = dump_on(DumpPhase::TcFacts, &src, &roots, cfg)
        .map_err(|error| (error, src.clone(), name.clone()))?;
    let mut rust_facts: RustFacts = serde_json::from_str(&facts_text).map_err(|error| {
        command_error(
            format!("invalid Rust tc-facts artifact: {error}"),
            &src,
            &name,
        )
    })?;
    let tree = serde_json::from_str(&resolved)
        .map_err(|e| command_error(format!("invalid resolved syntax: {e}"), &src, &name))?;
    rust_facts.references = references(&src, &roots, tree, &mut rust_facts)
        .map_err(|error| (error, src.clone(), name.clone()))?;
    let support = support_declarations(&src, &roots, cfg)
        .map_err(|error| (error, src.clone(), name.clone()))?;
    let oracle = rust_facts
        .decls
        .iter()
        .map(|decl| format!("{} :: {}", decl.name, canonical_scheme(&decl.scheme)))
        .collect::<Vec<_>>()
        .join("\n");
    let mut args = vec![tc_input, resolved, surface, oracle];
    args.extend(support);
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
        .run(args)
        .map_err(|message| command_error(message, &src, &name))?;
    let phase = match checker {
        Checker::Native(_) => "shadow_native",
        Checker::Interpreted(_) => "shadow_eval",
    };
    bootstrap_timing(cfg, phase, &report_source, started.elapsed());
    let protocol_text = String::from_utf8(output).map_err(|error| {
        command_error(
            format!("Prism T1 shadow emitted non-UTF-8 output: {error}"),
            &src,
            &name,
        )
    })?;
    let protocol =
        parse_protocol(&protocol_text).map_err(|message| command_error(message, &src, &name))?;
    Ok(report_for(report_source, rust_facts, protocol))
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

fn report_for(report_source: String, rust_facts: RustFacts, protocol: Protocol) -> BootstrapReport {
    let rust_by_name: HashMap<_, _> = rust_facts
        .decls
        .into_iter()
        .map(|decl| (decl.name, canonical_scheme(&decl.scheme)))
        .collect();
    let mut first = protocol.first;
    let fact_reports = protocol
        .facts
        .into_iter()
        .enumerate()
        .map(|(index, mut fact)| {
            let rust = rust_by_name.get(&fact.name).cloned();
            fact.uses.sort_by_key(|r| r.at);
            let expected = rust_facts
                .references
                .get(&fact.name)
                .map_or_default(Vec::as_slice);
            let constraints = rust_facts.constraints.get(&fact.name);
            fact.constraints.sort_unstable();
            let agrees = rust.as_deref() == Some(fact.scheme.as_str())
                && fact.uses == expected
                && constraints == Some(&fact.constraints);
            if !agrees && first.is_none() {
                let (kind, left, right) = if rust.as_deref() != Some(fact.scheme.as_str()) {
                    ("scheme", rust.clone(), Some(fact.scheme.clone()))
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
                uses: fact.uses,
                name: fact.name,
                rust,
                prism: fact.scheme,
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
            "bootstrap-time\t{phase}\t{:.1}ms\tsource={source}",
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
    let mut saw_diff = false;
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
            [RECORD_FACT, name, scheme, goals] => report.facts.push(ShadowFact {
                constraints: goals.split_terminator(';').map(str::to_owned).collect(),
                uses: Vec::new(),
                name: (*name).to_owned(),
                scheme: (*scheme).to_owned(),
            }),
            [RECORD_DIFF, DIFF_NONE] if !saw_diff => saw_diff = true,
            [RECORD_DIFF, kind, index, rust, prism]
                if !saw_diff && matches!(*kind, DIFF_AT | DIFF_LEFT_END | DIFF_RIGHT_END) =>
            {
                saw_diff = true;
                report.first = Some(Divergence {
                    index: parse_usize(index, "divergence index")?,
                    kind: kind.to_ascii_lowercase().replace('_', "-"),
                    rust: (!rust.is_empty()).then(|| (*rust).to_owned()),
                    prism: (!prism.is_empty()).then(|| (*prism).to_owned()),
                });
            }
            [RECORD_ERROR, message] => {
                return Err(format!("Prism T1 artifact decode failed: {message}"));
            }
            [""] => {}
            _ => return Err(format!("invalid Prism T1 protocol line: {line}")),
        }
    }
    if !saw_header || !saw_coverage || !saw_diff {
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
        fs, parse_protocol, report_for, target_evidence, Config, Path, RustFacts,
        STATUS_DISAGREEMENT,
    };

    // Measure the native worker without charging the Rust producer or clang.
    #[test]
    #[ignore = "writes the input packet for just bootstrap-perf"]
    fn capture_checker_packet() {
        let source = Path::new("../../lib/std/Data/Map.pr");
        let target = target_evidence(source, &Config::default()).unwrap();
        let dir = Path::new("../../target/checker-packet");
        fs::create_dir_all(dir).unwrap();
        fs::write(dir.join("count"), target.args.len().to_string()).unwrap();
        for (index, data) in target.args.iter().enumerate() {
            fs::write(dir.join(index.to_string()), data).unwrap();
        }
    }

    const HEADER: &str = "BOOTSTRAP\t3\tprism-scheme-canon-v2";

    #[test]
    fn protocol_requires_and_decodes_every_singleton_record() {
        let protocol = parse_protocol(&format!(
            "{HEADER}\nCOVERAGE\t7\t9\nFACT\tmain\tInt\t\nDIFF\tAT\t2\tInt\tBool\n"
        ))
        .expect("complete protocol");
        assert_eq!(protocol.supported_nodes, 7);
        assert_eq!(protocol.total_nodes, 9);
        assert_eq!(protocol.facts.len(), 1);
        let first = protocol.first.expect("divergence");
        assert_eq!(first.index, 2);
        assert_eq!(first.kind, "at");
    }

    #[test]
    fn matching_scheme_cannot_mask_missing_evidence() {
        let mut facts: RustFacts =
            serde_json::from_str(r#"{"decls":[{"name":"f","scheme":"Int"}],"nodes":{}}"#).unwrap();
        facts.constraints.insert("f".into(), Vec::new());
        facts.references.insert("f".into(), Vec::new());
        let output = format!(
            "{HEADER}\nCOVERAGE\t1\t1\nFACT\tf\tInt\t\nUSE\tf\t0\tcmp\tParam(0)\nDIFF\tNONE\n"
        );
        let report = report_for(String::new(), facts, parse_protocol(&output).unwrap());
        assert_eq!(report.status, STATUS_DISAGREEMENT);
        assert!(!report.facts[0].agrees);
    }

    #[test]
    fn protocol_rejects_missing_or_duplicate_singleton_records() {
        let missing_coverage = format!("{HEADER}\nDIFF\tNONE\n");
        assert!(parse_protocol(&missing_coverage).is_err());

        let duplicate_diff = format!("{HEADER}\nCOVERAGE\t1\t1\nDIFF\tNONE\nDIFF\tNONE\n");
        assert!(parse_protocol(&duplicate_diff).is_err());

        let impossible_coverage = format!("{HEADER}\nCOVERAGE\t2\t1\nDIFF\tNONE\n");
        assert!(parse_protocol(&impossible_coverage).is_err());
    }

    #[test]
    fn protocol_rejects_a_foreign_scheme_contract() {
        let foreign = "BOOTSTRAP\t3\tprism-scheme-canon-v0\nCOVERAGE\t1\t1\nDIFF\tNONE\n";
        let Err(error) = parse_protocol(foreign) else {
            panic!("mismatched contract must refuse");
        };
        assert!(
            error.contains("scheme contract"),
            "unexpected error: {error}"
        );
    }
}
