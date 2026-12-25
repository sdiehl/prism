//! `prism lint`: judge source files against the house style rules.
//!
//! The Rust front end parses each target and produces its surface-syntax
//! artifact; the rules themselves live in the Prism `lint` package, which
//! judges every document in one session and reports findings on a
//! tab-separated line protocol. The interpreter is the reference executor of
//! that package; a compiled build of it is an accelerator that must print the
//! same protocol. This module walks the targets, hosts the session, and
//! renders the report.

use crate::pkg::trust::private_temp_dir;
use crate::project::{find_manifest, Format, Schema};
use crate::DumpPhase;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{fs, path};

use prism_common::format::FormatTag;
use serde::{Deserialize, Serialize};

use super::{glob_pr, resolve_input, tool_package_source, CmdError, CmdResult};
use crate::error::{Error, SourceMap};
use crate::fmt::decl::fmt_data;
use crate::parse::parse;
use crate::types::{EQ_CLASS, SHOW_CLASS};
use crate::{
    build_cached, build_on, dump_on, interpret_io_on_with_args, with_prelude, Config, OptLevel,
    Root,
};

const REPORT_SCHEMA: FormatTag = FormatTag::new("prism-lint-v1");
const PROTOCOL_VERSION: &str = "1";
const RECORD_RULE: &str = "RULE";
const RECORD_HEADER: &str = "LINT";
const RECORD_SUPPRESSED: &str = "SUPPRESSED";
const RECORD_DERIVE: &str = "DERIVE";
const RECORD_FINDING: &str = "FINDING";
const RECORD_ERROR: &str = "ERROR";
const SURFACE_PHASE: DumpPhase = DumpPhase::SurfaceSyntax;
const NAMESPACE_PHASE: DumpPhase = DumpPhase::Namespace;
// The ambient namespace is dumped against a stub program whose own entry
// point is not a known name.
const NAMESPACE_PROBE: &str = "let main = 0\n";
const ENTRY_NAME: &str = "main";
const BUNDLE_LABEL: &str = "lint rules";
const TOOL_PACKAGE: &str = "lint";
const ENTRY_MODULE: &str = "Lint";
const NATIVE_RULES: &str = "prism-lint";
const ARTIFACT_FILES: &str = "--artifact-files";
const KIB: usize = 1024;
// Compiling the rule package costs about as much as interpreting it over this
// much surface syntax, so a smaller batch with no cached build is interpreted.
const NATIVE_BATCH_BYTES: usize = 512 * KIB;
const LINT_SRC: &str = include_str!("../../../../packages/lint/src/Lint.pr");
const RULES_SRC: &str = include_str!("../../../../packages/lint/src/Rules.pr");
const FINDINGS_SRC: &str = include_str!("../../../../packages/lint/src/Findings.pr");
const PRAGMA_SRC: &str = include_str!("../../../../packages/lint/src/Pragma.pr");
const LIMITS_SRC: &str = include_str!("../../../../packages/lint/src/Limits.pr");
/// The modules the entry point imports, each with the copy compiled into this
/// binary. One home for the family: adding a rule module is one line here.
const RULE_MODULES: &[(&str, &str)] = &[
    ("Rules", RULES_SRC),
    ("Findings", FINDINGS_SRC),
    ("Pragma", PRAGMA_SRC),
    ("Limits", LIMITS_SRC),
];

#[derive(Deserialize)]
struct Namespace {
    defs: Vec<NamespaceDef>,
}

#[derive(Deserialize)]
struct NamespaceDef {
    meta: NamespaceMeta,
}

#[derive(Deserialize)]
struct NamespaceMeta {
    name: String,
}

#[derive(Clone, Copy, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Level {
    Allow,
    Warn,
    Deny,
}

#[derive(Default, Deserialize)]
struct Manifest {
    #[serde(default)]
    lints: Lints,
}

#[derive(Default, Deserialize)]
struct Lints {
    #[serde(default)]
    prism: BTreeMap<String, Level>,
}

impl Lints {
    fn of(schema: &Schema) -> Self {
        let level = |level| match level {
            crate::project::Level::Allow => Level::Allow,
            crate::project::Level::Warn => Level::Warn,
            crate::project::Level::Deny => Level::Deny,
        };
        Self {
            prism: (schema.lints.iter())
                .map(|lint| (lint.rule.clone(), level(lint.level)))
                .collect(),
        }
    }
}

#[derive(Default)]
struct Policy {
    packages: BTreeMap<PathBuf, Lints>,
    files: BTreeMap<String, PathBuf>,
}

impl Policy {
    fn discover(&mut self, file: &Path) -> Result<(), String> {
        let absolute = path::absolute(file).map_err(|e| e.to_string())?;
        let Some(manifest) = find_manifest(&absolute) else {
            return Ok(());
        };
        if !self.packages.contains_key(&manifest) {
            let fail = |reason| format!("{}: {reason}", manifest.display());
            let src = fs::read_to_string(&manifest).map_err(|e| fail(e.to_string()))?;
            // A `prism.toml` is read for its lint table alone, so a manifest still
            // being written lints. A `prism.pr` has only the project it evaluates to.
            let lints = match Format::of(&manifest) {
                Format::Toml => {
                    toml::from_str::<Manifest>(&src)
                        .map_err(|e| fail(e.to_string()))?
                        .lints
                }
                Format::Typed => Lints::of(&Schema::from_typed(&src).map_err(fail)?),
            };
            self.packages.insert(manifest.clone(), lints);
        }
        self.files.insert(file.display().to_string(), manifest);
        Ok(())
    }

    fn validate(&self, codes: &BTreeSet<&str>) -> Result<(), String> {
        for (path, lints) in &self.packages {
            for code in lints.prism.keys() {
                if !codes.contains(code.as_str()) {
                    return Err(format!("{}: unknown lint rule {code}", path.display()));
                }
            }
        }
        Ok(())
    }

    fn level(&self, path: &str, code: &str) -> Option<Level> {
        self.packages
            .get(self.files.get(path)?)?
            .prism
            .get(code)
            .copied()
    }
}

#[derive(Serialize)]
struct Finding {
    #[serde(skip)]
    derive_candidate: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    level: Option<Level>,
    code: String,
    path: String,
    line: usize,
    col: usize,
    span: [usize; 2],
    message: String,
}

#[derive(Serialize)]
struct LintReport {
    schema: FormatTag,
    files: usize,
    suppressed: usize,
    findings: Vec<Finding>,
}

/// How one run executes the rule package.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Executor {
    /// Run the compiled rules when a build of them is cached or the batch is
    /// large enough to pay for compiling them, and interpret otherwise.
    Auto,
    /// Always interpret: the reference the compiled rules must agree with.
    Interpret,
    /// Always run the compiled rules, and fail when they cannot be built or run.
    Native,
}

impl Executor {
    /// The executor the command-line switches select; neither means `Auto`.
    #[must_use]
    pub const fn of(interpret: bool, native: bool) -> Self {
        match (interpret, native) {
            (true, _) => Self::Interpret,
            (false, true) => Self::Native,
            (false, false) => Self::Auto,
        }
    }
}

/// The compiled rule package in a private directory, beside the documents
/// staged for it; the directory goes when the run ends.
struct NativeRules(PathBuf);

impl Drop for NativeRules {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl NativeRules {
    // A cached build is taken as is; `compile` says whether a missing one is
    // worth building.
    fn prepare(
        src: &str,
        roots: &[Root],
        compile: bool,
        cfg: &Config,
    ) -> Result<Option<Self>, Error> {
        let rules = Self(private_temp_dir(NATIVE_RULES).map_err(Error::Io)?);
        let tool = rules.0.join(NATIVE_RULES);
        // The executable is reused whole across runs, so one object serves it
        // better than thousands of separately compiled ones.
        let mut tool_cfg = cfg.clone();
        tool_cfg.set_timing(None);
        tool_cfg.update_flags(|flags| flags.scc_backend = false);
        if build_cached(src, roots, &tool, &tool_cfg)? {
            return Ok(Some(rules));
        }
        if !compile {
            return Ok(None);
        }
        build_on(src, roots, &tool, &tool_cfg)?;
        Ok(Some(rules))
    }

    // Documents travel as files: one surface artifact can exceed the operating
    // system argument limit.
    fn run(&self, known: &str, documents: &[(String, String)]) -> Result<Vec<u8>, String> {
        let mut command = Command::new(self.0.join(NATIVE_RULES));
        command
            .arg(ARTIFACT_FILES)
            .arg(known)
            .arg(documents.len().to_string());
        for (index, (surface, path)) in documents.iter().enumerate() {
            let staged = self.0.join(index.to_string());
            fs::write(&staged, surface).map_err(|e| format!("staging lint document: {e}"))?;
            command.arg(staged).arg(path);
        }
        let output = command
            .output()
            .map_err(|e| format!("starting native lint rules: {e}"))?;
        if !output.status.success() {
            return Err(format!(
                "native lint rules failed ({}): {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        Ok(output.stdout)
    }
}

// The protocol text of the compiled rules, or `None` when this run should be
// interpreted. Under `Auto` a host that cannot build or run the tool still
// lints, because the interpreter is the reference; `Native` reports the failure.
fn native_protocol(
    executor: Executor,
    src: &str,
    roots: &[Root],
    known: &str,
    documents: &[(String, String)],
    cfg: &Config,
) -> Result<Option<Vec<u8>>, String> {
    let surface_bytes: usize = documents.iter().map(|(surface, _)| surface.len()).sum();
    let compile = match executor {
        Executor::Interpret => return Ok(None),
        Executor::Native => true,
        Executor::Auto => surface_bytes >= NATIVE_BATCH_BYTES,
    };
    let ran = NativeRules::prepare(src, roots, compile, cfg)
        .map_err(|e| format!("native lint rules failed to build: {e}"))
        .and_then(|rules| rules.map(|rules| rules.run(known, documents)).transpose());
    match ran {
        Err(_) if executor == Executor::Auto => Ok(None),
        ran => ran,
    }
}

/// Judge `paths` against the house style rules.
///
/// Paths are files, or directories walked for `.pr` files. Findings fail the
/// exit code unless `advisory` is set; suppressions via `-- lint: allow(..)`
/// pragmas are counted, never silent.
pub fn lint_cmd(
    paths: &[PathBuf],
    json: bool,
    advisory: bool,
    executor: Executor,
    cfg: &Config,
) -> CmdResult {
    let targets = collect_targets(paths);
    if targets.is_empty() {
        println!("no .pr files to lint");
        return Ok(());
    }

    let std_roots = vec![Root::Embedded(crate::stdlib::STDLIB)];
    let namespace_text = dump_on(
        NAMESPACE_PHASE,
        &with_prelude(NAMESPACE_PROBE),
        &std_roots,
        cfg,
    )
    .map_err(|e| (e, String::new(), NAMESPACE_PHASE.to_string()))?;
    let known = known_names(&namespace_text).map_err(|m| lint_error(m, ""))?;

    // Rust parses every target up front; the package only ever sees decoded
    // surface artifacts. Explicitly named files must parse, while files
    // reached by walking a directory are skipped with a notice, so one
    // unparseable fixture cannot fail a whole-tree run.
    let mut policy = Policy::default();
    let mut inputs = BTreeMap::new();
    let mut documents = Vec::new();
    for (path, strict) in &targets {
        policy.discover(path).map_err(|m| lint_error(m, ""))?;
        let (src, roots, name, _out) = resolve_input(path, cfg)?;
        match dump_on(SURFACE_PHASE, &src, &roots, cfg) {
            Ok(surface) => {
                let path = path.display().to_string();
                inputs.insert(
                    path.clone(),
                    (SourceMap::new(&src).user().to_owned(), roots),
                );
                documents.push((surface, path));
            }
            Err(e) if *strict => return Err((e, src, name)),
            Err(_) => eprintln!("{}: skipped (does not parse)", path.display()),
        }
    }

    let known = known.join("\n");
    let files = documents.len();

    let rules = tool_package_source(TOOL_PACKAGE, ENTRY_MODULE, LINT_SRC, cfg)
        .map_err(|e| lint_error(e.to_string(), ""))?;
    let mut modules = BTreeMap::new();
    for (module, embedded) in RULE_MODULES {
        let source = tool_package_source(TOOL_PACKAGE, module, embedded, cfg)
            .map_err(|e| lint_error(e.to_string(), ""))?;
        modules.insert((*module).to_owned(), source);
    }
    let roots = vec![
        Root::source_bundle(BUNDLE_LABEL.into(), modules),
        Root::Embedded(crate::stdlib::STDLIB),
    ];

    let program = with_prelude(&rules);
    let output = match native_protocol(executor, &program, &roots, &known, &documents, cfg)
        .map_err(|m| lint_error(m, ""))?
    {
        Some(output) => output,
        None => interpreted_protocol(&program, &roots, known, documents, cfg)?,
    };
    let protocol_text = String::from_utf8(output)
        .map_err(|e| lint_error(format!("lint rules emitted non-UTF-8 output: {e}"), ""))?;
    let (mut findings, suppressed) =
        parse_protocol(&protocol_text, &policy).map_err(|m| lint_error(m, ""))?;

    findings.retain(|f| {
        !f.derive_candidate
            || inputs
                .get(&f.path)
                .is_some_and(|(src, roots)| derives_check(src, roots, cfg, f))
    });

    let report = LintReport {
        schema: REPORT_SCHEMA,
        files,
        suppressed,
        findings,
    };
    if json {
        let rendered = serde_json::to_string_pretty(&report)
            .map_err(|e| lint_error(format!("could not encode lint report: {e}"), ""))?;
        println!("{rendered}");
    } else {
        render_text(&report);
    }
    let errors = report
        .findings
        .iter()
        .filter(|f| f.level != Some(Level::Warn))
        .count();
    if !advisory && errors > 0 {
        return Err(lint_error(format!("{errors} lint findings"), ""));
    }
    Ok(())
}

// The reference executor: one interpreted session that receives every
// document's text as an argument.
fn interpreted_protocol(
    program: &str,
    roots: &[Root],
    known: String,
    documents: Vec<(String, String)>,
    cfg: &Config,
) -> Result<Vec<u8>, CmdError> {
    let mut args = vec![known, documents.len().to_string()];
    for (surface, path) in documents {
        args.push(surface);
        args.push(path);
    }
    // The rules judge already-parsed syntax; Core optimization cannot improve
    // their judgment and is disproportionately expensive for an interpreted
    // lint pass.
    let mut shadow_cfg = cfg.clone().use_level(OptLevel::O0);
    shadow_cfg.set_timing(None);
    let mut output = Vec::new();
    interpret_io_on_with_args(
        program,
        roots,
        &mut output,
        &mut &b""[..],
        &shadow_cfg,
        args,
    )
    .map_err(|e| lint_error(format!("lint rules failed to run: {e}"), ""))?;
    Ok(output)
}

// Check the proposed declaration in its original module. This uses the
// compiler's instance resolution, including imports, aliases, constraints and
// handwritten instances. Suppressed proposals never pay for a checker run.
fn derives_check(src: &str, roots: &[Root], cfg: &Config, finding: &Finding) -> bool {
    let Ok(parsed) = parse(src) else { return false };
    let Some(mut data) = parsed
        .program
        .types
        .into_iter()
        .find(|d| [d.span.start, d.span.end] == finding.span)
    else {
        return false;
    };
    for class in [EQ_CLASS, SHOW_CLASS] {
        if !data.deriving.iter().any(|(name, _)| name == class) {
            data.deriving.push((class.to_owned(), data.span));
        }
    }
    let mut candidate = src.to_owned();
    candidate.replace_range(data.span.start..data.span.end, &fmt_data(&data));
    // A nested module imports from the package source root. Standalone
    // lint-only manifests may have no buildable project.
    if let Ok(path) = path::absolute(&finding.path) {
        if let Ok(search) = crate::search_path(&path, cfg.flags()) {
            return crate::check_on_in(&search.with_prelude(&candidate), &search.roots, cfg)
                .is_ok();
        }
    }
    crate::check_on_in(&with_prelude(&candidate), roots, cfg).is_ok()
}

fn lint_error(message: String, src: &str) -> CmdError {
    (
        Error::ResolveCommand(message),
        src.to_owned(),
        String::new(),
    )
}

// Files to lint: named files as strict targets, directories walked for `.pr`
// files as lenient ones, the current directory when nothing is named.
fn collect_targets(paths: &[PathBuf]) -> Vec<(PathBuf, bool)> {
    let mut targets: Vec<(PathBuf, bool)> = Vec::new();
    if paths.is_empty() {
        targets.extend(glob_pr(Path::new(".")).into_iter().map(|p| (p, false)));
    } else {
        for p in paths {
            if p.is_dir() {
                targets.extend(glob_pr(p).into_iter().map(|q| (q, false)));
            } else {
                targets.push((p.clone(), true));
            }
        }
    }
    targets.sort();
    targets.dedup();
    targets
}

// The flat ambient namespace: every undotted definition name from the
// namespace artifact. Top-level user functions share this namespace with the
// prelude, so any of these names silently captures.
fn known_names(namespace_text: &str) -> Result<Vec<String>, String> {
    let namespace: Namespace = serde_json::from_str(namespace_text)
        .map_err(|e| format!("invalid namespace artifact: {e}"))?;
    let mut known: Vec<String> = namespace
        .defs
        .into_iter()
        .map(|def| def.meta.name)
        .filter(|name| !name.contains('.') && name != ENTRY_NAME)
        .collect();
    known.sort();
    known.dedup();
    Ok(known)
}

fn parse_protocol(text: &str, policy: &Policy) -> Result<(Vec<Finding>, usize), String> {
    let mut findings = Vec::new();
    let mut suppressed = 0usize;
    let mut codes = BTreeSet::new();
    let mut saw_header = false;
    for line in text.lines() {
        let fields: Vec<_> = line.split('\t').collect();
        match fields.as_slice() {
            [RECORD_HEADER, PROTOCOL_VERSION] if !saw_header => saw_header = true,
            [RECORD_RULE, code] => {
                codes.insert(*code);
            }
            [RECORD_SUPPRESSED, _path, count] => {
                suppressed += parse_number(count, "suppressed count")?;
            }
            [tag @ (RECORD_FINDING | RECORD_DERIVE), code, path, line_no, col, lo, hi, message] => {
                let level = policy.level(path, code);
                if level == Some(Level::Allow) {
                    suppressed += 1;
                    continue;
                }
                findings.push(Finding {
                    derive_candidate: *tag == RECORD_DERIVE,
                    level,
                    code: (*code).to_owned(),
                    path: (*path).to_owned(),
                    line: parse_number(line_no, "finding line")?,
                    col: parse_number(col, "finding column")?,
                    span: [
                        parse_number(lo, "finding span start")?,
                        parse_number(hi, "finding span end")?,
                    ],
                    message: (*message).to_owned(),
                });
            }
            [RECORD_ERROR, path, message] => {
                return Err(format!("lint artifact decode failed for {path}: {message}"));
            }
            [""] => {}
            _ => return Err(format!("invalid lint protocol line: {line}")),
        }
    }
    if !saw_header {
        return Err("incomplete lint protocol".into());
    }
    policy.validate(&codes)?;
    Ok((findings, suppressed))
}

fn parse_number(text: &str, label: &str) -> Result<usize, String> {
    text.parse()
        .map_err(|_| format!("invalid {label} in lint protocol: {text}"))
}

fn render_text(report: &LintReport) {
    for f in &report.findings {
        let label = if f.level == Some(Level::Warn) {
            "warning: "
        } else {
            ""
        };
        println!(
            "{}:{}:{}: {label}[{}] {}",
            f.path, f.line, f.col, f.code, f.message
        );
    }
    println!(
        "{} files, {} findings, {} suppressed",
        report.files,
        report.findings.len(),
        report.suppressed
    );
}

#[cfg(test)]
mod tests {
    use super::{known_names, parse_protocol, PRAGMA_SRC};
    use crate::PRAGMA_MARKER;

    /// Both pragma spellings the rule package declares carry the marker the doc
    /// generator strips, so a suppression can never reach a published page.
    #[test]
    fn pragma_marker_matches_the_rule_package() {
        for form in ["-- lint: allow(", "-- lint: allow-file("] {
            assert!(
                PRAGMA_SRC.contains(&format!("\"{form}\"")),
                "`Pragma.pr` no longer declares `{form}`"
            );
            assert!(
                form.contains(PRAGMA_MARKER),
                "`{form}` does not carry the marker the doc generator strips"
            );
        }
    }

    #[test]
    fn protocol_decodes_findings_and_sums_suppressions() {
        let text = "LINT\t1\nSUPPRESSED\ta.pr\t2\nFINDING\tL0101\ta.pr\t3\t5\t40\t60\tdeep\nSUPPRESSED\tb.pr\t1\n";
        let (findings, suppressed) =
            parse_protocol(text, &super::Policy::default()).expect("complete protocol");
        assert_eq!(suppressed, 3);
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].code, "L0101");
        assert_eq!(findings[0].span, [40, 60]);
    }

    #[test]
    fn protocol_rejects_missing_header_and_decode_errors() {
        assert!(parse_protocol("SUPPRESSED\ta.pr\t0\n", &super::Policy::default()).is_err());
        assert!(parse_protocol(
            "LINT\t1\nERROR\ta.pr\tbad schema\n",
            &super::Policy::default()
        )
        .is_err());
    }

    #[test]
    fn known_names_keeps_only_the_flat_namespace() {
        let text = r#"{"defs": [
            {"meta": {"name": "map"}},
            {"meta": {"name": "Data.List.map"}},
            {"meta": {"name": "main"}},
            {"meta": {"name": "map"}}
        ]}"#;
        let known = known_names(text).expect("valid namespace");
        assert_eq!(known, vec!["map".to_owned()]);
    }
}
