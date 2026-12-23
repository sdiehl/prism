//! Corpus discovery and interpreter-reference helpers shared by the parity
//! oracles (`tests/parity.rs`, `tests/tier_parity.rs`). One definition of "the
//! runnable corpus" keeps the two gates diffing the same programs.

// Each test target compiles this module independently and not every target
// uses every helper, so per-target dead-code analysis would otherwise warn. A
// test binary is its own crate root, so `pub` here is crate-visible only;
// rustc's unreachable_pub and clippy's redundant_pub_crate disagree about the
// spelling, and we side with plain `pub`.
#![allow(dead_code, unreachable_pub)]

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write;
use std::mem::size_of;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};
use std::{env, fs, thread};

#[cfg(feature = "native")]
use prism::build_on;
use prism::error::Error;
use prism::eval::Run;
use prism::store::disk::Store;
use prism::{commit_to_store, default_roots, with_prelude};
use serde_json::Value;

/// Scratch directories and the compiler binary under test.
mod scratch;
pub use scratch::*;

/// Type-directed generator of small well-typed programs for the differential
/// determinism gate; shared so every fuzz harness diffs the same fragment.
pub mod fuzzgen;

/// Invoke the CLI against the fixture's isolated store.
pub fn run_with_store(store: &Path, args: &[&str]) -> Output {
    prism()
        .args(args)
        .env("PRISM_STORE_PATH", store)
        .output()
        .unwrap()
}

/// Report both streams if the command failed before decoding the response.
#[track_caller]
pub fn success_json(output: &Output) -> Value {
    assert_success(output);
    serde_json::from_slice(&output.stdout).unwrap()
}

/// Commit the fixture with the default prelude and return the resulting store.
pub fn commit_program(prog: &str, root: &Path) -> Store {
    let cfg = store_cfg(root.to_path_buf());
    commit_to_store(&with_prelude(prog), &default_roots(Path::new(".")), &cfg)
        .expect("commit_to_store");
    Store::open_or_create(root).expect("open store")
}

/// Compile one parity case using the same roots and cache policy as the interpreter.
#[cfg(feature = "native")]
pub fn build_quiet(src: &str, out: &Path) -> Result<(), Error> {
    build_on(src, &default_roots(Path::new(".")), out, &quiet_cfg())
}

/// The env var that turns on the runtime's live-cell balance report.
pub const CHECK_LEAKS: &str = "PRISM_CHECK_LEAKS";
/// The env var that turns on the runtime's cumulative cell-allocation report.
pub const ALLOC_STATS: &str = "PRISM_ALLOC_STATS";
/// The env var that turns on the runtime's in-place reuse report.
pub const REUSE_STATS: &str = "PRISM_REUSE_STATS";

/// Every counter the C runtime reports writes one `prism: <n> <suffix>` line to
/// stderr under its own env var. This is the one home for that family: an oracle
/// that arms a counter strips the reports out of the program's own stderr with
/// [`program_stderr`] and reads a value back with [`counter_report`], so no
/// harness re-types the line format.
///
/// The list must name every counter the runtime can emit, not only the ones a
/// gate reads back, because an oracle that arms one counter still has to strip
/// its neighbours: the parity gate arms the balance and the allocation reports
/// together, so an unlisted line from either lands in the observation trace and
/// diverges the whole corpus against an interpreter that never printed it.
/// [`counter_reports_are_registered`] holds the list against the runtime source.
const COUNTER_PREFIX: &str = "prism: ";
pub const LEAKED_SUFFIX: &str = " cells leaked";
pub const ALLOCATED_SUFFIX: &str = " cells allocated";
/// Companion byte total to [`ALLOCATED_SUFFIX`], reported under the same env var.
/// Cells are not one size, so a pass that stops copying a payload and starts
/// sharing it moves this and leaves the count alone.
pub const ALLOCATED_BYTES_SUFFIX: &str = " cell bytes allocated";
pub const REUSED_SUFFIX: &str = " cells reused";
const EFF_OPS_SUFFIX: &str = " eff ops allocated";
const DRIVE_STEPS_SUFFIX: &str = " drive steps";
const PROMOTED_SUFFIX: &str = " cells promoted";
const PROMOTION_SHARED_SUFFIX: &str = " promotion copies shared";
const PROMOTION_NODES_SUFFIX: &str = " promotion nodes visited";
const PROMOTION_EDGES_SUFFIX: &str = " promotion edges visited";
const RC_INCS_SUFFIX: &str = " rc increments";
const RC_CELL_INCS_SUFFIX: &str = " rc increments on cells";
const RC_DECS_SUFFIX: &str = " rc decrements";
const RC_CELL_DECS_SUFFIX: &str = " rc decrements on cells";
const CLOSURES_SUFFIX: &str = " closures allocated";
const QUEUE_LEAVES_SUFFIX: &str = " continuation leaves allocated";
const QUEUE_NODES_SUFFIX: &str = " continuation nodes allocated";
const DYNAMIC_OPS_SUFFIX: &str = " dynamic op envelopes";
/// One line per operation. The runtime appends the operation id.
const OP_ENVELOPES_SUFFIX: &str = " op envelopes id=%zu";
/// Opens a format argument inside a registered suffix.
const FORMAT_ARGUMENT: char = '%';
const COUNTER_SUFFIXES: &[&str] = &[
    LEAKED_SUFFIX,
    ALLOCATED_SUFFIX,
    ALLOCATED_BYTES_SUFFIX,
    REUSED_SUFFIX,
    EFF_OPS_SUFFIX,
    DRIVE_STEPS_SUFFIX,
    " regions entered",
    " regions exited",
    " scratch buffers",
    " promotion walks skipped",
    PROMOTED_SUFFIX,
    PROMOTION_SHARED_SUFFIX,
    PROMOTION_NODES_SUFFIX,
    PROMOTION_EDGES_SUFFIX,
    RC_INCS_SUFFIX,
    RC_CELL_INCS_SUFFIX,
    RC_DECS_SUFFIX,
    RC_CELL_DECS_SUFFIX,
    CLOSURES_SUFFIX,
    QUEUE_LEAVES_SUFFIX,
    QUEUE_NODES_SUFFIX,
    DYNAMIC_OPS_SUFFIX,
    OP_ENVELOPES_SUFFIX,
];
/// A balanced run leaks nothing.
const NO_LEAKED_CELLS: i64 = 0;
/// Position of the count in a `prism: <n> <suffix>` report.
const COUNTER_VALUE_FIELD: usize = 1;

/// Whether `line` is one of the runtime's counter reports rather than output the
/// program itself wrote.
fn is_counter_report(line: &str) -> bool {
    let line = line.trim_end();
    line.starts_with(COUNTER_PREFIX) && COUNTER_SUFFIXES.iter().any(|s| ends_report(line, s))
}

/// Whether `line` ends in `suffix`, reading a format argument as any tail.
fn ends_report(line: &str, suffix: &str) -> bool {
    match suffix.split_once(FORMAT_ARGUMENT) {
        Some((fixed, _)) => line.contains(fixed),
        None => line.ends_with(suffix),
    }
}

/// Directory holding the C runtime sources, relative to the crate root tests run
/// from.
const RUNTIME_DIR: &str = "runtime";
/// A counter report's format string, up to and after the counted value. Keying on
/// `%ld` is what separates a counter from a genuine diagnostic: `read_file`'s
/// failure line also opens with [`COUNTER_PREFIX`] but interpolates a `%s`, and it
/// is program-visible stderr that must never be stripped.
const REPORT_FORMAT_OPEN: &str = "\"prism: %ld ";
const REPORT_FORMAT_CLOSE: &str = "\\n";

/// [`COUNTER_SUFFIXES`] and the runtime name the same set of counters, in two
/// languages, and nothing but this test makes them agree. Read the format strings
/// back out of the C source and check both directions: an unregistered report is
/// the expensive failure (it lands in the observation trace and diverges every
/// parity case against an interpreter that never printed it), and a registered
/// suffix the runtime no longer emits is a stale strip rule that would hide a
/// future line of real program output.
pub fn counter_reports_are_registered() {
    let mut emitted = Vec::new();
    let entries =
        fs::read_dir(RUNTIME_DIR).unwrap_or_else(|e| panic!("cannot read {RUNTIME_DIR}: {e}"));
    for entry in entries {
        let path = entry.expect("runtime directory entry").path();
        if path.extension().and_then(|e| e.to_str()) != Some("c") {
            continue;
        }
        let src = fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
        for rest in src.split(REPORT_FORMAT_OPEN).skip(1) {
            // The literal ends at the next quote; these format strings escape none.
            let literal = &rest[..rest.find('"').expect("unterminated format string")];
            let suffix = literal
                .strip_suffix(REPORT_FORMAT_CLOSE)
                .expect("counter report is one whole line");
            emitted.push((path.clone(), format!(" {suffix}")));
        }
    }

    let unregistered: Vec<_> = emitted
        .iter()
        .filter(|(_, suffix)| !COUNTER_SUFFIXES.contains(&suffix.as_str()))
        .map(|(path, suffix)| format!("  {} emits {suffix:?}", path.display()))
        .collect();
    assert!(
        unregistered.is_empty(),
        "the runtime emits counter reports this module does not strip:\n{}",
        unregistered.join("\n")
    );

    let stale: Vec<_> = COUNTER_SUFFIXES
        .iter()
        .filter(|suffix| !emitted.iter().any(|(_, e)| e == *suffix))
        .collect();
    assert!(
        stale.is_empty(),
        "these registered suffixes are no longer emitted by the runtime: {stale:?}"
    );
}

/// The memo has to hand back exactly what the interpreter said, including a
/// terminal output with blank lines and no final newline, and a refusal has to
/// stay a refusal: a decode that dropped either would quietly change the
/// reference every native oracle diffs against.
pub fn interpreter_memo_round_trips() {
    let tmp = TempDir::new("reference", "memo");
    let dir = tmp.path();
    let identity = GateCacheIdentity::new("memo-test".to_string());
    let runs = r#"fn main() =
  println("a")
  println("")
  print("b")
"#;
    let refused = r"fn main() =
  println(undefined_name)
";

    let (first, served) = reference_in(Some(dir), &identity, runs, true).expect("runs");
    assert_eq!(served, Served::Interpreted);
    assert_eq!(first.term, "a\n\nb");
    let (second, served) = reference_in(Some(dir), &identity, runs, true).expect("memo");
    assert_eq!((second, served), (first, Served::Memo));

    let cold = reference_in(Some(dir), &identity, refused, true).expect_err("refused");
    let before = INTERPRETATIONS.load(Ordering::Relaxed);
    let warm = reference_in(Some(dir), &identity, refused, true).expect_err("memo refusal");
    assert_eq!(warm, cold);
    assert_eq!(INTERPRETATIONS.load(Ordering::Relaxed), before);
}

/// The value the runtime reported for the counter named by `suffix`, or `None`
/// when that counter did not report (its env var was not set) or its line is
/// malformed. Callers that armed the counter treat `None` as a failure: a missing
/// report means the measurement never happened, never that it was zero.
pub fn counter_report(stderr: &str, suffix: &str) -> Option<i64> {
    stderr
        .lines()
        .map(str::trim_end)
        .find(|l| l.starts_with(COUNTER_PREFIX) && l.ends_with(suffix))?
        .split_whitespace()
        .nth(COUNTER_VALUE_FIELD)?
        .parse()
        .ok()
}

/// Build `full` to a native binary, run it once with each of `stat_envs` armed,
/// and read one counter per `suffixes` entry back from the runtime's stderr
/// report. The one build/run/read path behind every counter-pinning gate, so no
/// harness re-implements the spawn, the cleanup, or the report parse. A missing
/// report line is an error, never a zero: the counter was armed, so silence
/// means the measurement did not happen.
pub fn stat_build_counters(
    full: &str,
    tag: &str,
    stat_envs: &[&str],
    suffixes: &[&str],
    build: impl Fn(&str, &Path) -> Result<(), Error>,
) -> Result<Vec<i64>, String> {
    // `tag` may be a path-like label; keep the temp binary's name a single
    // component.
    let bin = temp_bin(&tag.replace(['/', '.', ' '], "_"), "stat");
    if let Err(e) = build(full, &bin) {
        cleanup_bin(&bin);
        return Err(format!("{tag}: build failed: {e}"));
    }
    let mut cmd = Command::new(&bin);
    for stat_env in stat_envs {
        cmd.env(stat_env, "1");
    }
    let out = cmd.output();
    cleanup_bin(&bin);
    let out = out.map_err(|e| format!("{tag}: spawn failed: {e}"))?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    suffixes
        .iter()
        .map(|suffix| {
            counter_report(&stderr, suffix)
                .ok_or_else(|| format!("{tag}: no `{suffix}` report in stderr: {stderr:?}"))
        })
        .collect()
}
/// Opt-in memoization of verified native cases: set it to skip programs whose
/// complete toolchain fingerprint is unchanged since a previous green run.
const GATE_CACHE: &str = "PRISM_GATE_CACHE";
/// A runtime compiler-tool source override is outside the repository roots a
/// reusable receipt commits to. Even source-fingerprint mode cannot prove what
/// an arbitrary external directory contained, so enabling the override makes
/// every gate run cold and prevents it from writing a misleading green marker.
const TOOL_PACKAGES_ROOT: &str = "PRISM_TOOL_PACKAGES_ROOT";
/// Selects how the compiler half of the cache key is fingerprinted. Unset (the
/// default) hashes the test executable itself, maximally conservative and stable
/// between local runs where cargo does not rebuild. Set to `source` to hash the
/// source inputs instead (`COMPILER_SOURCE_ROOTS` plus `ORACLE_SOURCE_ROOTS`:
/// `src/`, `crates/`, `runtime/`, `lib/`, the manifests, and the harness code
/// under `tests/`), a fingerprint that is reproducible across machines, so a
/// persisted cache hits across CI runners where the executable is not
/// byte-reproducible.
const GATE_FINGERPRINT: &str = "PRISM_GATE_FINGERPRINT";
/// The value of `PRISM_GATE_FINGERPRINT` that selects the source-tree hash.
const FINGERPRINT_SOURCE: &str = "source";
/// The compiler-source roots hashed in `source` fingerprint mode: everything that
/// compiles into the test binary and can therefore move native output. A change
/// under any of these re-runs the whole gate; a change elsewhere (docs, plans)
/// leaves the cache warm.
const COMPILER_SOURCE_ROOTS: &[&str] = &[
    "src",
    "crates",
    "runtime",
    "lib",
    // Package sources compiled into the binary via `include_str!` (the lint
    // rules and the bootstrap checker); outside `src/`, so they must be named
    // here or a change to them leaves the source fingerprint unmoved.
    "packages/lint/src",
    "packages/tc/src",
    "build.rs",
    "Cargo.lock",
    "Cargo.toml",
    "rust-toolchain.toml",
];
/// The oracle's own roots, hashed in `source` fingerprint mode beside the
/// compiler's. A verdict is only as strong as the check that recorded it, so a
/// marker written by a weaker oracle must never be served to a stronger one:
/// without these, strengthening a parity check leaves the fingerprint unmoved
/// and the strengthened check is skipped corpus-wide while reporting green.
/// Executable-hash mode gets this for free, the harness being part of the binary
/// it hashes; `source` mode does not.
///
/// Only harness *code* is hashed (see `ORACLE_SOURCE_EXT`). The corpus programs
/// under `tests/cases` already enter every key through the program source
/// itself, and the fixture and snapshot corpora are inputs to other gates
/// entirely, so hashing either would invalidate every native verdict on an
/// unrelated regeneration while covering nothing this key does not already
/// cover. A data file an oracle pulls in with `include_str!` is the exception to
/// watch: it compiles into the harness without carrying the code extension, so a
/// cached oracle that grows one must name that path here.
const ORACLE_SOURCE_ROOTS: &[&str] = &["tests"];
/// The extension that makes a file under [`ORACLE_SOURCE_ROOTS`] oracle code
/// rather than corpus or fixture data.
const ORACLE_SOURCE_EXT: &str = "rs";
/// The backend-opt level the native build compiles at, part of the cache key so
/// a different `-O` invalidates. Mirrors the driver default.
const DEFAULT_BACKEND_OPT: &str = "2";
/// Environment knobs that can change generated code, runtime behavior, or the
/// diagnostics a gate treats as build-affecting. These are identity inputs for
/// cached native oracle artifacts, not hidden ambient state.
const BEHAVIOR_ENV: &[&str] = &[
    "PRISM_CORE_LINT",
    "PRISM_VERIFY_OPT",
    "PRISM_RT_CHECKS",
    "PRISM_NATIVE_KONT_FRAMES",
    "PRISM_OPT_LEVEL",
    "PRISM_BACKEND_OPT",
    "PRISM_DIRECT_OBJECT",
    "PRISM_NO_SPECIALIZE",
    "PRISM_FUSE",
    "PRISM_SCHEDULER",
    "PRISM_ERASURES",
    "PRISM_EFFECT_ROUTE",
    "PRISM_PASS_FUEL",
    "PRISM_THREAD_NONTAIL",
    "PRISM_CC_FLAGS",
];

pub fn cc() -> String {
    env::var("PRISM_CC").unwrap_or_else(|_| "clang".into())
}

pub fn have(tool: &str) -> bool {
    Command::new(tool)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// Assert a C compiler is reachable, panicking with an actionable message if
/// not. The native oracles are meaningless without one, so its absence fails
/// the test loudly rather than passing vacuously.
pub fn require_cc() {
    assert!(
        have(&cc()),
        r"C compiler `{}` not found (set PRISM_CC). The native parity oracle requires it; install clang or LLVM so the native backend is exercised.",
        cc()
    );
}

pub fn source(path: &Path) -> String {
    prism::with_prelude(&fs::read_to_string(path).unwrap())
}

/// The interpreter's real terminal output, byte-for-byte what a native binary's
/// stdout must equal. `term` (not a join over `out`) preserves the
/// print/println distinction: a bare `print` adds no newline. Never memoized:
/// the capability suites call this to exercise the interpreter itself.
pub fn interpreted(full: &str) -> String {
    prism::interpret(full).unwrap().term
}

/// Everything a native oracle compares against the interpreter, and nothing
/// derived from wall time: the terminal output, the exit status the native
/// `main` shim would report, and the machine steps the cost manifest pins.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reference {
    pub term: String,
    pub exit: u8,
    pub steps: usize,
}

impl Reference {
    fn of(run: &Run) -> Self {
        Self {
            term: run.term.clone(),
            exit: canonical_exit(run),
            steps: run.steps,
        }
    }

    fn encode(&self) -> String {
        format!("{}\n{}\n{}", self.exit, self.steps, self.term)
    }

    fn decode(record: &str) -> Option<Self> {
        let mut fields = record.splitn(REFERENCE_FIELDS, '\n');
        let exit = fields.next()?.parse().ok()?;
        let steps = fields.next()?.parse().ok()?;
        let term = fields.next()?.to_string();
        Some(Self { term, exit, steps })
    }
}

/// Lines in an encoded [`Reference`]: exit, steps, then the terminal output,
/// which may itself contain newlines and so comes last.
const REFERENCE_FIELDS: usize = 3;
/// The gate-cache subdirectory holding interpreter references.
const REFERENCE_MEMO_DIR: &str = "interpreter";
/// The oracle tag that keys a reference apart from every native verdict.
const REFERENCE_MEMO_TAG: &str = "interpreter-reference";

/// Interpretations actually performed by this process through the corpus
/// helpers, memo hits excluded. Reported in the oracle timing split so a warm
/// run can show it interpreted nothing.
static INTERPRETATIONS: AtomicUsize = AtomicUsize::new(0);

/// Staging-file counter, so concurrent writers in one process never collide.
static MEMO_WRITES: AtomicUsize = AtomicUsize::new(0);

/// Whether a reference came from the memo or from running the interpreter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Served {
    Memo,
    Interpreted,
}

/// The interpreter reference memo directory, present exactly when the gate
/// cache is: the cold gate stays cold, and `gate-fast` and CI share one
/// interpretation per program per compiler fingerprint.
fn reference_memo_dir() -> Option<PathBuf> {
    let dir = gate_cache_dir()?.join(REFERENCE_MEMO_DIR);
    fs::create_dir_all(&dir).ok()?;
    Some(dir)
}

fn interpret_reference(full: &str) -> Result<Reference, String> {
    INTERPRETATIONS.fetch_add(1, Ordering::Relaxed);
    timed(OracleStep::Interpret, || prism::interpret(full))
        .map(|run| Reference::of(&run))
        .map_err(|e| e.to_string())
}

/// A memo record that is not a [`Reference`]: the interpreter refused the
/// program, followed by its error.
const REFUSED_RECORD: &str = "refused\n";

/// Read the interpreter's verdict on `full` from `dir`, or interpret it. Only
/// the corpus membership check passes `record = true`, after its off-platform
/// filter, so the memo holds verdicts for on-platform programs alone. A refusal
/// is recorded too: the interpreter is a pure function of the program, and a
/// warm membership pass that re-ran every library file and error case would
/// not be warm.
pub fn reference_in(
    dir: Option<&Path>,
    identity: &GateCacheIdentity,
    full: &str,
    record: bool,
) -> Result<(Reference, Served), String> {
    let path = dir.map(|d| d.join(cache_key_with_identity(full, REFERENCE_MEMO_TAG, identity)));
    if let Some(found) = path.as_ref().and_then(|p| fs::read_to_string(p).ok()) {
        if let Some(refusal) = found.strip_prefix(REFUSED_RECORD) {
            return Err(refusal.to_string());
        }
        if let Some(reference) = Reference::decode(&found) {
            return Ok((reference, Served::Memo));
        }
    }
    let verdict = interpret_reference(full);
    if let (true, Some(path)) = (record, &path) {
        let encoded = match &verdict {
            Ok(reference) => reference.encode(),
            Err(e) => format!("{REFUSED_RECORD}{e}"),
        };
        // Write beside the target and rename, so a concurrent reader sees the
        // whole record or none of it.
        let n = MEMO_WRITES.fetch_add(1, Ordering::Relaxed);
        let staging = path.with_extension(format!("{}-{n}", std::process::id()));
        if fs::write(&staging, encoded).is_ok() {
            let _ = fs::rename(&staging, path);
        }
    }
    verdict.map(|reference| (reference, Served::Interpreted))
}

pub fn memo_reference(full: &str, record: bool) -> Result<Reference, String> {
    let dir = reference_memo_dir();
    let identity = dir.as_ref().map_or_else(
        || GateCacheIdentity::new(String::new()),
        |_| compiler_fingerprint().clone(),
    );
    reference_in(dir.as_deref(), &identity, full, record).map(|(r, _)| r)
}

/// Which part of a native oracle's work a duration belongs to, for the
/// `PRISM_ORACLE_TIMING` split.
#[derive(Clone, Copy, Debug)]
pub enum OracleStep {
    /// The off-platform filter of corpus membership.
    Platform,
    /// One interpreter run, for membership or for the parity reference.
    Interpret,
    /// The natural effect plan.
    PlanAuto,
    /// The effect plan under the forced configuration.
    PlanForced,
    /// A native build.
    Build,
    /// Running the native binary.
    Run,
}

const ORACLE_STEPS: [OracleStep; 6] = [
    OracleStep::Platform,
    OracleStep::Interpret,
    OracleStep::PlanAuto,
    OracleStep::PlanForced,
    OracleStep::Build,
    OracleStep::Run,
];

impl OracleStep {
    const fn label(self) -> &'static str {
        match self {
            Self::Platform => "platform",
            Self::Interpret => "interpret",
            Self::PlanAuto => "plan-auto",
            Self::PlanForced => "plan-forced",
            Self::Build => "build",
            Self::Run => "run",
        }
    }
}

/// Worker time spent per [`OracleStep`], summed across the pool, in microseconds.
static STEP_MICROS: [AtomicU64; ORACLE_STEPS.len()] =
    [const { AtomicU64::new(0) }; ORACLE_STEPS.len()];

/// Run `f`, charging its duration to `step`.
pub fn timed<T>(step: OracleStep, f: impl FnOnce() -> T) -> T {
    let started = Instant::now();
    let out = f();
    let micros = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
    STEP_MICROS[step as usize].fetch_add(micros, Ordering::Relaxed);
    out
}

/// Env var naming a file that a native oracle appends its time split to, one
/// `<tag>\t<row>\t<value>` line per row: worker microseconds per step (summed
/// across the pool, so they can exceed wall time), wall microseconds per phase,
/// and the number of interpretations actually performed.
const ORACLE_TIMING_ENV: &str = "PRISM_ORACLE_TIMING";

/// Append this process's step totals and the caller's phase walls under `tag`.
pub fn report_oracle_timing(tag: &str, phases: &[(&str, Duration)]) {
    let Some(path) = env::var_os(ORACLE_TIMING_ENV) else {
        return;
    };
    let mut out = String::new();
    for step in ORACLE_STEPS {
        let micros = STEP_MICROS[step as usize].load(Ordering::Relaxed);
        let _ = writeln!(out, "{tag}\tstep:{}\t{micros}", step.label());
    }
    for (phase, wall) in phases {
        let _ = writeln!(out, "{tag}\twall:{phase}\t{}", wall.as_micros());
    }
    let interpretations = INTERPRETATIONS.load(Ordering::Relaxed);
    let _ = writeln!(out, "{tag}\tinterpretations\t{interpretations}");
    if let Ok(mut file) = fs::OpenOptions::new().create(true).append(true).open(path) {
        let _ = file.write_all(out.as_bytes());
    }
}

/// The process exit code the interpreter's result implies, matching native's
/// `main` shim: only an explicit `exit(n)` sets a nonzero code, and a
/// value-returning `main` exits 0 regardless of the value. The OS reports only
/// the low 8 bits, so the result is masked to a `u8`, matching what a native
/// process reports back.
#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
pub fn canonical_exit(run: &Run) -> u8 {
    run.exit.unwrap_or(0) as u8
}

const PROCESS_EXIT_MASK: i32 = 0xFF;

/// Normalize an OS process exit to the one-byte status the native ABI exposes.
pub const fn canonical_process_exit(exit: i32) -> i32 {
    exit & PROCESS_EXIT_MASK
}

/// The corpus directories, relative to the crate root.
const CORPUS_DIRS: [&str; 2] = ["examples", "tests/cases/run"];

/// Committed `.pr` programs intentionally outside the runnable corpus, each with
/// why. `corpus_skip_list_is_exact` (tests/parity.rs) asserts the set of programs
/// that actually drop out of `corpus()` equals these keys, so a regression that
/// stops a program interpreting fails CI by name instead of shrinking every
/// corpus-based oracle. A program that becomes runnable
/// again is flagged here as a stale entry. Labels are `dir/name.pr`.
pub const CORPUS_SKIPS: &[(&str, &str)] = &[
    ("examples/capabilities.pr", "off-platform: getenv"),
    (
        "tests/cases/run/read_bad_utf8.pr",
        "off-platform: read_file on a non-UTF-8 file",
    ),
    ("examples/durable.pr", "off-platform: file IO + eprint"),
    (
        "examples/incr_trace.pr",
        "off-platform: file IO (durable trace-replay Incr snapshot)",
    ),
    (
        "examples/incr_warm.pr",
        "off-platform: file IO (durable Incr snapshot)",
    ),
    (
        "examples/game.pr",
        "interactive: blocks on read_int over empty stdin",
    ),
    (
        "examples/greet.pr",
        "off-platform: file_exists/read_file (the lineage chapter's input-file demo)",
    ),
    ("examples/os.pr", "off-platform: file IO + getenv"),
    (
        "examples/sandbox.pr",
        "off-platform: read_file/file_exists (a handler stubs them, but detection is syntactic)",
    ),
    ("tests/cases/run/fs.pr", "off-platform: file IO"),
    (
        "tests/cases/run/fs_bytes.pr",
        "off-platform: byte-level file IO",
    ),
    (
        "tests/cases/run/teleport.pr",
        "off-platform: prim_kont_encode/prim_kont_resume (continuation mobility; \
         the dedicated teleport tests cover interpreter and native behavior)",
    ),
];

/// Every committed `.pr` under the corpus directories, as `(dir/name.pr, path)`,
/// sorted. The single discovery pass behind the public corpus helpers.
fn candidates() -> Vec<(String, PathBuf)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut out = Vec::new();
    for dir in CORPUS_DIRS {
        for entry in fs::read_dir(root.join(dir)).unwrap().flatten() {
            let path = entry.path();
            if path.extension().and_then(|e| e.to_str()) != Some("pr") {
                continue;
            }
            let label = format!("{dir}/{}", path.file_name().unwrap().to_string_lossy());
            out.push((label, path));
        }
    }
    out.sort();
    out
}

/// Every committed candidate path in stable corpus order, before runnable
/// filtering. Useful for early-exit structural discovery that should not eagerly
/// interpret the whole corpus just to find its first few witnesses.
pub fn corpus_candidates() -> Vec<PathBuf> {
    candidates().into_iter().map(|(_, path)| path).collect()
}

/// The corpus membership predicate: the interpreter runs `full` cleanly on empty
/// stdin and it stays on this platform (no file/env IO). The interpret-Ok arm
/// excludes error cases, no-`main` library files, and the interactive examples
/// that block on input; the off-platform arm excludes IO whose native and
/// interpreted runs are not a pure function of the source.
fn runnable(full: &str, root: &Path) -> bool {
    let on_platform = timed(OracleStep::Platform, || {
        prism::off_platform_builtins(full, &prism::resolve::default_roots(root))
            .is_ok_and(|ops| ops.is_empty())
    });
    on_platform && memo_reference(full, true).is_ok()
}

/// Keep the `paths` that are runnable, across the worker pool, in their given
/// order. Membership interprets every candidate, so filling a cold memo one
/// program at a time would leave the pool idle behind the slowest async case.
fn runnable_filter(paths: Vec<PathBuf>) -> Vec<PathBuf> {
    let indexed: Vec<(usize, PathBuf)> = paths.into_iter().enumerate().collect();
    let (_, mut kept) = parallel_each(&indexed, |(i, path)| {
        Ok(runnable_corpus_source(&source(path)).then(|| (*i, path.clone())))
    });
    kept.sort_unstable_by_key(|entry| entry.as_ref().map(|(i, _)| *i));
    kept.into_iter().flatten().map(|(_, path)| path).collect()
}

/// Whether a prelude-complete source belongs to the runnable corpus. Exposed for
/// early-exit witness scans that must use the identical membership contract
/// without first materializing the entire filtered corpus.
pub fn runnable_corpus_source(full: &str) -> bool {
    runnable(full, Path::new(env!("CARGO_MANIFEST_DIR")))
}

/// The runnable corpus: every candidate satisfying `runnable`.
pub fn corpus() -> Vec<PathBuf> {
    runnable_filter(corpus_candidates())
}

/// The runnable corpus assigned to this CI shard.
///
/// Partition candidates before the expensive interpreter-based membership
/// check. Filtering a disjoint exact-cover partition preserves both disjointness
/// and coverage, while each shard now discovers only its own quarter instead of
/// discovering the full corpus and throwing three quarters away afterward.
pub fn sharded_corpus() -> Vec<PathBuf> {
    runnable_filter(sentinel_filter(shard(corpus_candidates())))
}

/// Env var selecting the committed sentinel subset for fast local gates. The
/// subset flows through [`sharded_corpus`] exactly like a CI shard, so every
/// gate that tolerates a shard tolerates it unchanged; whole-corpus goldens
/// enumerate through [`corpus`] and stay full either way.
const SENTINEL_ENV: &str = "PRISM_SENTINEL_CORPUS";
/// The committed coverage-selected subset, one corpus label per line.
const SENTINEL_LIST: &str = "tests/sentinel_corpus.txt";

fn sentinel_active() -> bool {
    env::var_os(SENTINEL_ENV).is_some()
}

/// Restrict `cases` to the committed sentinel subset when it is requested.
///
/// A golden regenerated from a subset run would be silently truncated to the
/// subset, so combining the sentinel with any accept knob is refused outright.
/// An unreadable or empty list also fails closed rather than passing a
/// zero-case gate.
fn sentinel_filter(cases: Vec<PathBuf>) -> Vec<PathBuf> {
    if !sentinel_active() {
        return cases;
    }
    if let Some((name, _)) = env::vars().find(|(name, _)| name.starts_with("PRISM_ACCEPT_")) {
        panic!(
            "refusing {name} under {SENTINEL_ENV}: a golden regenerated from the sentinel \
             subset would be truncated to it; rerun the accept without {SENTINEL_ENV}"
        );
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let text = fs::read_to_string(root.join(SENTINEL_LIST)).unwrap_or_else(|e| {
        panic!(
            "{SENTINEL_ENV} is set but {SENTINEL_LIST} is unreadable ({e}); regenerate it \
             with `just sentinel`"
        )
    });
    let labels: BTreeSet<&str> = text
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .collect();
    let kept: Vec<PathBuf> = cases
        .into_iter()
        .filter(|path| labels.contains(label_of(path).as_str()))
        .collect();
    assert!(
        !kept.is_empty(),
        "{SENTINEL_LIST} selected nothing from the corpus; regenerate it with `just sentinel`"
    );
    kept
}

/// Env var naming how many CI shards the corpus is split across; unset or `<= 1`
/// runs the whole corpus. Paired with [`SHARD_INDEX_ENV`].
const SHARD_TOTAL_ENV: &str = "PRISM_SHARD_TOTAL";
/// Env var naming this shard's 0-based index (`0 <= index < total`).
const SHARD_INDEX_ENV: &str = "PRISM_SHARD_INDEX";
/// Set by the umbrella CI test shards when the heavyweight whole-corpus
/// relations are delegated to their own exact-cover matrix.
const HEAVY_CORPUS_SHARDED_ENV: &str = "PRISM_HEAVY_CORPUS_SHARDED";
const UNSHARDED_TOTAL: usize = 1;
const DEFAULT_SHARD_INDEX: usize = 0;

fn shard_total() -> usize {
    env::var(SHARD_TOTAL_ENV)
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(UNSHARDED_TOTAL)
}

/// Whether this process is running a proper subset of the corpus, either one
/// CI shard partition or the local sentinel subset. Floor counts and other
/// full-corpus-only assertions key off this.
pub fn corpus_is_sharded() -> bool {
    shard_total() > UNSHARDED_TOTAL || sentinel_active()
}

/// Whether the umbrella runner delegated heavyweight whole-corpus tests to the
/// dedicated corpus-oracle matrix. Local runs leave this unset and remain full.
pub fn heavy_corpus_delegated() -> bool {
    env::var_os(HEAVY_CORPUS_SHARDED_ENV).is_some()
}

/// Partition a sorted corpus for CI sharding: with `PRISM_SHARD_TOTAL=n` (n > 1)
/// set, keep only the cases [`shard_by`] assigns to `PRISM_SHARD_INDEX`, so n
/// parallel CI jobs cover the corpus between them. Unset or `n <= 1` returns the
/// list unchanged, so local runs are unaffected. Inputs are already sorted, so
/// the partition is identical on every machine.
pub fn shard(cases: Vec<PathBuf>) -> Vec<PathBuf> {
    let total = shard_total();
    if total <= UNSHARDED_TOTAL {
        return cases;
    }
    shard_by(cases, total, shard_index())
}

fn shard_index() -> usize {
    env::var(SHARD_INDEX_ENV)
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(DEFAULT_SHARD_INDEX)
}

/// Whether the item at `position` of a deterministic sequence belongs to this
/// CI shard, by position mod total. For sweeps over generated items of uniform
/// cost rather than corpus paths.
pub fn in_shard(position: usize) -> bool {
    let total = shard_total();
    total <= UNSHARDED_TOTAL || position % total == shard_index() % total
}

/// Measured per-program cost, `<label>\t<weight>` per line, written by
/// `scripts/shard_weights.py` from [`CASE_TIMINGS_ENV`] logs.
const SHARD_WEIGHTS: &str = "tests/shard_weights.txt";

fn shard_weights() -> &'static BTreeMap<String, u64> {
    static WEIGHTS: OnceLock<BTreeMap<String, u64>> = OnceLock::new();
    WEIGHTS.get_or_init(|| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(SHARD_WEIGHTS);
        fs::read_to_string(path)
            .unwrap_or_default()
            .lines()
            .filter(|line| !line.starts_with('#'))
            .filter_map(|line| {
                let (label, weight) = line.split_once('\t')?;
                Some((label.to_string(), weight.trim().parse().ok()?))
            })
            .collect()
    })
}

/// The split behind [`shard`]: longest-processing-time-first over the measured
/// weights, each case going to the least-loaded shard (lowest index on a tie),
/// then this shard's cases in input order. The assignment is a function of the
/// case list and the weight file alone, so every shard computes the same one
/// and over `index in 0..total` the results are disjoint and cover every case
/// exactly once whatever the weights say. A case the file does not name costs
/// the median weight; with no file every case weighs the same and the split is
/// round-robin by position.
pub fn shard_by(cases: Vec<PathBuf>, total: usize, index: usize) -> Vec<PathBuf> {
    let weights = shard_weights();
    let mut known: Vec<u64> = weights.values().copied().collect();
    known.sort_unstable();
    let fallback = known.get(known.len() / 2).copied().unwrap_or(1);
    let cost: Vec<u64> = cases
        .iter()
        .map(|case| weights.get(&label_of(case)).copied().unwrap_or(fallback))
        .collect();
    let mut order: Vec<usize> = (0..cases.len()).collect();
    order.sort_by_key(|&i| (Reverse(cost[i]), i));
    let mut load = vec![0u64; total];
    let mut owner = vec![0usize; cases.len()];
    for i in order {
        let least = (0..total).min_by_key(|&k| (load[k], k)).unwrap_or(0);
        load[least] += cost[i];
        owner[i] = least;
    }
    let index = index % total;
    cases
        .into_iter()
        .zip(owner)
        .filter(|(_, k)| *k == index)
        .map(|(case, _)| case)
        .collect()
}

/// Env var naming a file that [`parallel_collect`] appends `<label>\t<micros>`
/// to for every case it checks; `scripts/shard_weights.py` folds such logs into
/// [`SHARD_WEIGHTS`].
const CASE_TIMINGS_ENV: &str = "PRISM_CASE_TIMINGS";

fn record_case_time(case: &Path, started: Instant) {
    let Some(path) = env::var_os(CASE_TIMINGS_ENV) else {
        return;
    };
    let line = format!("{}\t{}\n", label_of(case), started.elapsed().as_micros());
    // One short append per line, so concurrent workers and test processes
    // never interleave within a record.
    if let Ok(mut file) = fs::OpenOptions::new().create(true).append(true).open(path) {
        let _ = file.write_all(line.as_bytes());
    }
}

/// The committed programs that drop out of `corpus()`, as their `dir/name.pr`
/// labels. Compared against `CORPUS_SKIPS` to catch silent corpus shrinkage.
pub fn corpus_drops() -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    candidates()
        .into_iter()
        .filter(|(_, p)| !runnable(&source(p), root))
        .map(|(label, _)| label)
        .collect()
}

/// Remove a case's native binary and its intermediate `.bc`/`.ll` artifacts.
pub fn cleanup_bin(bin: &Path) {
    for ext in ["bc", "ll"] {
        let _ = fs::remove_file(bin.with_extension(ext));
    }
    let _ = fs::remove_file(bin);
}

/// Fixtures in different directories can share both a stem and a tag.
/// Put the unique prefix before any dots so changing the extension
/// preserves isolation for the bitcode and object directories too.
static NEXT_BINARY: AtomicUsize = AtomicUsize::new(0);

pub fn temp_bin(tag: &str, stem: &str) -> PathBuf {
    let sequence = NEXT_BINARY.fetch_add(1, Ordering::Relaxed);
    env::temp_dir().join(format!(
        "prism_parity_{}_{sequence}_{tag}_{stem}",
        std::process::id()
    ))
}

/// Bytes of context printed either side of a first difference.
const DIFFERENCE_WINDOW: usize = 12;
/// Digest characters that name a binary; enough to tell two builds apart.
const DIGEST_PREFIX: usize = 16;

/// Byte offsets into the ELF64 header and its section headers, named so the
/// reader below walks a documented layout instead of a pile of literals.
const ELF_MAGIC: &[u8] = b"\x7fELF";
const ELF_CLASS_OFFSET: usize = 4;
const ELF_CLASS_64: u8 = 2;
const ELF_DATA_OFFSET: usize = 5;
const ELF_DATA_LITTLE_ENDIAN: u8 = 1;
const ELF_SECTION_TABLE_OFFSET: usize = 0x28;
const ELF_SECTION_ENTRY_SIZE_OFFSET: usize = 0x3a;
const ELF_SECTION_COUNT_OFFSET: usize = 0x3c;
const ELF_SECTION_NAME_TABLE_OFFSET: usize = 0x3e;
const SECTION_NAME_OFFSET: usize = 0x00;
const SECTION_TYPE_OFFSET: usize = 0x04;
const SECTION_FILE_OFFSET: usize = 0x18;
const SECTION_SIZE_OFFSET: usize = 0x20;
/// A section that occupies no file bytes, so no file offset falls inside it.
const SECTION_TYPE_NOBITS: u64 = 8;

/// A little-endian integer field of `width` bytes.
fn le_number(bytes: &[u8], at: usize, width: usize) -> Option<u64> {
    let field = bytes.get(at..at.checked_add(width)?)?;
    Some(field.iter().enumerate().fold(0, |value, (index, byte)| {
        value | u64::from(*byte) << (index * 8)
    }))
}

/// The name of the ELF section holding a file offset.
///
/// `None` for any other container (a Mach-O image, a truncated file), where the
/// offset and the bytes around it have to speak for themselves.
fn elf_section_at(bytes: &[u8], offset: u64) -> Option<String> {
    if !bytes.starts_with(ELF_MAGIC)
        || bytes.get(ELF_CLASS_OFFSET) != Some(&ELF_CLASS_64)
        || bytes.get(ELF_DATA_OFFSET) != Some(&ELF_DATA_LITTLE_ENDIAN)
    {
        return None;
    }
    let table = le_number(bytes, ELF_SECTION_TABLE_OFFSET, size_of::<u64>())?;
    let entry = le_number(bytes, ELF_SECTION_ENTRY_SIZE_OFFSET, size_of::<u16>())?;
    let count = le_number(bytes, ELF_SECTION_COUNT_OFFSET, size_of::<u16>())?;
    let name_section = le_number(bytes, ELF_SECTION_NAME_TABLE_OFFSET, size_of::<u16>())?;
    let section_header =
        |index: u64| usize::try_from(table.checked_add(index.checked_mul(entry)?)?).ok();
    let names = le_number(
        bytes,
        section_header(name_section)? + SECTION_FILE_OFFSET,
        size_of::<u64>(),
    )?;
    for index in 0..count {
        let header = section_header(index)?;
        if le_number(bytes, header + SECTION_TYPE_OFFSET, size_of::<u32>())? == SECTION_TYPE_NOBITS
        {
            continue;
        }
        let start = le_number(bytes, header + SECTION_FILE_OFFSET, size_of::<u64>())?;
        let size = le_number(bytes, header + SECTION_SIZE_OFFSET, size_of::<u64>())?;
        if offset < start || offset >= start.checked_add(size)? {
            continue;
        }
        let name = le_number(bytes, header + SECTION_NAME_OFFSET, size_of::<u32>())?;
        let at = usize::try_from(names.checked_add(name)?).ok()?;
        let text = bytes.get(at..)?;
        let end = text.iter().position(|byte| *byte == 0)?;
        return String::from_utf8(text[..end].to_vec()).ok();
    }
    None
}

fn short_digest(bytes: &[u8]) -> String {
    blake3::hash(bytes).to_hex()[..DIGEST_PREFIX].to_string()
}

fn hex_window(bytes: &[u8], at: usize) -> String {
    let at = at.min(bytes.len());
    let start = at.saturating_sub(DIFFERENCE_WINDOW);
    let end = (at + DIFFERENCE_WINDOW).min(bytes.len());
    bytes[start..end]
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect::<Vec<_>>()
        .join(" ")
}

/// Asserts two linked artifacts are byte-identical, and explains any difference.
///
/// Byte identity is the assertion; legibility is why this exists. Comparing the
/// two byte vectors directly prints both binaries as decimal arrays, tens of
/// thousands of lines that truncate a CI log and still never say what moved. A
/// linked binary differs structurally, so report structure: a digest naming each
/// side, the two lengths, where they first diverge and in which section, how
/// many bytes differ in all, and the bytes around the divergence. That is the
/// difference between "the link is not reproducible" and knowing whether code
/// or only its placement changed.
pub fn assert_same_binary(what: &str, expected: &[u8], actual: &[u8]) {
    if expected == actual {
        return;
    }
    let shared = expected.len().min(actual.len());
    let first = expected
        .iter()
        .zip(actual)
        .position(|(left, right)| left != right)
        .unwrap_or(shared);
    let differing = expected
        .iter()
        .zip(actual)
        .filter(|(left, right)| left != right)
        .count();
    let section = u64::try_from(first)
        .ok()
        .and_then(|offset| elf_section_at(expected, offset))
        .map_or_else(String::new, |name| format!(" in {name}"));
    panic!(
        "{what}: linked bytes differ\n  \
         expected  {} bytes  blake3 {}\n  \
         actual    {} bytes  blake3 {}\n  \
         first difference at byte {first} ({first:#x}){section}, \
         {differing} of {shared} shared bytes differ\n  \
         expected  {}\n  \
         actual    {}",
        expected.len(),
        short_digest(expected),
        actual.len(),
        short_digest(actual),
        hex_window(expected, first),
        hex_window(actual, first),
    );
}

/// The single leak predicate for every native oracle: the balance report must be
/// present and zero, and the program itself must have written nothing to stderr.
/// The second half is what makes this stricter than a search for the leak line:
/// a stray `fatal:`/`prism_rt:` abort line fails here too. Counter reports the
/// harness armed are the runtime talking to the harness, not program output, so
/// they are excluded rather than treated as noise on the channel.
pub fn leak_free(stderr: &str) -> bool {
    counter_report(stderr, LEAKED_SUFFIX) == Some(NO_LEAKED_CELLS)
        && program_stderr(stderr).trim().is_empty()
}

/// The program's own stderr: everything except the runtime's counter reports,
/// which belong to the harness and not to the observation trace the tiers must
/// agree on.
pub fn program_stderr(stderr: &str) -> String {
    stderr
        .lines()
        .filter(|line| !is_counter_report(line))
        .collect::<Vec<_>>()
        .join("\n")
}

/// A content fingerprint of everything outside the program source that can move
/// its native output or leak result: the test executable itself (any change to
/// the frontend, codegen, or the `runtime.c` embedded via `include_str!` rebuilds
/// it, so its hash stands in for the whole compiler), the C compiler in use and
/// its version string, the backend-opt level, and the extra `PRISM_CC_FLAGS`
/// handed to the linker. The last matters for CI: the ASan/UBSan and
/// `-DPRISM_RT_DEBUG` re-runs of the parity corpus differ from the plain run only
/// in those flags, so without them in the key those hardening passes would share
/// a key with the plain build and be wrongly skipped. Computed once. Because any
/// of these moving changes the key, a stale pass can never be served after a
/// toolchain or flag change; the cache only skips work when the exact same
/// toolchain last passed.
///
/// Every input here is read fail-closed ([`KEY_INPUT_PANIC`]): a gate that
/// cannot read one of its own key inputs has no business serving a cached pass.
fn compiler_fingerprint() -> &'static GateCacheIdentity {
    static FP: OnceLock<GateCacheIdentity> = OnceLock::new();
    FP.get_or_init(|| {
        let compiler = if env::var(GATE_FINGERPRINT).as_deref() == Ok(FINGERPRINT_SOURCE) {
            source_tree_hash()
        } else {
            let exe = env::current_exe()
                .unwrap_or_else(|e| panic!("{KEY_INPUT_PANIC} the test executable's path: {e}"));
            let bytes = fs::read(&exe).unwrap_or_else(|e| {
                panic!("{KEY_INPUT_PANIC} the test executable {}: {e}", exe.display())
            });
            blake3::hash(&bytes).to_hex().to_string()
        };
        let version = Command::new(cc()).arg("--version").output().unwrap_or_else(|e| {
            panic!("{KEY_INPUT_PANIC} the C compiler `{}` (set PRISM_CC): {e}", cc())
        });
        assert!(
            version.status.success() && !version.stdout.is_empty(),
            "{KEY_INPUT_PANIC} the C compiler `{}`: `--version` reported {} with {} bytes of output",
            cc(),
            version.status,
            version.stdout.len()
        );
        let clang = String::from_utf8_lossy(&version.stdout).into_owned();
        GateCacheIdentity::new(format!(
            "{}\0{compiler}\0{clang}\0{}",
            cc(),
            artifact_identity_context()
        ))
    })
}

/// Prefix of every fail-closed panic raised while computing the cache key. A
/// failed read must never fall back to a shared stand-in: an empty string is a
/// *stable* key, so an unreadable input would silently match a marker written
/// when the input was readable and serve a verdict for a toolchain nobody
/// fingerprinted. The gate fails instead, loudly and by name.
const KEY_INPUT_PANIC: &str = "gate cache: cannot fingerprint";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GateCacheIdentity {
    fingerprint: String,
}

impl GateCacheIdentity {
    const fn new(fingerprint: String) -> Self {
        Self { fingerprint }
    }

    #[cfg(test)]
    pub fn for_test(fingerprint: &str) -> Self {
        Self::new(fingerprint.to_string())
    }

    fn as_str(&self) -> &str {
        &self.fingerprint
    }
}

pub fn artifact_identity_context() -> String {
    let mut out = String::new();
    out.push_str("compiler-version=");
    out.push_str(env!("CARGO_PKG_VERSION"));
    out.push('\0');
    out.push_str("hash-scheme=");
    out.push_str(prism::core::HASH_SCHEME);
    out.push('\0');
    out.push_str("target=");
    out.push_str(prism::TARGET);
    out.push('\0');
    out.push_str("features=");
    out.push_str(&compiled_features());
    out.push('\0');
    for name in BEHAVIOR_ENV {
        out.push_str(name);
        out.push('=');
        let value = match *name {
            "PRISM_BACKEND_OPT" => {
                env::var(name).unwrap_or_else(|_| DEFAULT_BACKEND_OPT.to_string())
            }
            _ => env::var(name).unwrap_or_default(),
        };
        out.push_str(&value);
        out.push('\0');
    }
    out
}

/// Every cargo feature of the `prism` crate that selects what compiles into this
/// test binary, paired with whether this build has it on. The one place a
/// feature's contribution to the cache identity is written down;
/// `feature_identity_covers_every_cargo_feature` (tests/native) reads the
/// manifest and fails if a feature is added without a row here.
///
/// A row per feature, rather than a match over the tuple of them, is what makes
/// the identity total: no combination can be written that drops a bit, which is
/// how two configurations differing only in `mlir` or `wasm` came to share an
/// identity.
pub const COMPILED_FEATURES: [(&str, bool); 5] = [
    ("native", cfg!(feature = "native")),
    ("project", cfg!(feature = "project")),
    ("mlir", cfg!(feature = "mlir")),
    ("wasm", cfg!(feature = "wasm")),
    ("mimalloc", cfg!(feature = "mimalloc")),
];

/// The `default` feature of the manifest, which names no code of its own: it
/// expands to the features it turns on, each of which carries its own row in
/// [`COMPILED_FEATURES`], so it contributes nothing to the identity.
pub const DEFAULT_FEATURE: &str = "default";

/// The feature half of the cache identity: every feature, on or off, in a fixed
/// order.
fn compiled_features() -> String {
    COMPILED_FEATURES
        .iter()
        .map(|(name, enabled)| format!("{name}={enabled}"))
        .collect::<Vec<_>>()
        .join(",")
}

/// Which files of a hashed root are inputs to a native verdict.
#[derive(Clone, Copy)]
enum RootFilter {
    /// Every regular file: a compiler root is an input whatever its extension.
    Everything,
    /// Only files with this extension: an oracle root holds harness code beside
    /// corpus and fixture data that is not an input to this fingerprint.
    Extension(&'static str),
}

impl RootFilter {
    fn admits(self, path: &Path) -> bool {
        match self {
            Self::Everything => true,
            Self::Extension(ext) => path.extension().and_then(|e| e.to_str()) == Some(ext),
        }
    }
}

/// The hashed roots and how each is filtered: the compiler's inputs whole, the
/// oracle's code only.
const HASHED_ROOTS: [(&[&str], RootFilter); 2] = [
    (COMPILER_SOURCE_ROOTS, RootFilter::Everything),
    (
        ORACLE_SOURCE_ROOTS,
        RootFilter::Extension(ORACLE_SOURCE_EXT),
    ),
];

/// A reproducible hash of the compiler's source inputs and the oracle's own
/// (`HASHED_ROOTS`): every admitted file under those roots, path and contents, in
/// sorted order. Content-only and order-stable, so two checkouts of the same
/// commit on different machines hash identically, which is what lets a persisted
/// cache hit across CI runners. The `source` fingerprint mode uses this in place
/// of the executable's bytes.
///
/// Fail-closed throughout: a missing root or an unreadable file panics rather
/// than hashing as nothing, because hashing nothing is what makes an unreadable
/// input look identical to a prior readable one.
fn source_tree_hash() -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    for (roots, filter) in HASHED_ROOTS {
        for rel in roots {
            let p = root.join(rel);
            assert!(
                p.exists(),
                "{KEY_INPUT_PANIC} the source tree: root `{rel}` does not exist (a renamed or moved root must be updated in COMPILER_SOURCE_ROOTS / ORACLE_SOURCE_ROOTS)"
            );
            if p.is_dir() {
                collect_files(&p, filter, &mut files);
            } else if filter.admits(&p) {
                files.push(p);
            }
        }
    }
    files.sort();
    let mut h = blake3::Hasher::new();
    for f in &files {
        let rel = f
            .strip_prefix(root)
            .unwrap_or_else(|e| panic!("{KEY_INPUT_PANIC} {}: {e}", f.display()));
        h.update(rel.to_string_lossy().as_bytes());
        h.update(b"\0");
        let bytes = fs::read(f)
            .unwrap_or_else(|e| panic!("{KEY_INPUT_PANIC} source input {}: {e}", f.display()));
        h.update(&(bytes.len() as u64).to_le_bytes());
        h.update(&bytes);
    }
    h.finalize().to_hex().to_string()
}

/// Collect every regular file under `dir` that `filter` admits, recursively,
/// into `out`. An unreadable directory panics: silently contributing no files
/// would fingerprint a subtree as absent.
fn collect_files(dir: &Path, filter: RootFilter, out: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{KEY_INPUT_PANIC} source directory {}: {e}", dir.display()));
    for e in entries {
        let p = e
            .unwrap_or_else(|e| panic!("{KEY_INPUT_PANIC} an entry of {}: {e}", dir.display()))
            .path();
        if p.is_dir() {
            collect_files(&p, filter, out);
        } else if p.is_file() && filter.admits(&p) {
            out.push(p);
        }
    }
}

/// The cache directory when memoization is enabled, else `None`. Lives under
/// `target/` so `cargo clean` clears it and it never enters version control.
fn gate_cache_dir() -> Option<PathBuf> {
    if env::var_os(TOOL_PACKAGES_ROOT).is_some() {
        if env::var_os(GATE_CACHE).is_some() {
            eprintln!(
                "gate-cache: disabled because {TOOL_PACKAGES_ROOT} selects runtime tool sources"
            );
        }
        return None;
    }
    env::var_os(GATE_CACHE)?;
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join("gate-cache");
    fs::create_dir_all(&dir).ok()?;
    Some(dir)
}

/// The cache key for a verified case: a hash over the compiler fingerprint, the
/// oracle tag (a program passes `llvm` and `mlir` independently), and the full
/// prelude-prepended source. Any input change moves the key.
fn cache_key(full: &str, tag: &str) -> String {
    cache_key_with_identity(full, tag, compiler_fingerprint())
}

pub fn cache_key_with_identity(full: &str, tag: &str, identity: &GateCacheIdentity) -> String {
    let mut h = blake3::Hasher::new();
    h.update(identity.as_str().as_bytes());
    h.update(b"\0");
    h.update(tag.as_bytes());
    h.update(b"\0");
    h.update(full.as_bytes());
    h.finalize().to_hex().to_string()
}

/// Memoize a corpus verdict the way the parity oracles do. When
/// `PRISM_GATE_CACHE` is set and a prior green run recorded this (fingerprint,
/// tag, source) key, skip `check`: the verdict is a pure function of the key,
/// so a recorded pass is as good as a fresh one. Only passes are recorded, so
/// a failing case is always re-run, and the full cold gate is one
/// `cargo clean` (or an unset env) away.
pub fn with_gate_cache(
    full: &str,
    tag: &str,
    check: impl FnOnce() -> Result<(), String>,
) -> Result<(), String> {
    with_gate_cache_value(full, tag, check).map(|_| ())
}

/// [`with_gate_cache`] for a check that also measures something. `Ok(None)` means
/// the verdict was served from the cache, so nothing was measured this run: the
/// marker records only that the case passed, never what it cost. A caller that
/// needs measurements from the whole corpus therefore has to run with the cache
/// off (which the cold gate does) rather than infer a missing value.
pub fn with_gate_cache_value<T>(
    full: &str,
    tag: &str,
    check: impl FnOnce() -> Result<T, String>,
) -> Result<Option<T>, String> {
    let cache = gate_cache_dir();
    let key = cache.as_ref().map(|_| cache_key(full, tag));
    if let (Some(dir), Some(k)) = (&cache, &key) {
        if dir.join(k).exists() {
            return Ok(None);
        }
    }
    let measured = check()?;
    // Record the pass: an empty marker named by the key. Only reached on a full
    // verification, so a failing case never leaves a marker to skip it later.
    if let (Some(dir), Some(k)) = (&cache, &key) {
        let _ = fs::write(dir.join(k), b"");
    }
    Ok(Some(measured))
}

/// Build `case` with `build`, run it under leak checking on empty stdin, and
/// diff stdout (byte-for-byte) and the leak report against the interpreter. The
/// one native build/run/diff/leak path behind both parity oracles; `tag` names
/// the backend (`llvm`/`mlir`) or the configuration for messages and temp paths.
pub fn check_native_parity(
    case: &Path,
    tag: &str,
    build: impl Fn(&str, &Path) -> Result<(), Error>,
) -> Result<(), String> {
    check_native_parity_costed(case, tag, build).map(|_| ())
}

/// What one program cost on each side of the differential run, in each side's own
/// unit of work: machine transitions for the interpreter, heap cells materialized
/// for the native binary. Both are pure functions of the program and the
/// compiler, so they are comparable against a recorded baseline; they are not
/// comparable to each other, and nothing here tries to.
#[derive(Clone, Debug)]
pub struct CaseCost {
    /// The program's path relative to the crate root.
    pub label: String,
    pub interp_steps: i64,
    pub native_cells: i64,
}

/// [`check_native_parity`], additionally reporting what the run cost on both
/// sides. The counters ride the build and run the parity check already performs,
/// so measuring is free; `Ok(None)` means the gate cache served this case's
/// verdict and nothing ran to be measured.
pub fn check_native_parity_costed(
    case: &Path,
    tag: &str,
    build: impl Fn(&str, &Path) -> Result<(), Error>,
) -> Result<Option<CaseCost>, String> {
    let full = source(case);
    with_gate_cache_value(&full, tag, || {
        check_native_parity_uncached(case, &full, tag, build)
    })
}

fn check_native_parity_uncached(
    case: &Path,
    full: &str,
    tag: &str,
    build: impl Fn(&str, &Path) -> Result<(), Error>,
) -> Result<CaseCost, String> {
    let stem = case.file_stem().unwrap().to_string_lossy();
    let bin = temp_bin(tag, &stem);
    if let Err(e) = timed(OracleStep::Build, || build(full, &bin)) {
        cleanup_bin(&bin);
        return Err(format!("{}: {tag} build failed: {e}", case.display()));
    }
    let run = timed(OracleStep::Run, || {
        Command::new(&bin)
            .env(CHECK_LEAKS, "1")
            .env(ALLOC_STATS, "1")
            .output()
    });
    cleanup_bin(&bin);
    let out = match run {
        Ok(o) => o,
        Err(e) => return Err(format!("{}: spawn failed: {e}", case.display())),
    };
    // The interpreter reference: its streamed stdout and the exit code its result
    // implies (`canonical_exit`), both compared against the native process.
    let reference = memo_reference(full, false)
        .unwrap_or_else(|e| panic!("{}: interpreter reference failed: {e}", case.display()));
    let want = &reference.term;
    // A program whose `main` returns a tagged-immediate value exits with that
    // value as its code; `canonical_exit` reconstructs it the way the native
    // `main` shim does, so exit-code divergence (the class the `error`/`exit`
    // seam exposed) is now inside the oracle for every instance.
    // A crash by signal reports no code and diverges here as well as truncating
    // stdout above.
    let want_exit = reference.exit;
    let Some(got_exit) = out.status.code() else {
        return Err(format!(
            "{tag} process faulted for {} without an exit code",
            case.display()
        ));
    };
    let leak = String::from_utf8_lossy(&out.stderr);
    let native_stderr = program_stderr(&leak);
    let native_trace = prism::ObservationTrace::from_process(
        &out.stdout,
        native_stderr.as_bytes(),
        canonical_process_exit(got_exit),
    );
    let interpreter_trace =
        prism::ObservationTrace::from_process(want.as_bytes(), &[], i32::from(want_exit));
    if native_trace != interpreter_trace {
        return Err(format!(
            "{tag} observation trace diverges for {}:\n  native: {:?}\n  interp: {:?}",
            case.display(),
            native_trace.observations,
            interpreter_trace.observations
        ));
    }
    if !leak_free(&leak) {
        return Err(format!(
            "{}: {tag} did not free all cells: {}",
            case.display(),
            leak.trim()
        ));
    }
    let Some(native_cells) = counter_report(&leak, ALLOCATED_SUFFIX) else {
        return Err(format!(
            "{}: {tag} reported no allocation count under {ALLOC_STATS}: {}",
            case.display(),
            leak.trim()
        ));
    };
    Ok(CaseCost {
        label: label_of(case),
        interp_steps: i64::try_from(reference.steps).unwrap_or(i64::MAX),
        native_cells,
    })
}

/// A case's name in harness output and in committed goldens: its path relative to
/// the crate root, the same `dir/name.pr` label the corpus manifests use.
pub fn label_of(case: &Path) -> String {
    case.strip_prefix(env!("CARGO_MANIFEST_DIR"))
        .unwrap_or(case)
        .to_string_lossy()
        .into_owned()
}

const DEFAULT_PARALLELISM: usize = 4;
const MAX_PARALLELISM: usize = 8;
const MIN_WORKER_COUNT: usize = 1;

/// Run `check` over `cases` across cores, collecting every failure so one run
/// reports all divergences rather than aborting at the first. Returns the
/// failure messages; callers assert emptiness with their own summary.
pub fn parallel_check(
    cases: &[PathBuf],
    check: impl Fn(&Path) -> Result<(), String> + Sync,
) -> Vec<String> {
    parallel_collect(cases, check).0
}

/// [`parallel_check`] for a check that also returns a measurement, as
/// `(failures, values)`. Values arrive in whatever order the workers finish, so a
/// caller that needs a stable order sorts them.
pub fn parallel_collect<T: Send>(
    cases: &[PathBuf],
    check: impl Fn(&Path) -> Result<T, String> + Sync,
) -> (Vec<String>, Vec<T>) {
    parallel_each(cases, |case| {
        let started = Instant::now();
        let result = check(case);
        record_case_time(case, started);
        result
    })
}

/// The worker pool underneath [`parallel_check`], generic over the item type so
/// generated-program sweeps reuse the same corpus workers as path-keyed sweeps.
pub fn parallel_each<I: Sync, T: Send>(
    items: &[I],
    check: impl Fn(&I) -> Result<T, String> + Sync,
) -> (Vec<String>, Vec<T>) {
    let next = AtomicUsize::new(0);
    let fails: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let values: Mutex<Vec<T>> = Mutex::new(Vec::new());
    let threads = thread::available_parallelism()
        .map_or(DEFAULT_PARALLELISM, NonZeroUsize::get)
        .min(MAX_PARALLELISM)
        .min(items.len().max(MIN_WORKER_COUNT));
    thread::scope(|s| {
        for _ in 0..threads {
            let worker = || loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(item) = items.get(i) else { break };
                match check(item) {
                    Ok(v) => values.lock().unwrap().push(v),
                    Err(e) => fails.lock().unwrap().push(e),
                }
            };
            s.spawn(worker);
        }
    });
    (fails.into_inner().unwrap(), values.into_inner().unwrap())
}
