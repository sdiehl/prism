// Tier-vs-tier differential oracle. The cascade's contract is that the tier it
// picks is unobservable, and the parity oracles prove each tier against the
// interpreter one at a time. This gate closes the remaining seam by comparing
// the tiers directly to each other: for every program whose effect plan moves
// under forcing, it builds one native binary per distinct plan across the
// forced-tier grid and requires the full observation traces (stdout, stderr,
// exit code) and leak verdicts to agree pairwise. Because no interpreter
// reference run is needed, the committed adversarial fixtures below can carry
// content the interpreter-anchored corpus filter would exclude, and a
// divergence names the two configurations that disagree rather than pointing
// at the reference.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use prism::driver::{effect_strategy_on, ArtifactField};
use prism::{
    build_on, default_roots, BackendOpt, Config, EffectStrategy, EffectTier, ObservationTrace,
    OptLevel, Root,
};

use super::{effect_plan, forced};
use crate::support::{
    canonical_process_exit, check_native_parity, cleanup_bin, corpus_is_sharded,
    heavy_corpus_delegated, leak_free, parallel_check, program_stderr, require_cc, sharded_corpus,
    source, temp_bin, with_gate_cache, CHECK_LEAKS,
};

/// Gate-cache tag for a cross-tier verdict: one marker covers the whole grid
/// for a program, since the verdict is a pure function of source and compiler.
const CROSS_TAG: &str = "tier-cross-reification";
const REIFIED_POSITION: &str = ArtifactField::Reify.label();
const REIFIED_FORWARDING_CASE: &str = "tests/fixtures/tier_cross/reified_forwarded_resume.pr";
const REIFIED_FORWARDING_OUTPUT: &[u8] = b"15\n";

/// Committed adversarial programs this gate must always exercise; their output
/// bytes sit on the seams (NUL, multibyte boundaries) where tiers could
/// disagree without any ordinary corpus program noticing, and the two deep
/// resumption loops on the seam where a tier could disagree about whether the
/// program terminates at all. Those two run long enough to exhaust the stack
/// under a lowering that keeps a resumption hop on it, so an exit code is the
/// observation that moves.
const FIXTURE_CASES: &[&str] = &[
    "tests/fixtures/tier_cross/nul_byte.pr",
    "tests/fixtures/tier_cross/non_ascii.pr",
    "tests/fixtures/tier_cross/byte_seams.pr",
    "tests/fixtures/tier_cross/thunk_param.pr",
    "tests/fixtures/tier_cross/convention_split_map.pr",
    "tests/fixtures/tier_cross/convention_split_map_unrolled.pr",
    "tests/fixtures/tier_cross/deep_mixed_arms.pr",
    "tests/fixtures/tier_cross/deep_forwarded_resume.pr",
    "tests/fixtures/tier_cross/stream_guard_consumer.pr",
    "tests/fixtures/tier_cross/branch_forwarded_resume.pr",
    "tests/fixtures/tier_cross/abort_split_handlers.pr",
    "tests/fixtures/tier_cross/abort_nested_payloads.pr",
    "tests/fixtures/tier_cross/abort_skips_effects.pr",
    "tests/fixtures/tier_cross/abort_crowded_state.pr",
    "tests/fixtures/tier_cross/stored_generic_carrier.pr",
    "tests/fixtures/tier_cross/adapter_island.pr",
    "tests/fixtures/tier_cross/producer_residual_io.pr",
    "tests/fixtures/tier_cross/effect_param_forwarder.pr",
    "tests/fixtures/tier_cross/payload_forwarder_generic_clause.pr",
    "tests/fixtures/tier_cross/payload_forcing_threaded_row.pr",
    "tests/fixtures/tier_cross/stored_cells_thunk.pr",
];

/// The convention-split three-way control. All three receive ordinary native
/// parity and leak checking; the mixed and unrolled cases additionally sit in
/// `FIXTURE_CASES`, because their plans must move under tier forcing. The pure
/// control intentionally has only one plan, pinned by the compiler test.
const CONVENTION_CONTROL_CASES: &[&str] = &[
    "tests/fixtures/tier_cross/convention_split_map_pure.pr",
    "tests/fixtures/tier_cross/convention_split_map.pr",
    "tests/fixtures/tier_cross/convention_split_map_unrolled.pr",
];

const MIN_DISTINCT_TIER_PLANS: usize = 2;
const MIN_MOVED_CORPUS_CASES: usize = 60;

/// The forced grid: the natural lowering, every cap the cascade accepts, and
/// the erasure-free outer bound.
fn grid() -> Vec<(String, Config)> {
    let mut auto_cfg = Config::from_env();
    auto_cfg.update_flags(|flags| flags.compiler_cache = false);
    auto_cfg.update_flags(|flags| flags.quiet = true);
    auto_cfg.update_flags(|flags| {
        flags.effect_tier = EffectTier::Auto;
        flags.consolidate = true;
        flags.reify = false;
        flags.trampoline = true;
    });
    let mut reified_cfg = auto_cfg.clone();
    reified_cfg.update_flags(|flags| flags.reify = true);
    let mut points = vec![("auto".to_string(), auto_cfg)];
    for tier in EffectTier::ALL
        .into_iter()
        .filter(|tier| *tier != EffectTier::Auto)
    {
        let mut cfg = forced(tier, true);
        cfg.update_flags(|flags| {
            flags.reify = false;
            flags.trampoline = true;
        });
        points.push((tier.label().to_string(), cfg));
    }
    let mut whole = forced(EffectTier::WholeProgramFreeMonad, false);
    whole.update_flags(|flags| {
        flags.reify = false;
        flags.trampoline = true;
    });
    points.push((
        format!("{}-no-erasures", EffectTier::WholeProgramFreeMonad.label()),
        whole,
    ));
    points.push((REIFIED_POSITION.to_string(), reified_cfg));
    points
}

/// One configuration per distinct effect plan and reification setting. The
/// state strategy label alone cannot distinguish direct threading from the
/// queue-backed implementation, so the explicit reification position survives
/// even when its plan text matches. A planning error is kept as its
/// own "plan" so the survivor's build surfaces the real error: a program that
/// plans under one configuration and not another has already diverged.
fn survivors<'g>(
    full: &str,
    roots: &[Root],
    grid: &'g [(String, Config)],
) -> Vec<(&'g str, &'g Config)> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for (label, cfg) in grid {
        let plan =
            effect_plan(full, roots, cfg).unwrap_or_else(|error| format!("plan error: {error}"));
        if seen.insert((cfg.flags().reify, plan)) {
            out.push((label.as_str(), cfg));
        }
    }
    out
}

/// The existing tier-engagement floor counts changes within the old grid,
/// independently of the extra reification position retained above.
fn distinct_tiers(points: &[(&str, &Config)]) -> usize {
    points
        .iter()
        .filter(|(label, _)| *label != REIFIED_POSITION)
        .count()
}

/// Everything a tier run observes: the trace the contract pins plus the leak
/// verdict, labelled by the grid point that produced it.
struct TierRun {
    label: String,
    trace: ObservationTrace,
    leak_clean: bool,
    leak_report: String,
}

fn tier_run(
    case: &Path,
    full: &str,
    roots: &[Root],
    label: &str,
    cfg: &Config,
) -> Result<TierRun, String> {
    let stem = case.file_stem().unwrap().to_string_lossy();
    let bin = temp_bin(&format!("cross-{label}"), &stem);
    if let Err(error) = build_on(full, roots, &bin, cfg) {
        cleanup_bin(&bin);
        return Err(format!(
            "{}: cross-{label} build failed: {error}",
            case.display()
        ));
    }
    let run = Command::new(&bin).env(CHECK_LEAKS, "1").output();
    cleanup_bin(&bin);
    let out =
        run.map_err(|error| format!("{}: cross-{label} spawn failed: {error}", case.display()))?;
    let Some(exit) = out.status.code() else {
        return Err(format!(
            "cross-{label} process faulted for {} without an exit code",
            case.display()
        ));
    };
    let stderr = String::from_utf8_lossy(&out.stderr);
    Ok(TierRun {
        label: label.to_string(),
        trace: ObservationTrace::from_process(
            &out.stdout,
            program_stderr(&stderr).as_bytes(),
            canonical_process_exit(exit),
        ),
        leak_clean: leak_free(&stderr),
        leak_report: stderr.trim().to_string(),
    })
}

/// Build and run every surviving grid point for `case` and require the runs to
/// agree with each other on the full trace and on leak freedom.
///
/// # Errors
/// Reports the failing configuration on a build error, process fault, leak,
/// or difference in the observed trace.
pub fn diff_survivors(
    case: &Path,
    full: &str,
    roots: &[Root],
    points: &[(&str, &Config)],
) -> Result<(), String> {
    let mut runs = Vec::with_capacity(points.len());
    for (label, cfg) in points {
        runs.push(tier_run(case, full, roots, label, cfg)?);
    }
    for run in &runs {
        if !run.leak_clean {
            return Err(format!(
                "{}: cross-{} did not free all cells: {}",
                case.display(),
                run.label,
                run.leak_report
            ));
        }
    }
    let (first, rest) = runs
        .split_first()
        .ok_or_else(|| format!("{}: empty tier grid", case.display()))?;
    for run in rest {
        if run.trace != first.trace {
            return Err(format!(
                "tiers observably diverge for {}:\n  {}: {:?}\n  {}: {:?}",
                case.display(),
                first.label,
                first.trace.observations,
                run.label,
                run.trace.observations
            ));
        }
    }
    Ok(())
}

fn check_case(
    case: &Path,
    roots: &[Root],
    grid: &[(String, Config)],
    exercised: &AtomicUsize,
) -> Result<(), String> {
    let full = source(case);
    let points = survivors(&full, roots, grid);
    if points.len() < MIN_DISTINCT_TIER_PLANS {
        // Every grid point lowers this program identically, so the natural
        // parity oracle already pins the one binary that exists.
        return Ok(());
    }
    if distinct_tiers(&points) >= MIN_DISTINCT_TIER_PLANS {
        exercised.fetch_add(1, Ordering::Relaxed);
    }
    with_gate_cache(&full, CROSS_TAG, || {
        diff_survivors(case, &full, roots, &points)
    })
}

// The corpus sweep. The floor sits under the union of the per-tier moved
// counts the tier-parity floors were derived from (their per-knob counts were
// 28 to 108 on a 346-program corpus, and any program counted there is counted
// here); when it trips, the panic reports the true count, which is how a stale
// floor is refreshed.
#[test]
fn tiers_match_each_other_on_the_corpus() {
    if heavy_corpus_delegated() {
        return;
    }
    require_cc();
    let roots = default_roots(Path::new("."));
    let grid = grid();
    let cases = sharded_corpus();
    let exercised = AtomicUsize::new(0);
    let fails = parallel_check(&cases, |case| check_case(case, &roots, &grid, &exercised));
    assert!(
        fails.is_empty(),
        "{} of {} cross-tier cases diverged:\n{}",
        fails.len(),
        cases.len(),
        fails.join("\n")
    );
    let moved = exercised.load(Ordering::Relaxed);
    assert!(
        corpus_is_sharded() || moved >= MIN_MOVED_CORPUS_CASES,
        "forcing moved only {moved} corpus programs off their natural lowering (floor {MIN_MOVED_CORPUS_CASES}); the forcing knob or the effect planner likely broke"
    );
}

// The committed adversarial fixtures, unconditionally: each must both move
// under forcing (a fixture whose plan stops moving has stopped testing the
// cascade and fails here by name) and agree across its grid.
#[test]
fn tiers_match_each_other_on_adversarial_fixtures() {
    require_cc();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let roots = default_roots(Path::new("."));
    let grid = grid();
    let cases: Vec<PathBuf> = FIXTURE_CASES.iter().map(|case| root.join(case)).collect();
    let fails = parallel_check(&cases, |case| {
        let full = source(case);
        let points = survivors(&full, &roots, &grid);
        if distinct_tiers(&points) < MIN_DISTINCT_TIER_PLANS {
            return Err(format!(
                "{}: fixture's effect plan no longer moves under forcing; it has stopped exercising the cascade",
                case.display()
            ));
        }
        with_gate_cache(&full, CROSS_TAG, || {
            diff_survivors(case, &full, &roots, &points)
        })
    });
    assert!(
        fails.is_empty(),
        "{} of {} adversarial cross-tier fixtures failed:\n{}",
        fails.len(),
        cases.len(),
        fails.join("\n")
    );
}

#[test]
fn convention_split_controls_match_the_interpreter_and_do_not_leak() {
    require_cc();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let roots = default_roots(Path::new("."));
    let mut cfg = Config::from_env();
    cfg.update_flags(|flags| flags.compiler_cache = false);
    cfg.update_flags(|flags| flags.quiet = true);
    let cases: Vec<PathBuf> = CONVENTION_CONTROL_CASES
        .iter()
        .map(|case| root.join(case))
        .collect();
    let fails = parallel_check(&cases, |case| {
        check_native_parity(case, "convention-control", |source, output| {
            build_on(source, &roots, output, &cfg)
        })
    });
    assert!(
        fails.is_empty(),
        "{} of {} convention controls failed native parity/leak:\n{}",
        fails.len(),
        cases.len(),
        fails.join("\n")
    );
}

#[test]
fn reified_forwarded_resumptions_run_in_constant_stack() {
    require_cc();
    let case = Path::new(env!("CARGO_MANIFEST_DIR")).join(REIFIED_FORWARDING_CASE);
    let roots = default_roots(Path::new("."));
    let full = source(&case);
    let expected = ObservationTrace::from_process(REIFIED_FORWARDING_OUTPUT, b"", 0);
    for (opt, backend) in [
        (OptLevel::O0, BackendOpt::O0),
        (OptLevel::default(), BackendOpt::default()),
    ] {
        for reify in [false, true] {
            let mut cfg = Config::default();
            cfg.update_flags(|flags| {
                flags.opt_level = opt;
                flags.backend_opt = backend;
                flags.compiler_cache = false;
                flags.quiet = true;
                flags.reify = reify;
            });
            let strategy = effect_strategy_on(&full, Path::new("."), &cfg).unwrap();
            let wanted = if reify {
                EffectStrategy::StateFusion
            } else {
                EffectStrategy::WholeProgramFreeMonad
            };
            assert_eq!(strategy, wanted, "reify={reify}, {opt:?}/{backend:?}");
            let label = format!("forwarding-{reify}-{opt:?}-{backend:?}");
            let run = tier_run(&case, &full, &roots, &label, &cfg).unwrap();
            assert_eq!(run.trace, expected, "{label}: wrong observation trace");
            assert!(run.leak_clean, "{label}: {}", run.leak_report);
        }
    }
}
