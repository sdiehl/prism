//! Compare native traces and leaks across distinct lowered programs.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use prism::driver::{effect_strategy_on, observe_lowered_run_on, observe_run_on};
use prism::error::{Error, TypedCoreEffectLoweringFailure};
use prism::flags::{CheckedPass, EffectRoute, Proposal};
use prism::{
    build_on, default_roots, BackendOpt, Config, EffectStrategy, ObservationTrace, OptLevel, Root,
};

use crate::support::{
    canonical_process_exit, check_native_parity, cleanup_bin, corpus, corpus_is_sharded,
    heavy_corpus_delegated, label_of, leak_free, memo_reference, parallel_check, parallel_collect,
    program_stderr, require_cc, sharded_corpus, source, temp_bin, with_gate_cache, CHECK_LEAKS,
};
use prism::{dump_on, DumpPhase};

/// Gate-cache tag for a cross-tier verdict: one marker covers the whole grid
/// for a program, since the verdict is a pure function of source and compiler.
const CROSS_TAG: &str = "tier-cross-reification";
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
    "tests/fixtures/tier_cross/masked_ask.pr",
    "tests/fixtures/tier_cross/masked_state.pr",
    "tests/fixtures/tier_cross/masked_resume.pr",
    "tests/fixtures/tier_cross/paired_fold_take.pr",
    "tests/fixtures/tier_cross/recursive_mapper_handlers.pr",
    "tests/fixtures/tier_cross/recursive_callback_row.pr",
    "tests/fixtures/tier_cross/callback_pipeline.pr",
    "tests/fixtures/tier_cross/hoisted_handler_return.pr",
    "tests/fixtures/tier_cross/branch_forwarded_resume.pr",
    "tests/fixtures/tier_cross/reified_branch_answers.pr",
    "tests/fixtures/tier_cross/abort_split_handlers.pr",
    "tests/fixtures/tier_cross/abort_nested_payloads.pr",
    "tests/fixtures/tier_cross/abort_skips_effects.pr",
    "tests/fixtures/tier_cross/abort_after_resume.pr",
    "tests/fixtures/tier_cross/abort_crowded_state.pr",
    "tests/fixtures/tier_cross/stored_generic_carrier.pr",
    "tests/fixtures/tier_cross/adapter_island.pr",
    "tests/fixtures/tier_cross/producer_residual_io.pr",
    "tests/fixtures/tier_cross/effect_param_forwarder.pr",
    "tests/fixtures/tier_cross/payload_forwarder_generic_clause.pr",
    "tests/fixtures/tier_cross/payload_forcing_threaded_row.pr",
    "tests/fixtures/tier_cross/stored_cells_thunk.pr",
];

/// Pure and effectful uses of one higher-order function, plus an unrolled control.
const CONVENTION_CONTROL_CASES: &[&str] = &[
    "tests/fixtures/tier_cross/convention_split_map_pure.pr",
    "tests/fixtures/tier_cross/convention_split_map.pr",
    "tests/fixtures/tier_cross/convention_split_map_unrolled.pr",
];

const MIN_DISTINCT_TIER_PLANS: usize = 2;
const MIN_MOVED_CORPUS_CASES: usize = 60;
const TIER_REPORT_ENV: &str = "PRISM_TIER_REPORT";

fn grid() -> Vec<(String, Config)> {
    let mut grid = crate::LEVELS
        .map(|(label, opt)| (label.to_owned(), crate::configured(opt, true)))
        .to_vec();
    grid.push(("no-erasures".into(), crate::configured(OptLevel::O1, false)));
    let mut cells = crate::configured(OptLevel::O1, false);
    cells.update_flags(|flags| {
        flags.effect_route = EffectRoute::Cells;
        flags.thread_nontail = false;
    });
    grid.push(("cells".into(), cells));
    grid
}

const GOLDEN: &str = "tests/twin_traces.txt";
const DECLINES: &str = include_str!("../twin_declines.txt");

fn reference(full: &str) -> Result<ObservationTrace, String> {
    let run = memo_reference(full, false)?;
    Ok(ObservationTrace::from_process(
        run.term.as_bytes(),
        &[],
        i32::from(run.exit),
    ))
}

#[test]
#[ignore = "regenerate after reviewing corpus or output changes"]
fn accept_twin_traces() {
    assert!(!corpus_is_sharded());
    let (errors, mut rows) = parallel_collect(&corpus(), |case| {
        let trace = reference(&source(case))?;
        Ok(format!("{}\t{}\n", label_of(case), trace.digest))
    });
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!rows.is_empty());
    rows.sort();
    fs::write(GOLDEN, rows.concat()).unwrap();
}

type Declines<'a> = BTreeSet<(&'a str, &'a str)>;

fn declines<'a>(
    text: &'a str,
    grid: &[(String, Config)],
    cases: &BTreeMap<&str, &str>,
) -> Declines<'a> {
    let mut rows = BTreeSet::new();
    for line in text
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
    {
        let mut fields = line.splitn(3, '\t');
        let case = fields.next().unwrap();
        let tier = fields.next().expect("missing tier");
        assert!(
            fields.next().is_some_and(|why| !why.trim().is_empty()),
            "missing reason for {line}"
        );
        assert!(
            cases.contains_key(case) && grid.iter().any(|(name, _)| name == tier),
            "stale decline {line}"
        );
        assert!(rows.insert((case, tier)), "duplicate decline {line}");
    }
    rows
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
    golden: &BTreeMap<&str, &str>,
    declines: &Declines<'_>,
) -> Result<(), String> {
    let full = source(case);
    let name = label_of(case);
    let expected = reference(&full)?;
    if golden.get(name.as_str()).copied() != Some(expected.digest.as_str()) {
        return Err(format!("{name}: interpreter trace changed or missing, review before running accept_twin_traces"));
    }
    let mut plans = BTreeSet::new();
    let mut points = Vec::new();
    for (label, cfg) in grid {
        let listed = declines.contains(&(name.as_str(), label.as_str()));
        match dump_on(DumpPhase::Lowered, &full, roots, cfg) {
            Err(Error::TypedCoreEffectLowering(TypedCoreEffectLoweringFailure::Unsupported {
                ..
            })) if listed => continue,
            Err(err) => return Err(format!("{name} {label}: {err}")),
            Ok(_) if listed => return Err(format!("stale decline: {name} {label}")),
            Ok(plan) => {
                plans.insert(plan);
            }
        }
        points.push((label.as_str(), cfg));
    }
    if plans.len() >= MIN_DISTINCT_TIER_PLANS {
        exercised.fetch_add(1, Ordering::Relaxed);
    }
    let tag = format!("{CROSS_TAG}:{}:{DECLINES}", expected.digest);
    with_gate_cache(&full, &tag, || {
        for (label, cfg) in points {
            let run = tier_run(case, &full, roots, label, cfg)?;
            if run.trace != expected || !run.leak_clean {
                return Err(format!(
                    "{name} {label}: expected {:?}, got {:?}, {}",
                    expected.observations, run.trace.observations, run.leak_report
                ));
            }
        }
        Ok(())
    })
}

#[test]
fn tiers_match_each_other_on_the_corpus() {
    if heavy_corpus_delegated() {
        return;
    }
    require_cc();
    let roots = default_roots(Path::new("."));
    let mut grid = grid();
    let mut selective = crate::configured(OptLevel::O1, true);
    selective.update_flags(|flags| flags.effect_route = EffectRoute::Selective);
    grid.push(("selective".into(), selective));
    let cases = sharded_corpus();
    let exercised = AtomicUsize::new(0);
    let text = fs::read_to_string(GOLDEN).unwrap();
    let golden: BTreeMap<_, _> = text
        .lines()
        .map(|line| line.split_once('\t').unwrap())
        .collect();
    assert_eq!(golden.len(), text.lines().count());
    if !corpus_is_sharded() {
        assert_eq!(golden.len(), cases.len(), "stale twin traces");
    }
    let declines = declines(DECLINES, &grid, &golden);
    let fails = parallel_check(&cases, |case| {
        check_case(case, &roots, &grid, &exercised, &golden, &declines)
    });
    assert!(
        fails.is_empty(),
        "{} of {} cross-tier cases diverged:\n{}",
        fails.len(),
        cases.len(),
        fails.join("\n")
    );
    let moved = exercised.load(Ordering::Relaxed);
    // Each case already matched a golden digest. CI can check global
    // coverage by counting distinct labels and summing the moved counts.
    if let Some(path) = env::var_os(TIER_REPORT_ENV) {
        let report = serde_json::json!({
            "cases": cases.iter().map(|case| label_of(case)).collect::<Vec<_>>(),
            "expected": golden.len(),
            "moved": moved,
            "floor": MIN_MOVED_CORPUS_CASES,
        });
        fs::write(path, report.to_string()).unwrap();
    }
    assert!(
        corpus_is_sharded() || moved >= MIN_MOVED_CORPUS_CASES,
        "forcing moved only {moved} corpus programs off their natural lowering (floor {MIN_MOVED_CORPUS_CASES}); the forcing knob or the effect planner likely broke"
    );
}

#[test]
fn solver_snapshots_match_the_ordered_forest_on_every_tier() {
    require_cc();
    let case = Path::new("tests/fixtures/tier_cross/solver_snapshots.pr");
    let roots = default_roots(Path::new("."));
    let full = source(case);
    let expected = ObservationTrace::from_process(b"true\n", b"", 0);
    for (label, cfg) in grid() {
        let run = tier_run(case, &full, &roots, &label, &cfg).unwrap();
        assert_eq!(run.trace, expected, "{label}");
        assert!(run.leak_clean, "{label}: {}", run.leak_report);
    }
}

// Run every grid point even when two configurations lower identically.
#[test]
fn tiers_match_each_other_on_adversarial_fixtures() {
    require_cc();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let roots = default_roots(Path::new("."));
    let grid = grid();
    let cases: Vec<PathBuf> = FIXTURE_CASES.iter().map(|case| root.join(case)).collect();
    let fails = parallel_check(&cases, |case| {
        let full = source(case);
        let points: Vec<_> = grid
            .iter()
            .map(|(name, cfg)| (name.as_str(), cfg))
            .collect();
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
        for erasures in [false, true] {
            let mut cfg = Config::default();
            cfg.update_flags(|flags| {
                flags.opt_level = opt;
                flags.backend_opt = backend;
                flags.compiler_cache = false;
                flags.quiet = true;
                flags.erasures = erasures;
            });
            let strategy = effect_strategy_on(&full, Path::new("."), &cfg).unwrap();
            let wanted = EffectStrategy::StateFusion;
            assert_eq!(strategy, wanted, "erasures={erasures}, {opt:?}/{backend:?}");
            let label = format!("forwarding-{erasures}-{opt:?}-{backend:?}");
            let run = tier_run(&case, &full, &roots, &label, &cfg).unwrap();
            assert_eq!(run.trace, expected, "{label}: wrong observation trace");
            assert!(run.leak_clean, "{label}: {}", run.leak_report);
        }
    }
}

#[test]
fn handler_exit_and_shared_state_order() {
    require_cc();
    let roots = default_roots(Path::new("."));
    for (name, output) in [
        ("cleanup_outer_abort", "clause 1\ncleanup 1\n17\n"),
        ("cleanup_parameter_once", "cleanup\ndiscarded\n"),
        // Saving a continuation exits the handler. Applying it re-enters.
        ("cleanup_parameter", "cleanup\napply\ncleanup\n7\n"),
        ("shared_answer", "3\n10\n10\n"),
    ] {
        let case = Path::new("tests/cases/run").join(format!("{name}.pr"));
        let full = source(&case);
        let expected = ObservationTrace::from_process(output.as_bytes(), &[], 0);
        let mut reference = None;
        for opt in [OptLevel::O0, OptLevel::O1] {
            for erasures in [false, true] {
                let cfg = crate::configured(opt, erasures);
                let label = format!("{name}-{opt:?}-{erasures}");
                let run = observe_run_on(
                    &full,
                    &roots,
                    &mut Vec::new(),
                    &mut Cursor::new([]),
                    &cfg,
                    vec![],
                )
                .unwrap();
                assert!(run.fault.is_none(), "{label}: {:?}", run.fault);
                assert_eq!(
                    run.canonical_trace
                        .process_projection(run.exit.unwrap_or(0)),
                    expected,
                    "{label}"
                );
                let trace = reference.get_or_insert_with(|| run.canonical_trace.clone());
                assert_eq!(&run.canonical_trace, trace, "{label}");
                let (lowered, _) = observe_lowered_run_on(&full, &roots, &cfg).unwrap();
                assert_eq!(&lowered, trace, "{label}");
                let native = tier_run(&case, &full, &roots, &label, &cfg).unwrap();
                assert!(native.leak_clean, "{label}: {}", native.leak_report);
                assert_eq!(native.trace, expected, "{label}");
            }
        }
    }
}

#[test]
fn derived_traversal_preserves_visitor_order_across_tiers() {
    assert_all_tiers(Path::new("tests/fixtures/tier_cross/derive_traverse.pr"));
}

#[test]
fn tensor_matmul_preserves_order_across_tiers() {
    assert_all_tiers(Path::new("tests/fixtures/tier_cross/tensor_matmul.pr"));
}

fn assert_all_tiers(case: &Path) {
    require_cc();
    let full = source(case);
    let roots = default_roots(Path::new("."));
    let expected = reference(&full).unwrap();
    for (label, config) in grid() {
        let run = tier_run(case, &full, &roots, &label, &config).unwrap();
        assert!(run.leak_clean, "{label}: {}", run.leak_report);
        assert_eq!(run.trace, expected, "{label}");
    }
}

#[test]
fn tensor_chain_matches_eager_arithmetic_on_all_tiers() {
    require_cc();
    let case = Path::new("tests/fixtures/tier_cross/tensor_chain.pr");
    let full = source(case);
    let roots = default_roots(Path::new("."));
    let eager = full.replace("= fused(", "= eager(");
    assert_ne!(full, eager);
    let expected = reference(&eager).unwrap();
    assert_eq!(reference(&full).unwrap(), expected);
    for (label, config) in grid() {
        let run = tier_run(case, &full, &roots, &label, &config).unwrap();
        assert!(run.leak_clean, "{label}: {}", run.leak_report);
        assert_eq!(run.trace, expected, "{label}");
    }
}

#[test]
fn arena_lifetimes_match_on_all_tiers() {
    require_cc();
    let roots = default_roots(Path::new("."));
    for path in [
        "tests/fixtures/tier_cross/arena_throw.pr",
        "tests/fixtures/tier_cross/arena_resume.pr",
        "tests/fixtures/tier_cross/arena_scratch.pr",
        "tests/cases/perf/arena_shared_builder.pr",
        "tests/cases/perf/arena_stencil.pr",
    ] {
        let case = Path::new(path);
        let full = source(case);
        let expected = reference(&full).unwrap();
        let mut disabled = crate::configured(OptLevel::O2, true);
        disabled
            .update_flags(|f| f.test_proposal = Some((CheckedPass::ArenaExit, Proposal::Disable)));
        let mut configs = grid();
        configs.push(("ordinary".into(), disabled));
        for (label, cfg) in configs {
            let run = tier_run(case, &full, &roots, &label, &cfg).unwrap();
            assert!(run.leak_clean, "{path} {label}: {}", run.leak_report);
            assert_eq!(run.trace, expected, "{path} {label}");
        }
    }
}

#[test]
fn refused_proposals_match_disabled_passes() {
    require_cc();
    let case = Path::new("tests/fixtures/tier_cross/reified_branch_answers.pr");
    let full = source(case);
    let roots = default_roots(Path::new("."));
    for (pass, key) in [
        (CheckedPass::Fusion, "fusion"),
        (CheckedPass::State, "state"),
        (CheckedPass::Ownership, "ownership"),
        (CheckedPass::Reuse, "reuse"),
        (CheckedPass::RefUpdate, "ref_update"),
        (CheckedPass::Ranges, "ranges"),
        (CheckedPass::ArenaExit, "arena_exit"),
    ] {
        let case = if pass == CheckedPass::Fusion {
            Path::new("tests/cases/fuse/map_filter_sum.pr")
        } else if pass == CheckedPass::ArenaExit {
            Path::new("examples/arena.pr")
        } else if pass == CheckedPass::Ranges {
            Path::new("tests/cases/perf/range_loop.pr")
        } else if pass == CheckedPass::RefUpdate {
            Path::new("tests/fixtures/tier_equiv/buffer_cell.pr")
        } else {
            case
        };
        let full = source(case);
        let expected = reference(&full).unwrap();
        for mode in [Proposal::Refuse, Proposal::Disable] {
            let mut cfg = Config::default();
            cfg.update_flags(|flags| {
                flags.fuse = pass == CheckedPass::Fusion;
                flags.test_proposal = Some((pass, mode));
            });
            let facts = dump_on(DumpPhase::OptimizerFacts, &full, &roots, &cfg).unwrap();
            let facts: serde_json::Value = serde_json::from_str(&facts).unwrap();
            let counts = facts["refusals"].as_object().unwrap();
            for name in [
                "fusion",
                "state",
                "ownership",
                "reuse",
                "ref_update",
                "ranges",
                "arena_exit",
            ] {
                assert_eq!(
                    counts[name],
                    usize::from(name == key && mode == Proposal::Refuse),
                    "{pass:?} {mode:?}"
                );
            }
            let run = tier_run(case, &full, &roots, key, &cfg).unwrap();
            assert_eq!(run.trace, expected, "{pass:?} {mode:?}");
            assert!(run.leak_clean, "{}", run.leak_report);
        }
    }
    let mut cfg = Config::default();
    cfg.update_flags(|flags| {
        flags.test_proposal = Some((CheckedPass::State, Proposal::Refuse));
        flags.effect_route = EffectRoute::Cells;
    });
    assert!(matches!(
        dump_on(DumpPhase::OptimizerFacts, &full, &roots, &cfg),
        Err(Error::TypedCoreEffectLowering(
            TypedCoreEffectLoweringFailure::Verification { .. }
        ))
    ));
}

#[test]
fn corpus_has_no_verifier_refusals() {
    if heavy_corpus_delegated() {
        return;
    }
    let cfg = crate::configured(OptLevel::O2, true);
    let roots = default_roots(Path::new("."));
    let failures = parallel_check(&sharded_corpus(), |case| {
        let raw = dump_on(DumpPhase::OptimizerFacts, &source(case), &roots, &cfg)
            .map_err(|error| format!("{}: {error}", case.display()))?;
        let doc: serde_json::Value = serde_json::from_str(&raw).unwrap();
        let counts = doc["refusals"].as_object().unwrap();
        if counts.values().all(|value| value.as_u64() == Some(0)) {
            Ok(())
        } else {
            Err(format!("{}: {counts:?}", case.display()))
        }
    });
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
#[test]
fn string_offsets_and_partial_map_applications() {
    require_cc();
    let case = Path::new("tests/fixtures/tier_cross/string_map_boundaries.pr");
    let full = source(case);
    let roots = default_roots(Path::new("."));
    let expected = reference(&full).unwrap();
    assert_eq!(
        expected,
        ObservationTrace::from_process(b"true\ntrue\n", b"", 0)
    );
    for (label, config) in grid() {
        let run = tier_run(case, &full, &roots, &label, &config).unwrap();
        assert!(run.leak_clean, "{label}: {}", run.leak_report);
        assert_eq!(run.trace, expected, "{label}");
    }
}

#[test]
fn grid_coordinates_are_checked_independently_across_tiers() {
    assert_all_tiers(Path::new("tests/fixtures/tier_cross/grid.pr"));
}

// Keep these outside the input-sharded corpus. Each execution is compared
// with pinned bytes, including the unoptimized and forced-cell routes.
#[test]
fn erasure_preserves_hidden_resumptions_and_cleanup_order() {
    require_cc();
    let roots = default_roots(Path::new("."));
    let mut configs = Vec::new();
    for (label, opt) in crate::LEVELS {
        for route in [
            EffectRoute::Auto,
            EffectRoute::Selective,
            EffectRoute::Cells,
        ] {
            for erase in [true, false] {
                let mut cfg = crate::configured(opt, erase);
                cfg.update_flags(|flags| {
                    flags.effect_route = route;
                    flags.thread_nontail = route != EffectRoute::Cells;
                });
                configs.push((format!("{label}-{route:?}-erasures-{erase}"), cfg));
            }
        }
    }
    for (file, output) in [
        ("opaque_choice", "[2, 1]\n"),
        ("direct_callback_alias", "[12]\n[2]\n"),
        ("tuple_choice", "[12, 11]\n"),
        ("cleanup_cell", "0\n"),
        ("cleanup_driver", "0\n"),
        ("cleanup_callback", "0\n1\n"),
        ("cleanup_resume_argument", "1\n42\n"),
        ("cleanup_resume_bridge", "1\n42\n"),
        ("cleanup_resume_stored", "0\n1\n42\n"),
        ("cleanup_resume_tuple", "0\n1\n42\n"),
    ] {
        let case = PathBuf::from(format!("tests/fixtures/tier_cross/{file}.pr"));
        let full = source(&case);
        let expected = ObservationTrace::from_process(output.as_bytes(), &[], 0);
        assert_eq!(reference(&full).unwrap(), expected, "{file}");
        for (label, cfg) in &configs {
            let run = tier_run(&case, &full, &roots, label, cfg).unwrap();
            assert_eq!(run.trace, expected, "{file} {label}");
            assert!(run.leak_clean, "{file} {label}: {}", run.leak_report);
        }
    }
}

#[test]
fn scalar_and_assignment_boundaries_match_native() {
    require_cc();
    let roots = default_roots(Path::new("."));
    for (file, output) in [
        ("compound_key", "next called\n110\n"),
        ("entropy_range", "0\n"),
        ("nested_key", "first\nsecond\n13\n"),
        ("field_key", "next\n13\n"),
        ("instance_scope", "42\n"),
        (
            "scalar_edges",
            "true\n0\nfalse\ntrue\nfalse\nfalse\n-9223372036854775808\n",
        ),
    ] {
        let case = PathBuf::from(format!("tests/fixtures/tier_cross/{file}.pr"));
        let full = source(&case);
        let expected = ObservationTrace::from_process(output.as_bytes(), &[], 0);
        assert_eq!(reference(&full).unwrap(), expected, "{file}");
        for (label, cfg) in grid() {
            let run = tier_run(&case, &full, &roots, &label, &cfg).unwrap();
            assert_eq!(run.trace, expected, "{file} {label}");
            assert!(run.leak_clean, "{file} {label}: {}", run.leak_report);
        }
    }
}

#[test]
fn callback_scopes_and_match_instantiations_agree_across_tiers() {
    require_cc();
    let roots = default_roots(Path::new("."));
    for (fixture, output) in [
        ("generic_match.pr", "ok\n"),
        ("nested_newtype.pr", "42\n0\n0\n4\n5\n-6\n7\n9\n"),
        ("private_loop.pr", "3\n"),
        ("scoped_callbacks.pr", "(25, 12, Ok(8))\n"),
    ] {
        let case = Path::new("tests/fixtures/tier_cross").join(fixture);
        let full = source(&case);
        let expected = ObservationTrace::from_process(output.as_bytes(), b"", 0);
        assert_eq!(reference(&full).unwrap(), expected, "{fixture}");
        for (label, config) in grid() {
            let run = tier_run(&case, &full, &roots, &label, &config).unwrap();
            assert!(run.leak_clean, "{fixture} {label}: {}", run.leak_report);
            assert_eq!(run.trace, expected, "{fixture} {label}");
        }
    }
}

#[test]
fn forced_cells_preserve_handler_and_callback_answers() {
    require_cc();
    let roots = default_roots(Path::new("."));
    // The corpus grid disables erasure on the cells route. Exercise the
    // combination a diagnostic build gets with erasure still enabled.
    for file in ["default_or", "for_break", "stable_ladder", "wire_laws"] {
        let case = PathBuf::from(format!("tests/cases/run/{file}.pr"));
        let full = source(&case);
        let expected = reference(&full).unwrap();
        for (label, opt) in crate::LEVELS {
            let mut cfg = crate::configured(opt, true);
            cfg.update_flags(|flags| flags.effect_route = EffectRoute::Cells);
            let run = tier_run(&case, &full, &roots, label, &cfg).unwrap();
            assert_eq!(run.trace, expected, "{file} {label}");
            assert!(run.leak_clean, "{file} {label}: {}", run.leak_report);
        }
    }
}
