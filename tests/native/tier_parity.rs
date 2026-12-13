// Tier-invisibility oracle: the effect-lowering cascade is a pure cost
// decision, so forcing a program onto a slower tier must not change one byte
// of observable output. `PRISM_EFFECT_TIER` (here set programmatically via
// `Config.flags.effect_tier`) caps the cascade; for every corpus program whose
// forced effect plan differs from its natural one, this gate builds the forced
// native binary and diffs its stdout (and leak report) against the
// interpreter. Native-only sub-lowering knobs (`native_effects`, `trampoline`)
// do not move the tier classifier, so they run a named effectful corpus twice
// and diff native output directly. Together these catch both cascade-level and
// fastest-vs-slowest native tier drift.
//
// The build/run/diff/leak path and the parallel fan-out are shared with
// tests/parity.rs through `support` (one leak predicate for both), so this file
// only adds the tier-forcing filter and floor.
//
// Programs whose lowering does not move under forcing are skipped: their forced
// build is byte-identical to the natural one parity.rs already diffs. What
// "does not move" means is the whole effect plan, not the tier label alone:
// lowering confines per region, so two configurations can agree on the label and
// still build a different region, refuse confinement for a different reason, or
// read different per-function facts off a differently erased tree. Selecting on
// the label would exclude exactly those programs, which are the ones a
// tier-invisibility gate exists for. A floor on the exercised count keeps the
// oracle from going vacuous if the forcing knob or the classifier silently
// breaks.

use prism::DumpPhase;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Instant;

use prism::{build_on, default_roots, Config, CorePass, DynFlags, EffectTier, ObservationTrace};

use super::{effect_plan, forced};

use crate::support::{
    check_native_parity, cleanup_bin, corpus_is_sharded, heavy_corpus_delegated, leak_free,
    parallel_check, parallel_collect, program_stderr, report_oracle_timing, require_cc,
    sharded_corpus, source, temp_bin, timed, OracleStep, CHECK_LEAKS,
};

const PROCESS_FAULT_EXIT: i32 = -1;
const MIN_STATE_FUSION_CASES: usize = 20;
const MIN_LOCAL_PARTIAL_CASES: usize = 30;
const MIN_FREE_MONAD_CASES: usize = 30;
const MIN_WHOLE_PROGRAM_CASES: usize = 60;
const MIN_ERASURE_CASES: usize = 20;
const MIN_SLOWEST_CASES: usize = 75;
const MIN_NATIVE_SUB_LOWERING_CASES: usize = 3;
const MIN_EXACT_SIZE_CASES: usize = 3;
const MIN_SUMMARY_CONSUMER_CASES: usize = 3;

// Force one point of the (floor, erasures) grid over the corpus, exercising
// exactly the programs whose effect plan moves under it, and require at least
// `floor_count` of them so the oracle cannot silently become vacuous.
fn run_forced(tier: EffectTier, erasures: bool, floor_count: usize) {
    if heavy_corpus_delegated() {
        return;
    }
    require_cc();
    let tag = if erasures {
        tier.label().to_string()
    } else {
        format!("{}-no-erasures", tier.label())
    };
    let tag = tag.as_str();
    let mut auto_cfg = Config::from_env();
    auto_cfg.update_flags(|flags| flags.compiler_cache = false);
    auto_cfg.update_flags(|flags| flags.quiet = true);
    // A program has two natural lowerings, and the plan has to move away from
    // both before the forced build is one parity.rs already covers. The
    // consolidated state route is the default and takes most effectful
    // programs whole, so against it alone the state point would select nothing
    // and go vacuous; the cascade behind it is what the other points move away
    // from.
    let mut cascade_cfg = auto_cfg.clone();
    cascade_cfg.update_flags(|flags| flags.consolidate = false);
    let forced_cfg = forced(tier, erasures);
    let base = Path::new(".");
    let roots = default_roots(base);
    // Planning costs three elaborations per case, so selection runs on the
    // worker pool too; the sort restores corpus order for the build pass.
    let started = Instant::now();
    let corpus = sharded_corpus();
    let membership = started.elapsed();
    let started = Instant::now();
    let (_, moved) = parallel_collect(&corpus, |case| {
        let full = source(case);
        let auto = timed(OracleStep::PlanAuto, || {
            effect_plan(&full, &roots, &auto_cfg)
        });
        let cascade = timed(OracleStep::PlanCascade, || {
            effect_plan(&full, &roots, &cascade_cfg)
        });
        let hard = timed(OracleStep::PlanForced, || {
            effect_plan(&full, &roots, &forced_cfg)
        });
        let moved = match (auto, cascade, hard) {
            (Ok(a), Ok(c), Ok(h)) => a != h || c != h,
            // A planning error under exactly one config is itself a tier
            // divergence; keep the case so the build surfaces it.
            _ => true,
        };
        Ok(moved.then(|| case.to_path_buf()))
    });
    let mut cases: Vec<PathBuf> = moved.into_iter().flatten().collect();
    cases.sort();
    let selection = started.elapsed();
    assert!(
        corpus_is_sharded() || cases.len() >= floor_count,
        r"forcing {tag} moved only {} corpus programs off their natural lowering (floor {floor_count}); the forcing knob or the effect planner likely broke",
        cases.len()
    );
    let started = Instant::now();
    let fails = parallel_check(&cases, |case| {
        check_native_parity(case, tag, |full, bin| {
            build_on(full, &roots, bin, &forced_cfg)
        })
    });
    report_oracle_timing(
        &format!("forced-{tag}"),
        &[
            ("membership", membership),
            ("selection", selection),
            ("parity", started.elapsed()),
        ],
    );
    assert!(
        fails.is_empty(),
        "{} of {} forced-{tag} cases diverged from the interpreter:\n{}",
        fails.len(),
        cases.len(),
        fails.join("\n")
    );
}

fn native_output(case: &Path, tag: &str, cfg: &Config) -> Result<Output, String> {
    let roots = default_roots(Path::new("."));
    let full = source(case);
    let stem = case.file_stem().unwrap().to_string_lossy();
    let bin = temp_bin(tag, &stem);
    if let Err(e) = build_on(&full, &roots, &bin, cfg) {
        cleanup_bin(&bin);
        return Err(format!("{}: {tag} build failed: {e}", case.display()));
    }
    let out = Command::new(&bin)
        .env(CHECK_LEAKS, "1")
        .output()
        .map_err(|e| format!("{}: {tag} spawn failed: {e}", case.display()));
    cleanup_bin(&bin);
    out
}

fn sub_lowering_cases() -> Vec<PathBuf> {
    [
        // Handler clauses threaded as values.
        "tests/cases/run/eff_fuse.pr",
        "tests/cases/run/eff_two_handlers.pr",
        // State-fusion paths.
        "tests/cases/run/fold_chains.pr",
        "examples/eff_state.pr",
        "examples/eff_writer.pr",
        // Selective and whole-program free-monad paths.
        "tests/cases/run/final_ctl.pr",
        "examples/eff_nontail.pr",
        "tests/cases/run/cancel_completed.pr",
        "examples/async.pr",
    ]
    .into_iter()
    .map(PathBuf::from)
    .collect()
}

fn run_native_diff(
    tag: &str,
    a_tag: &str,
    a_cfg: &Config,
    b_tag: &str,
    b_cfg: &Config,
    cases: &[PathBuf],
    floor: usize,
) {
    require_cc();
    assert!(
        cases.len() >= floor,
        "{tag} has only {} native-vs-native sub-lowering cases (floor {floor})",
        cases.len()
    );
    let fails = parallel_check(cases, |case| {
        let a = native_output(case, &format!("{tag}-{a_tag}"), a_cfg)?;
        let b = native_output(case, &format!("{tag}-{b_tag}"), b_cfg)?;
        let a_err = String::from_utf8_lossy(&a.stderr);
        let b_err = String::from_utf8_lossy(&b.stderr);
        if !leak_free(&a_err) || !leak_free(&b_err) {
            return Err(format!(
                "{tag} leak report failed for {}:\n  {a_tag}: {}\n  {b_tag}: {}",
                case.display(),
                a_err.trim(),
                b_err.trim()
            ));
        }
        let a_trace = ObservationTrace::from_process(
            &a.stdout,
            program_stderr(&a_err).as_bytes(),
            a.status.code().unwrap_or(PROCESS_FAULT_EXIT),
        );
        let b_trace = ObservationTrace::from_process(
            &b.stdout,
            program_stderr(&b_err).as_bytes(),
            b.status.code().unwrap_or(PROCESS_FAULT_EXIT),
        );
        if a_trace != b_trace {
            return Err(format!(
                "{tag} observation trace diverges for {}:\n  {a_tag}: {:?}\n  {b_tag}: {:?}",
                case.display(),
                a_trace.observations,
                b_trace.observations
            ));
        }
        Ok(())
    });
    assert!(
        fails.is_empty(),
        "{} of {} {tag} native-vs-native cases diverged:\n{}",
        fails.len(),
        cases.len(),
        fails.join("\n")
    );
}

// One point of the (floor, erasures) grid per test, each moving one axis at a
// time so a divergence names the knob that caused it. The floors below sit under
// the counts measured on a 346-program corpus (28, 40, 41, 89, 28, 108 in the
// order the tests appear) with enough slack that ordinary corpus churn does not
// trip them; when a floor does trip, its panic reports the true count, which is
// how the numbers here were derived and how a stale one is refreshed. Those
// counts predate selecting on the whole effect plan, which only ever admits more
// programs, so they remain lower bounds. Forcing `auto` is deliberately absent:
// it moves nothing, being the default.

// The floors, erasures left on. Evidence is not forceable either: flooring there
// is what `auto` already does.
#[test]
fn forced_state_fusion_matches_interpreter() {
    run_forced(EffectTier::StateFusion, true, MIN_STATE_FUSION_CASES);
}

#[test]
fn forced_local_partial_matches_interpreter() {
    run_forced(EffectTier::LocalPartial, true, MIN_LOCAL_PARTIAL_CASES);
}

#[test]
fn forced_free_monad_matches_interpreter() {
    run_forced(EffectTier::FreeMonad, true, MIN_FREE_MONAD_CASES);
}

#[test]
fn forced_whole_program_free_monad_matches_interpreter() {
    run_forced(
        EffectTier::WholeProgramFreeMonad,
        true,
        MIN_WHOLE_PROGRAM_CASES,
    );
}

// The other axis on its own: the erasures off, the cascade otherwise free, so a
// divergence here is the erasures' and not the ladder's.
#[test]
fn disabled_erasures_match_interpreter() {
    run_forced(EffectTier::Auto, false, MIN_ERASURE_CASES);
}

// Both axes at their extreme: nothing erased, everything reified, the whole
// program in the monad. There is nothing slower to fall back to, so this is the
// cascade's outer bound.
#[test]
fn slowest_lowering_matches_interpreter() {
    run_forced(EffectTier::WholeProgramFreeMonad, false, MIN_SLOWEST_CASES);
}

#[test]
fn native_effects_toggle_matches_native() {
    let mut fast = Config::from_env();
    fast.update_flags(|flags| flags.quiet = true);
    fast.update_flags(|flags| flags.compiler_cache = false);
    let mut slow = fast.clone();
    slow.update_flags(|flags| flags.native_effects = false);
    run_native_diff(
        "native-effects",
        "on",
        &fast,
        "off",
        &slow,
        &sub_lowering_cases(),
        MIN_NATIVE_SUB_LOWERING_CASES,
    );
}

#[test]
fn trampoline_toggle_matches_native() {
    let mut tramp = Config::from_env();
    tramp.update_flags(|flags| flags.native_effects = false);
    tramp.update_flags(|flags| flags.trampoline = true);
    tramp.update_flags(|flags| flags.quiet = true);
    tramp.update_flags(|flags| flags.compiler_cache = false);
    let mut no_tramp = tramp.clone();
    no_tramp.update_flags(|flags| flags.trampoline = false);
    run_native_diff(
        "trampoline",
        "on",
        &tramp,
        "off",
        &no_tramp,
        &sub_lowering_cases(),
        MIN_NATIVE_SUB_LOWERING_CASES,
    );
}

// The corpus programs whose fact sheets prove an exact element count today, so
// the sized-destination rewrite actually fires on them. Extend this list when a
// new program starts taking the sized path.
fn exact_size_cases() -> Vec<PathBuf> {
    [
        "examples/fixtures/compiler/deep_immutable.pr",
        "examples/fixtures/compiler/exact_size_map.pr",
        "examples/world.pr",
    ]
    .into_iter()
    .map(PathBuf::from)
    .collect()
}

// Sized destination allocation is the one rewrite whose failure mode is
// silent agreement: a wrong exact count fills the destination identically in
// both tiers, so interpreter parity cannot catch it. The only oracle is the
// program built with the pass on versus off, which is what this diff runs.
// The dump probe keeps the test honest: if the summary domain stops proving
// the count, the sized path never fires and the diff would pass vacuously.
#[test]
fn exact_size_toggle_matches_native() {
    let probe = source(Path::new("examples/fixtures/compiler/exact_size_map.pr"));
    let facts = prism::dump(DumpPhase::OptimizerFacts, &probe)
        .expect("the exact-size fixture dumps optimizer facts");
    assert!(
        facts.contains("$xs"),
        "the sized-destination rewrite no longer fires on its own fixture; the toggle diff below would be vacuous"
    );
    let mut base = DynFlags::from_env();
    base.quiet = true;
    base.compiler_cache = false;
    let sized = Config::from_flags(base.clone());
    base.no_exact_size = true;
    let growable = Config::from_flags(base);
    run_native_diff(
        "exact-size",
        "on",
        &sized,
        "off",
        &growable,
        &exact_size_cases(),
        MIN_EXACT_SIZE_CASES,
    );
}

fn summary_consumer_cases() -> Vec<PathBuf> {
    [
        "tests/cases/run/reified_under_world.pr",
        "examples/fold.pr",
        "examples/fixtures/compiler/iter_callback.pr",
        "examples/fixtures/compiler/known_closure.pr",
    ]
    .into_iter()
    .map(PathBuf::from)
    .collect()
}

// The interprocedural summaries feed three optimizing consumers: direct-call
// discovery in specialization, sized destination allocation, and the
// summary-admitted multi-site inliner. All three are cost decisions, so a
// build with every consumer disabled must be observationally identical to the
// default build. The tier probe keeps the diff honest: the first case's
// lowering tier is a promotion the summary-driven inlining earns, so if the
// domain stops feeding its consumers the probe fails before the diff can pass
// vacuously.
#[test]
fn summary_consumers_toggle_matches_native() {
    let probe = source(Path::new("tests/cases/run/reified_under_world.pr"));
    // The promotion the probe watches is a cascade one, and the consolidated
    // route reaches past it, so the probe asks the cascade while the diff
    // below runs the default build.
    let mut probe_cfg = Config::from_env();
    probe_cfg.update_flags(|flags| flags.consolidate = false);
    probe_cfg.update_flags(|flags| flags.quiet = true);
    let tier = prism::dump_on(
        DumpPhase::Tier,
        &probe,
        &default_roots(Path::new(".")),
        &probe_cfg,
    )
    .expect("the promoted case dumps its lowering tier");
    assert_eq!(
        tier.trim(),
        "local-partial",
        "the summary-driven promotion no longer fires; the toggle diff below would be vacuous"
    );
    let mut base = DynFlags::from_env();
    base.quiet = true;
    base.compiler_cache = false;
    let fed = Config::from_flags(base.clone());
    base.no_exact_size = true;
    let mut starved = Config::from_flags(base);
    for pass in [CorePass::HoSpecialize, CorePass::Inline] {
        starved
            .disable_pass(pass)
            .expect("an O1 summary consumer can be disabled");
    }
    run_native_diff(
        "summary-consumers",
        "fed",
        &fed,
        "starved",
        &starved,
        &summary_consumer_cases(),
        MIN_SUMMARY_CONSUMER_CASES,
    );
}
