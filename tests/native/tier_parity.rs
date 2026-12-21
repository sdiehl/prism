use prism::DumpPhase;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Instant;

use prism::{build_on, default_roots, Config, CorePass, DynFlags, ObservationTrace};

use super::effect_plan;

use crate::support::{
    check_native_parity, cleanup_bin, corpus_is_sharded, heavy_corpus_delegated, leak_free,
    parallel_check, parallel_collect, program_stderr, report_oracle_timing, require_cc,
    sharded_corpus, source, temp_bin, timed, OracleStep, CHECK_LEAKS,
};

const PROCESS_FAULT_EXIT: i32 = -1;
const MIN_ERASURE_CASES: usize = 20;
const MIN_EXACT_SIZE_CASES: usize = 3;
const MIN_SUMMARY_CONSUMER_CASES: usize = 3;
#[test]
fn buffer_write_preserves_snapshots_across_resumptions() {
    require_cc();
    let roots = default_roots(Path::new("."));
    for path in [
        "examples/lu.pr",
        "tests/fixtures/tier_equiv/matrix_index.pr",
        "tests/fixtures/tier_equiv/counted_exit.pr",
        "tests/fixtures/tier_equiv/buffer_resume.pr",
        "tests/fixtures/tier_equiv/hashmap_resume.pr",
        "tests/fixtures/tier_equiv/collections.pr",
        "tests/fixtures/tier_equiv/buffer_alias.pr",
        "tests/fixtures/tier_equiv/buffer_loop.pr",
        "tests/fixtures/tier_equiv/buffer_dependence.pr",
        "tests/fixtures/tier_equiv/buffer_cell.pr",
        "tests/fixtures/language/finally/buffer_write.pr",
        "tests/fixtures/language/finally/buffer_local.pr",
    ] {
        let case = Path::new(path);
        for erasures in [true, false] {
            let cfg = crate::configured(prism::OptLevel::O2, erasures);
            check_native_parity(case, &format!("buffer-write-{erasures}"), |full, bin| {
                build_on(full, &roots, bin, &cfg)
            })
            .unwrap();
        }
    }
}

// A known-constructor match binds a field the constructor accepted by
// subtyping, so the inlined route and the uninlined one must both verify and
// agree with the interpreter. The wildcard cases own heap arguments that every
// route has to release.
#[test]
fn typed_rewrites_keep_field_and_parameter_binders() {
    require_cc();
    let roots = default_roots(Path::new("."));
    let inlined = crate::configured(prism::OptLevel::O2, true);
    let mut uninlined = crate::configured(prism::OptLevel::O2, true);
    uninlined
        .disable_pass(CorePass::Inline)
        .expect("inlining can be disabled");
    let unoptimized = crate::configured(prism::OptLevel::O0, true);
    for path in [
        "tests/fixtures/tier_equiv/derived_generator.pr",
        "tests/fixtures/programs/parity/shadowed_operands.pr",
        "tests/fixtures/tier_equiv/wildcard_params.pr",
        "tests/fixtures/tier_equiv/nested_array_lu.pr",
    ] {
        let case = Path::new(path);
        for (tag, cfg) in [
            ("binders-inlined", &inlined),
            ("binders-uninlined", &uninlined),
            ("binders-o0", &unoptimized),
        ] {
            check_native_parity(case, tag, |full, bin| build_on(full, &roots, bin, cfg)).unwrap();
        }
    }
}

#[test]
fn disabled_erasures_match_interpreter() {
    let floor_count = MIN_ERASURE_CASES;
    if heavy_corpus_delegated() {
        return;
    }
    require_cc();
    let tag = "no-erasures";
    let mut auto_cfg = Config::from_env();
    auto_cfg.update_flags(|flags| flags.compiler_cache = false);
    auto_cfg.update_flags(|flags| flags.quiet = true);
    let forced_cfg = crate::configured(auto_cfg.flags().opt_level, false);
    let base = Path::new(".");
    let roots = default_roots(base);
    // Planning costs two elaborations per case, so selection runs on the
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
        let hard = timed(OracleStep::PlanForced, || {
            effect_plan(&full, &roots, &forced_cfg)
        });
        let moved = match (auto, hard) {
            (Ok(a), Ok(h)) => a != h,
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
    let mut probe_cfg = Config::from_env();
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
        "state-fusion",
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
