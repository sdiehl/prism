//! Runtime witnesses for callable conventions across handler and data boundaries.

use std::fs;
use std::io::Cursor;
use std::path::Path;
use std::process::Command;

use prism::driver::effect_strategy_on;
use prism::{
    build_on, default_roots, interpret_io_on, BackendOpt, Config, EffectStrategy, ObservationTrace,
    OptLevel, Root,
};

use crate::support::{
    check_native_parity, counter_report, interpreted, leak_free, program_stderr, require_cc,
    source, TempDir, ALLOCATED_SUFFIX, ALLOC_STATS, CHECK_LEAKS,
};

const MIXED_CYCLE_CASE: &str = "tests/fixtures/tier_cross/mixed_arity_effect_cycle.pr";
const MIXED_CYCLE_OUTPUT: &str = "15\n";
const DEEP_CYCLE_COUNT: &str = "1000000";
const INTERPRETER_CYCLE_COUNT: &str = "37";
const UNERASED_LOOP_CASES: &[&str] = &[
    "examples/collatz.pr",
    "examples/lexer.pr",
    "tests/cases/run/loop_break.pr",
    "tests/cases/run/while_compound.pr",
];

#[test]
fn pure_closures_can_capture_reified_resumptions() {
    require_cc();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let roots = default_roots(root);
    for (opt, backend) in [
        (OptLevel::O0, BackendOpt::O0),
        (OptLevel::default(), BackendOpt::default()),
    ] {
        let mut cfg = Config::default();
        cfg.update_flags(|flags| {
            flags.compiler_cache = false;
            flags.quiet = true;
            flags.erasures = false;
            flags.opt_level = opt;
            flags.backend_opt = backend;
        });
        let tag = format!("captured-resumption-{opt:?}-{backend:?}");
        for case in UNERASED_LOOP_CASES {
            check_native_parity(&root.join(case), &tag, |source, output| {
                build_on(source, &roots, output, &cfg)
            })
            .unwrap_or_else(|error| panic!("{case}, {tag}: {error}"));
        }
    }
}

/// The literal observations also guard against both compiler paths agreeing
/// on the same wrong answer. Each source is checked by the interpreter first.
const CASES: &[(&str, &str)] = &[
    ("returned_io_thunk", ""),
    ("tuple_callbacks", "985050\n9\n"),
    ("foreign_pair", "3020\n"),
    ("foreign_choice", "3020\n"),
    ("operation_carrier", "25\n"),
    ("mixed_stores", "8\n"),
    ("captured_callback", "true\ntrue\ntrue\ntrue\n"),
    ("reified_stream_consumer", "true\nfalse\n"),
    ("masked_ask", "1001\n1100\n1101\n3\n"),
    ("paired_fold_take", "24\n4\n35\n"),
    ("recursive_mapper_handlers", "7\n3\n3\n"),
    ("stored_resume_consumer", "13\n"),
    ("newtype_callable_instantiations", "7\n8\n"),
    ("reified_alias_foreign_row", "605\n"),
    ("reified_after_handle", "305\n"),
    ("reified_inside_handle", "310\n"),
    ("reified_mixed_instantiations", "317\n"),
    ("reified_separate_handlers", "317\n"),
];

#[test]
fn callable_conventions_preserve_observations_across_handlers_and_data() {
    require_cc();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let roots = default_roots(root);
    for &(case, expected) in CASES {
        let path = root
            .join("tests/fixtures/tier_cross")
            .join(format!("{case}.pr"));
        let full = source(&path);
        assert_eq!(interpreted(&full), expected, "{case}: interpreter witness");
        for (opt, backend) in [
            (OptLevel::O0, BackendOpt::O0),
            (OptLevel::default(), BackendOpt::default()),
        ] {
            for erasures in [true, false] {
                let mut cfg = Config::default();
                cfg.update_flags(|flags| {
                    flags.compiler_cache = false;
                    flags.quiet = true;
                    flags.erasures = erasures;
                    flags.opt_level = opt;
                    flags.backend_opt = backend;
                });
                let tag = format!("callable-{erasures}-{opt:?}-{backend:?}");
                assert_eq!(
                    effect_strategy_on(&full, root, &cfg).unwrap(),
                    EffectStrategy::StateFusion,
                    "{case}, {tag}"
                );
                check_native_parity(&path, &tag, |source, output| {
                    build_on(source, &roots, output, &cfg)
                })
                .unwrap_or_else(|error| panic!("{case}, {tag}: {error}"));
            }
        }
    }
}

#[test]
fn stored_and_returned_callbacks_keep_their_calling_convention() {
    require_cc();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/language/soundness");
    check_state_result(&fixtures.join("stored_callbacks.pr"), "4\n");
    check_state_result(&fixtures.join("returned_mask.pr"), "2\n");
}

#[test]
fn scoped_tail_call_finishes_before_cleanup() {
    require_cc();
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/language/soundness/scoped_tail.pr");
    check_state_result(&path, "use\nclose\n42\n");
}

#[test]
fn scoped_waits_release_once_after_resume_or_cancellation() {
    require_cc();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/language/soundness");
    check_state_result(
        &fixtures.join("scoped_wait.pr"),
        "use\nclose\n42\npark\nresume\nuse\nclose\n42\npark\ncancel\nclose\n0\n",
    );
    check_state_result(
        &fixtures.join("scoped_park.pr"),
        "park\n1\nuse\nclose\n42\npark\nclose\n0\n",
    );
}

#[test]
fn listener_outlives_parked_fiber_and_cancellation_cleanup() {
    require_cc();
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/fixtures/net/scoped_wait.pr");
    check_state_result(
        &path,
        concat!(
            "live\npark\nqueued\nclose\nresume\naccepted\nclose\nlive\nclose\n42\n",
            "live\npark\nlive\ncancel\nclose\n0\n",
        ),
    );
}

#[test]
fn handler_boundaries_preserve_observations() {
    require_cc();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/language/soundness");
    for (case, expected) in [
        ("abort_exit", "3\n7\n11\n"),
        ("buried_row", "10\n7\n"),
        ("masked_island", "203\n"),
        ("mixed_memo", "12\n"),
        ("nested_direct", "23\n"),
        ("optional_reader", "3\n7\n"),
    ] {
        check_state_result(&fixtures.join(format!("{case}.pr")), expected);
    }
}

// Pin the answers independently of the shared mask driver. The fork
// resumes twice, so the second branch must observe the first one's updates.
#[test]
fn masked_reads_preserve_state_across_resumptions() {
    require_cc();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for (case, expected) in [("masked_state", "21\n"), ("masked_resume", "586\n")] {
        let path = root
            .join("tests/fixtures/tier_cross")
            .join(format!("{case}.pr"));
        check_state_result(&path, expected);
    }
}

#[test]
fn a_local_handler_supplies_evidence_when_forcing_its_callback() {
    require_cc();
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/language/handled_tail.pr");
    check_state_result(&path, "43\n[1, 2]\n1\n49\n6\n");
}

// The final read returns its input but installs a different state. Returning
// the accumulator alone would produce 11 instead of 10.
#[test]
fn a_read_that_advances_state_keeps_its_result() {
    require_cc();
    let temp = TempDir::new("effect-convention", "advancing-read");
    let path = temp.join("advancing_read.pr");
    fs::write(
        &path,
        include_str!(
            "../fixtures/programs/effect_convention/a_read_that_advances_state_keeps_its_result.pr"
        ),
    )
    .unwrap();
    check_state_result(&path, "10\n");
}

fn check_state_result(path: &Path, expected: &str) {
    assert_eq!(interpreted(&source(path)), expected, "{}", path.display());
    for (opt, backend) in [
        (OptLevel::O0, BackendOpt::O0),
        (OptLevel::O2, BackendOpt::O2),
    ] {
        check_state_tiers(path, opt, backend);
    }
}

#[test]
fn callback_conventions_survive_unspecialized_calls() {
    require_cc();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for case in [
        "examples/effectful_traverse.pr",
        "examples/proptest.pr",
        "tests/cases/run/stable_ladder.pr",
        "tests/cases/run/wire_laws.pr",
    ] {
        check_state_tiers(&root.join(case), OptLevel::O0, BackendOpt::O0);
    }
}

#[test]
fn bare_operations_can_be_passed_as_callbacks() {
    require_cc();
    let path = Path::new("tests/fixtures/programs/direct_operation.pr");
    for opt in [OptLevel::O0, OptLevel::O2] {
        check_state_tiers(path, opt, BackendOpt::O0);
    }
}

#[test]
fn direct_rewrite_callbacks_keep_the_enclosing_row() {
    require_cc();
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases/run/rewrite_strategies.pr");
    check_state_tiers(&path, OptLevel::default(), BackendOpt::default());
}

#[test]
fn recursive_mappers_preserve_writer_order() {
    require_cc();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/stdlib_fixtures");
    for fixture in ["recursion_laws.pr", "traversal.pr", "scopes.pr"] {
        for opt in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            check_state_tiers(&fixtures.join(fixture), opt, BackendOpt::O0);
        }
    }
}

// Running the checker without its four artifact arguments would exercise
// only its input error path. Pin the verified lowering of the whole checker.
#[test]
fn nested_bootstrap_callbacks_lower_without_fallback() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let base = root.join("packages/tc/src");
    let full = source(&base.join("Bootstrap.pr"));
    for opt in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
        let cfg = crate::configured(opt, true);
        assert_eq!(
            effect_strategy_on(&full, &base, &cfg).unwrap(),
            EffectStrategy::StateFusion,
            "{opt:?}"
        );
    }
}

fn check_state_tiers(path: &Path, opt: OptLevel, backend: BackendOpt) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let roots = default_roots(root);
    for erasures in [true, false] {
        let mut cfg = crate::configured(opt, erasures);
        cfg.update_flags(|flags| {
            flags.opt_level = opt;
            flags.backend_opt = backend;
        });
        let tag = format!("state-{erasures}-{opt:?}");
        check_native_parity(path, &tag, |source, output| {
            build_on(source, &roots, output, &cfg)
        })
        .unwrap();
    }
}

#[test]
fn mixed_arity_effect_cycles_run_in_constant_stack() {
    require_cc();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let roots = default_roots(root);
    let full = source(&root.join(MIXED_CYCLE_CASE));
    assert_eq!(full.matches(DEEP_CYCLE_COUNT).count(), 1);
    // The small traversal checks the literal answer against the interpreter;
    // native executions retain the depth that exposes unbounded stack growth.
    let small = full.replacen(DEEP_CYCLE_COUNT, INTERPRETER_CYCLE_COUNT, 1);
    assert_eq!(interpreted(&small), MIXED_CYCLE_OUTPUT);
    let expected = ObservationTrace::from_process(MIXED_CYCLE_OUTPUT.as_bytes(), b"", 0);
    for (opt, backend) in [
        (OptLevel::O0, BackendOpt::O0),
        (OptLevel::default(), BackendOpt::default()),
    ] {
        for erasures in [true, false] {
            let mut cfg = Config::default();
            cfg.update_flags(|flags| {
                flags.compiler_cache = false;
                flags.quiet = true;
                flags.erasures = erasures;
                flags.opt_level = opt;
                flags.backend_opt = backend;
            });
            let tag = format!("mixed-cycle-{erasures}-{opt:?}-{backend:?}");
            let strategy = EffectStrategy::StateFusion;
            assert_eq!(
                effect_strategy_on(&full, root, &cfg).unwrap(),
                strategy,
                "{tag}: the intended implementation must be exercised"
            );
            let temp = TempDir::new("effect-convention", &tag);
            let binary = temp.join("program");
            build_on(&full, &roots, &binary, &cfg).unwrap_or_else(|error| panic!("{tag}: {error}"));
            let run = Command::new(&binary)
                .env(CHECK_LEAKS, "1")
                .output()
                .unwrap();
            let exit = run
                .status
                .code()
                .unwrap_or_else(|| panic!("{tag}: native process faulted: {}", run.status));
            let stderr = String::from_utf8_lossy(&run.stderr);
            assert_eq!(
                ObservationTrace::from_process(
                    &run.stdout,
                    program_stderr(&stderr).as_bytes(),
                    exit,
                ),
                expected,
                "{tag}: wrong observation trace"
            );
            assert!(leak_free(&stderr), "{tag}: {stderr}");
        }
    }
}

const TRACED_MEMO: &str = "incr_trace";
const TRACE_OUTPUT: &str =
    "  fire: banner\n  fire: total\n  fire: count\ntotal 15 over three players (3 memos)\n";
const SUMMARY_OUTPUT: &str = "total=15  count=3  avg=5\n";
// Snapshot decoding can cost more than recomputing these tiny examples.
// Bound the additional cells by the largest observed delta across levels.
const TRACE_WARM_OVERHEAD: i64 = 1039;
const SUMMARY_WARM_OVERHEAD: i64 = 872;

fn check_memo_run(bin: &Path, dir: &Path, expected: &str, tag: &str) -> i64 {
    let run = Command::new(bin)
        .current_dir(dir)
        .env(CHECK_LEAKS, "1")
        .env(ALLOC_STATS, "1")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success() && leak_free(&stderr),
        "{tag}: {stderr}"
    );
    assert!(program_stderr(&stderr).is_empty(), "{tag}: {stderr}");
    assert_eq!(run.stdout, expected.as_bytes(), "{tag}");
    counter_report(&stderr, ALLOCATED_SUFFIX).unwrap_or_else(|| panic!("{tag}: {stderr}"))
}

fn record_memo_snapshot(full: &str, roots: &[Root], expected: &str) {
    let mut output = Vec::new();
    interpret_io_on(
        full,
        roots,
        &mut output,
        &mut Cursor::new(Vec::new()),
        &Config::default(),
    )
    .unwrap();
    assert_eq!(output, expected.as_bytes());
}

/// Durable examples need a real filesystem, so the ordinary parity corpus
/// skips them. Give each implementation its own snapshot history.
#[test]
fn durable_memos_agree_across_snapshot_states_and_erasure_settings() {
    require_cc();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let roots = default_roots(root);
    for (name, expected, overhead) in [
        (TRACED_MEMO, TRACE_OUTPUT, TRACE_WARM_OVERHEAD),
        ("incr_warm", SUMMARY_OUTPUT, SUMMARY_WARM_OVERHEAD),
    ] {
        let full = source(&root.join(format!("examples/{name}.pr")));
        let snapshot = format!("target/{name}.snap");
        let temp = TempDir::new("durable", name);
        let oracle = temp.join("oracle.snap");
        record_memo_snapshot(
            &full.replace(&snapshot, oracle.to_str().unwrap()),
            &roots,
            expected,
        );
        assert!(oracle.is_file());

        // Change only the recorded output, keeping memo keys, inputs and tag
        // fixed. The unmodified native thunks can never print these markers.
        let seeded = temp.join("seeded.snap");
        let replay = expected.replace("fire:", "seed:");
        if name == TRACED_MEMO {
            let probe = full
                .replace(&snapshot, seeded.to_str().unwrap())
                .replace("fire:", "seed:");
            record_memo_snapshot(&probe, &roots, &replay);
        }

        for opt in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            for erasures in [true, false] {
                let cfg = crate::configured(opt, erasures);
                let dir = temp.join(format!("{erasures}-{opt:?}"));
                fs::create_dir_all(dir.join("target")).unwrap();
                let bin = dir.join("program");
                build_on(&full, &roots, &bin, &cfg).unwrap();
                let snap = dir.join(&snapshot);
                let tag = format!("{name} {erasures} {opt:?}");
                let run = |state: &str, output: &str| {
                    check_memo_run(&bin, &dir, output, &format!("{tag} {state}"))
                };
                let cold = run("cold", expected);
                let saved = fs::read(&snap).unwrap();
                let warm = run("warm", expected);
                assert!(warm - cold <= overhead, "{tag}: {cold} cold, {warm} warm");
                fs::write(&snap, b"corrupt").unwrap();
                assert_eq!(run("corrupt", expected), cold, "{tag}");
                assert_eq!(fs::read(&snap).unwrap(), saved, "{tag}: snapshot repair");
                if name == TRACED_MEMO {
                    fs::copy(&seeded, &snap).unwrap();
                    assert_eq!(run("replay", &replay), warm, "{tag}: replay cost");
                }
            }
        }
    }
}

#[test]
fn reactor_replays_ready_sets_and_unwinds_before_close() {
    require_cc();
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/fixtures/net/reactor.pr");
    check_state_result(
        &path,
        concat!(
            // Two clients connect first. Only worker 1 can release listener 0.
            "close\nclose\nhost\n[2, 3]\nclose\n2\nhost\n[2]\nclose\n1\nclose\nhost\n[1]\nclose\n0\n3\n",
            // Same schedule from frames, with no host polls or active clients.
            "[2, 3]\n2\n[2]\n1\n[1]\n0\n3\n",
            // Prefer the lowest ready index instead.
            "close\nclose\nhost\n[2, 3]\nclose\n1\nclose\nhost\n[1, 3]\nclose\n0\nhost\n[3]\nclose\n2\n3\n",
            // Double cancellation, root return, timeout, then partial acquisition.
            "cleanup\n0\ncleanup\n7\nhost\nclose\nclose\nclose\n0\nclose\npartial\n",
        ),
    );
}

#[test]
fn reactor_wakes_stream_readers_for_data_then_eof() {
    require_cc();
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/fixtures/net/reactor_stream.pr");
    check_state_result(&path, "1\n0\n");
}
