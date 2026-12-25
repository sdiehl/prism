// Performance ratchets that `parity.rs` cannot see. A fusion or reuse regression
// produces byte-identical output and zero leaks, so the parity/leak gate stays
// green while the language's headline optimizations silently fall back to the
// slow path. These tests check the runtime allocation counters instead:
//
//   - clause threading + stream fusion must allocate ZERO free-monad eff-op
//     cells on the fusion corpus (`PRISM_EFFOP_STATS`), and
//   - drop-guided in-place constructor reuse must actually fire at runtime
//     (`PRISM_REUSE_STATS`), the runtime complement to the static IR check in
//     `snapshots.rs`.
//
// Built once per program through the native backend, so they ride the same
// toolchain as the parity gate. A missing C compiler is a hard failure, not a
// silent skip: these ratchets are worthless if they pass without ever building
// natively.

use prism::{BackendOpt, DumpPhase, OptLevel};
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;
use std::{env, fs};

use crate::support::{
    counter_report, leak_free, require_cc, stat_build_counters, TempDir, ALLOCATED_BYTES_SUFFIX,
    ALLOCATED_SUFFIX, ALLOC_STATS, CHECK_LEAKS,
};

const PERF_REIFIED_PREFIX: &str = include_str!("../cases/perf/pure_reified_prefix.pr");
const PERF_FLAT_VAR_WHILE: &str = include_str!("../cases/perf/flat_var_while.pr");
const PERF_FLAT_VAR_FOR: &str = include_str!("../cases/perf/flat_var_for.pr");
const PERF_FLAT_EARLY_RETURN: &str = include_str!("../cases/perf/flat_early_return.pr");
const PERF_PULL_SEQUENCE_MODULE: &str = include_str!("../cases/perf/pull_sequence_module.pr");
const PERF_EACH_UPDATE_REUSE: &str = include_str!("../cases/perf/each_update_reuse.pr");
const PERF_STACK_TAIL_RECURSION: &str = include_str!("../cases/perf/stack_tail_recursion.pr");
const PERF_STACK_VAR_WHILE: &str = include_str!("../cases/perf/stack_var_while.pr");
const PERF_NESTED_LOCAL: &str = include_str!("../cases/perf/nested_local.pr");
const PERF_STACK_LOCAL: &str = include_str!("../cases/perf/stack_local.pr");
const PERF_STACK_VAR_FOR: &str = include_str!("../cases/perf/stack_var_for.pr");
const PERF_STACK_CONTINUE_WHILE: &str = include_str!("../cases/perf/stack_continue_while.pr");
const PERF_STACK_BREAK_WHILE: &str = include_str!("../cases/perf/stack_break_while.pr");
const PERF_STACK_EARLY_RETURN: &str = include_str!("../cases/perf/stack_early_return.pr");
const PERF_PARAM_PASSING_STATE: &str = include_str!("../cases/perf/param_passing_state.pr");
const PERF_DEEP_RESUME: &str = include_str!("../cases/perf/deep_resume.pr");
const PERF_SCHEDULER_YIELD: &str = include_str!("../cases/perf/scheduler_yield.pr");
const PERF_COMP_MAP_FUSED: &str = include_str!("../cases/perf/comp_map_fused.pr");
const PERF_COMP_MAP_GUARDED: &str = include_str!("../cases/perf/comp_map_guarded.pr");
const PERF_WIRE_ENCODE: &str = include_str!("../cases/perf/wire_encode.pr");
const PERF_WIRE_DECODE: &str = include_str!("../cases/perf/wire_decode.pr");
const PERF_BUF_CHUNKS: &str = include_str!("../cases/perf/buf_chunks.pr");
const PERF_BYTES_CODEC: &str = include_str!("../cases/perf/bytes_codec_slope.pr");
const PERF_STR_SLICE_WINDOW: &str = include_str!("../cases/perf/str_slice_window.pr");
const PERF_JSON_ESCAPE_RUNS: &str = include_str!("../cases/perf/json_escape_runs.pr");
const PERF_BYTES_BODY_DECODE: &str = include_str!("../cases/perf/bytes_body_decode.pr");

const N_PLACEHOLDER: &str = "__N__";
const PIPELINE_PLACEHOLDER: &str = "__PIPELINE__";
const RUN_STRATEGY_PLACEHOLDER: &str = "run_strategy";
// Pin these independently of the corpus drift band. Materializing the
// immediately unpacked run_state result would cost one extra cell.
const OPTIC_STATE_CELLS: &[(&str, i64)] = &[
    ("tests/cases/run/optic_lens.pr", 82),
    ("tests/cases/run/path_lit.pr", 44),
];
const DEEP_EFFECT_CASE: &str = "tests/cases/run/deep_effect_recursion.pr";
// Frozen allocation count for the loop without a terminal result pair.
const DEEP_EFFECT_CELLS: i64 = 3;
const DEEP_EFFECT_ITERATIONS: &str = "100000";
const SMALL_EFFECT_ITERATIONS: &str = "100";

#[test]
fn boxed_machine_words_have_a_runtime_allocation_witness() {
    require_cc();
    let source = "fn main() : U64 = to_u64(7)";
    let cells = stat_src(
        &prism::with_prelude(source),
        "boxed-machine-word",
        ALLOC_STATS,
        ALLOCATED_SUFFIX,
    )
    .unwrap();
    assert!(
        cells > 0,
        "machine-word results are fresh cells, not immediates"
    );
    let claimed = source.replace(": U64 =", ": U64 @ noalloc =");
    let error = prism::dump(DumpPhase::Core, &prism::with_prelude(&claimed))
        .expect_err("the runtime allocation must not receive a zero-allocation certificate");
    assert!(error.to_string().contains("allocation"), "{error}");
}

#[test]
fn optic_state_results_skip_the_temporary_pair() {
    require_cc();
    for &(case, expected) in OPTIC_STATE_CELLS {
        let cells = stat(case, ALLOC_STATS, ALLOCATED_SUFFIX).unwrap();
        assert_eq!(cells, expected, "{case} default lowering");
    }
}

#[test]
fn state_result_pairs_do_not_allocate_per_iteration() {
    require_cc();
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(DEEP_EFFECT_CASE);
    let source = fs::read_to_string(path).unwrap();
    assert_eq!(source.matches(DEEP_EFFECT_ITERATIONS).count(), 1);
    let small = source.replacen(DEEP_EFFECT_ITERATIONS, SMALL_EFFECT_ITERATIONS, 1);
    let small_cells = stat_src(
        &prism::with_prelude(&small),
        "state-result-pairs-small",
        ALLOC_STATS,
        ALLOCATED_SUFFIX,
    )
    .unwrap();
    let large_cells = stat(DEEP_EFFECT_CASE, ALLOC_STATS, ALLOCATED_SUFFIX).unwrap();
    assert_eq!(
        large_cells, DEEP_EFFECT_CELLS,
        "the terminal read returns the state itself"
    );
    assert_eq!(
        large_cells, small_cells,
        "temporary state/result pairs must not allocate on each loop iteration"
    );
}

fn instantiate(template: &str, replacements: &[(&str, String)]) -> String {
    replacements
        .iter()
        .fold(template.to_string(), |src, (needle, value)| {
            src.replace(needle, value)
        })
}

fn perf_src(template: &str, replacements: &[(&str, String)]) -> String {
    prism::with_prelude(&instantiate(template, replacements))
}

fn perf_src_n(template: &str, n: i64) -> String {
    perf_src(template, &[(N_PLACEHOLDER, n.to_string())])
}

// Build `case` natively, run it with `stat_env=1`, and return the integer the
// runtime reports on the stderr line ending in `suffix` (`prism: N <suffix>`).
fn stat(case: &str, stat_env: &str, suffix: &str) -> Result<i64, String> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(case);
    let src = fs::read_to_string(&path).map_err(|e| format!("{case}: {e}"))?;
    stat_src(&prism::with_prelude(&src), case, stat_env, suffix)
}

// Like `stat`, but builds from a source string already carrying the prelude, so a
// test can generate sized program variants. `tag` only names the temp binary.
fn stat_src(full: &str, tag: &str, stat_env: &str, suffix: &str) -> Result<i64, String> {
    stat_build(full, tag, stat_env, suffix, |src, bin| {
        prism::build(src, bin)
    })
}

// Like `stat_src`, but at -O2, where stream fusion is default-on and the pull
// Sequence guard requires zero allocation.
fn stat_src_o2(full: &str, tag: &str, stat_env: &str, suffix: &str) -> Result<i64, String> {
    stat_build(full, tag, stat_env, suffix, |src, bin| {
        let mut cfg = prism::Config::from_env();
        cfg.update_flags(|flags| flags.opt_level = prism::OptLevel::O2);
        prism::build_on(src, &prism::default_roots(Path::new(".")), bin, &cfg)
    })
}

fn stat_build(
    full: &str,
    tag: &str,
    stat_env: &str,
    suffix: &str,
    build: impl Fn(&str, &Path) -> Result<(), prism::error::Error>,
) -> Result<i64, String> {
    stat_build_many(full, tag, stat_env, &[suffix], build).map(|v| v[0])
}

// Every counter a stats run reports is on the same stderr, so a family of them
// costs one build and one run, not one per counter. The build/run/read path
// itself is the shared `stat_build_counters` in `support`.
fn stat_build_many(
    full: &str,
    tag: &str,
    stat_env: &str,
    suffixes: &[&str],
    build: impl Fn(&str, &Path) -> Result<(), prism::error::Error>,
) -> Result<Vec<i64>, String> {
    stat_build_counters(full, tag, &[stat_env], suffixes, build)
}

#[test]
fn pure_prefix_of_a_reified_loop_allocates_no_per_step_closures() {
    require_cc();
    let measure = |steps| {
        stat_build_many(
            &perf_src_n(PERF_REIFIED_PREFIX, steps),
            "pure reified prefix",
            "PRISM_EFFOP_STATS",
            &["closures allocated", "continuation leaves allocated"],
            prism::build,
        )
        .unwrap()
    };
    let small = measure(10);
    let large = measure(1_000);
    assert!(matches!(small.as_slice(), [_, leaves] if *leaves > 0));
    assert_eq!(small, large, "only the final operation may suspend");
}

#[test]
fn effect_profile_accounts_for_multishot_envelopes() {
    require_cc();
    let full = prism::with_prelude(include_str!("../cases/run/local_mono_multishot.pr"));
    let plan = prism::dump(DumpPhase::EffectPlan, &full).unwrap();
    let id = plan
        .lines()
        .find_map(|line| line.strip_prefix("op ")?.strip_suffix(" peek"))
        .expect("peek operation id");
    let counts = stat_build_many(
        &full,
        "multishot profile",
        "PRISM_EFFOP_STATS",
        &[
            "eff ops allocated",
            &format!("op envelopes id={id}"),
            "dynamic op envelopes",
            "closures allocated",
            "continuation leaves allocated",
        ],
        prism::build,
    )
    .unwrap();
    let [total, peek, dynamic, closures, leaves] = counts[..] else {
        unreachable!()
    };
    assert_eq!(total, peek + dynamic);
    assert!(peek > 0 && closures > 0 && leaves > 0, "{counts:?}");
}

// The fusion corpus: each program drives a different path to the zero-allocation
// guarantee (clause threading under one and two handlers, open re-emit inlining,
// first-class stream fusion, fold-consumer state threading, get-style multi-op
// `State`, and the full stake + mixed-mode showcase). Every one must allocate no
// `EOp` cells.
const FUSION_PROGRAMS: &[&str] = &[
    "tests/cases/run/effop_tax.pr",
    "tests/cases/run/eff_two_handlers.pr",
    "tests/cases/run/eff_fuse.pr",
    "examples/fixtures/compiler/stream_fuse.pr",
    "examples/fixtures/compiler/stream_fold.pr",
    "examples/streams.pr",
    "examples/eff_state.pr",
];

#[test]
fn effop_fast_path_allocates_nothing() {
    require_cc();
    let mut fails = Vec::new();
    for &prog in FUSION_PROGRAMS {
        match stat(prog, "PRISM_EFFOP_STATS", "eff ops allocated") {
            Ok(0) => {}
            Ok(n) => fails.push(format!(
                "{prog}: {n} eff ops allocated; the threading/fusion fast path regressed (want 0)"
            )),
            Err(e) => fails.push(e),
        }
    }
    assert!(
        fails.is_empty(),
        "{} of {} fusion programs regressed:\n{}",
        fails.len(),
        FUSION_PROGRAMS.len(),
        fails.join("\n")
    );
}

// A guard-free comprehension `[ head for x in s ]` lowers to a fusing stream map
// (`scollect(smap(s, \x -> head))`), not to `scollect` over a first-class
// effectful for-consumer thunk. The map fuses with the collecting fold, so the
// pipeline reifies no free-monad eff-op cells: the whole comprehension runs as a
#[test]
fn guard_free_comprehension_fuses() {
    require_cc();
    let n = 4000_i64;
    let fused = stat_src(
        &perf_src_n(PERF_COMP_MAP_FUSED, n),
        "comp map fused",
        "PRISM_EFFOP_STATS",
        "eff ops allocated",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(
        fused, 0,
        r"a guard-free comprehension allocated {fused} eff-op cell(s); want 0. The fusing `scollect(smap(..))` lowering regressed to the free-monad for-consumer thunk."
    );
    let guarded = stat_src(
        &perf_src_n(PERF_COMP_MAP_GUARDED, n),
        "comp map guarded",
        "PRISM_EFFOP_STATS",
        "eff ops allocated",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(
        guarded, 0,
        "guarded comprehension allocated operation cells"
    );
}

#[test]
fn stored_callbacks_keep_pipeline_fused() {
    require_cc();
    let count = |case| stat(case, "PRISM_EFFOP_STATS", "eff ops allocated");
    let escape = count("tests/cases/run/local_mono_escape.pr").unwrap_or_else(|e| panic!("{e}"));
    let combined =
        count("tests/cases/run/local_mono_combined.pr").unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(escape, 0, "stored Log callbacks should thread directly");
    assert_eq!(
        combined,
        escape,
        r"adding a fused stream pipeline allocated {} extra eff-op cell(s); local monadification regressed and the unrelated pipeline left the fused path",
        combined - escape
    );
}

// Asymptotic allocation gate. An optimization that fires makes a program's heap
// allocation independent of its iteration count. We run each "flat-class" program
// (one whose useful work is O(n) but whose allocation should be O(1)) at two
// sizes and assert the eff-op allocation does not grow with n. This catches any
// program that silently reifies into the free monad instead of running as a loop,
// regardless of whether it was ever named in an allowlist: the failure shows up
// as growth, which a tiny fixed input would hide behind a small constant. (This
// is exactly the blind spot that let `var` loops ship allocating ~6 cells per
// iteration and overflowing the stack.)
#[test]
fn allocation_is_flat_for_constant_space_programs() {
    require_cc();
    // Each program must allocate O(1) eff-op cells regardless of `{N}`.
    let flat: &[(&str, &str)] = &[
        ("var while-loop accumulator", PERF_FLAT_VAR_WHILE),
        ("var for-loop accumulator", PERF_FLAT_VAR_FOR),
        (
            // Early `return` out of a loop: the return-aware driver builds an
            // SMore(ctl) cell per iteration, which the FBIP reuse pass recycles in
            // place, so allocation stays flat and never reifies into the free monad.
            "early-return loop",
            PERF_FLAT_EARLY_RETURN,
        ),
    ];
    let (small, big) = (1000_i64, 10_000_i64);
    let mut fails = Vec::new();
    for (name, tmpl) in flat {
        let mk = |n: i64| perf_src_n(tmpl, n);
        let lo = stat_src(&mk(small), name, "PRISM_EFFOP_STATS", "eff ops allocated");
        let hi = stat_src(&mk(big), name, "PRISM_EFFOP_STATS", "eff ops allocated");
        match (lo, hi) {
            (Ok(lo), Ok(hi)) => {
                // Flat means allocation does not grow with n; allow a tiny constant slack.
                if hi > lo + 16 {
                    let per_iter = (hi - lo) / (big - small);
                    fails.push(format!(
                        r"{name}: allocation scales with n ({lo} cells at n={small}, {hi} at n={big}; ~{per_iter} eff-op cells/iteration). The optimization is not firing: this reifies into the free monad instead of an O(1) loop."
                    ));
                }
            }
            (Err(e), _) | (_, Err(e)) => fails.push(e),
        }
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

// THE SEQUENCE FUSION GUARD. Drives `lib/std/Sequence.pr` through
// `import Sequence as Seq` and checks each pipeline's per-element allocation
// slope at zero. The stream-fusion pass (default-on at -O2)
// collapses the whole pipeline into a `%fuse$` join loop and the dead upstream
// combinator chain is eliminated, so these pipelines materialize no
// intermediates. A nonzero slope means fusion stopped at the import boundary.
const PULL_MODULE_BASELINE: &[(&str, &str, i64)] = &[
    ("range|sum", "Seq.sum(Seq.range(1, {HI}))", 0),
    (
        "range|map|sum",
        "Seq.sum(Seq.map(Seq.range(1, {HI}), \\(x) -> x * 2))",
        0,
    ),
    (
        "range|map|filter|sum",
        "Seq.sum(Seq.filter(Seq.map(Seq.range(1, {HI}), \\(x) -> x * 2), \\(x) -> x > 5))",
        0,
    ),
];

#[test]
fn pull_sequence_module_allocation_baseline() {
    require_cc();
    let (small, big) = (1000_i64, 10_000_i64);
    let mut fails = Vec::new();
    for (name, tmpl, slope) in PULL_MODULE_BASELINE {
        let mk = |n: i64| {
            perf_src(
                PERF_PULL_SEQUENCE_MODULE,
                &[(
                    PIPELINE_PLACEHOLDER,
                    tmpl.replace("{HI}", &(n + 1).to_string()),
                )],
            )
        };
        // Stream fusion is default-on at -O2, so measure the zero-allocation
        // guarantee there. A plain -O1 build runs this pipeline unfused.
        let lo = stat_src_o2(&mk(small), name, "PRISM_ALLOC_STATS", "cells allocated");
        let hi = stat_src_o2(&mk(big), name, "PRISM_ALLOC_STATS", "cells allocated");
        match (lo, hi) {
            (Ok(lo), Ok(hi)) => {
                let per = (hi - lo) / (big - small);
                if per != *slope {
                    fails.push(format!(
                        r"{name}: {per} cells/element through `import Sequence` (baseline {slope}; {lo} at n={small}, {hi} at n={big}). If cross-module stream fusion lowered this, ratchet the baseline down; otherwise a library combinator regressed."
                    ));
                }
            }
            (Err(e), _) | (_, Err(e)) => fails.push(e),
        }
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

// ---------------------------------------------------------------------------
// Wired-nullable layout ratchet. On the native tiers `Null` is the null word
// and `This(v)` is its element word, so the nullables in an N-element list
// allocate nothing: the list costs exactly its N `Cons` cells. Parity cannot
// see a silent regression to a tagged wrapper cell (the layouts are
// observationally identical); this counter can, reading 2 cells/element.

const PERF_OR_NULL_LIST: &str = include_str!("../cases/perf/or_null_list.pr");

#[test]
fn or_null_values_allocate_no_cells() {
    require_cc();
    let (small, big) = (1_000_i64, 10_000_i64);
    let lo = stat_src_o2(
        &perf_src_n(PERF_OR_NULL_LIST, small),
        "or_null_list_lo",
        "PRISM_ALLOC_STATS",
        ALLOCATED_SUFFIX,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let hi = stat_src_o2(
        &perf_src_n(PERF_OR_NULL_LIST, big),
        "or_null_list_hi",
        "PRISM_ALLOC_STATS",
        ALLOCATED_SUFFIX,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let per = (hi - lo) / (big - small);
    assert_eq!(
        per, 1,
        "a list of nullables allocates {per} cells/element ({lo} at n={small}, {hi} at \
         n={big}; baseline 1, the `Cons` cell alone); the wired nullable's cell-free \
         layout regressed to a wrapper allocation"
    );
}

// ---------------------------------------------------------------------------
// Region-allocation ratchets. A `with_arena` scope routes every eligible
// constructor through the region's bump pointer, so the cells never touch
// `prism_alloc` and the whole region is reclaimed at the handler's return.
// Parity and the leak balance cannot see a silent fallback to per-cell malloc
// (the delegating path is observationally identical); these counters can.

const PERF_ARENA_REGION_FILL: &str = include_str!("../cases/perf/arena_region_fill.pr");
const PERF_ARENA_REGION_LOOP: &str = include_str!("../cases/perf/arena_region_loop.pr");
const PERF_ARENA_PROMOTE_NONE: &str = include_str!("../cases/perf/arena_promote_none.pr");
const PERF_ARENA_PROMOTE_LINEAR: &str = include_str!("../cases/perf/arena_promote_linear.pr");
const PERF_ARENA_PROMOTE_SHARED: &str = include_str!("../cases/perf/arena_promote_shared.pr");
const PERF_ARENA_PROMOTE_ORDINARY: &str = include_str!("../cases/perf/arena_promote_ordinary.pr");

#[test]
fn arena_shared_builder_only_allocates_for_the_ordinary_call() {
    require_cc();
    let src = prism::with_prelude(include_str!("../cases/perf/arena_shared_builder.pr"));
    let count = stat_src_o2(&src, "arena_shared_builder", ALLOC_STATS, ALLOCATED_SUFFIX).unwrap();
    // Ten ordinary cons cells plus a small constant for the activation.
    assert!((10..=20).contains(&count), "{count} heap cells");
}

#[test]
fn arena_scratch_and_abandonment_balance_regions() {
    require_cc();
    for (tag, program, expected) in [
        (
            "stencil",
            include_str!("../cases/perf/arena_stencil.pr"),
            [8, 8, 8],
        ),
        (
            "throw",
            include_str!("../fixtures/tier_cross/arena_throw.pr"),
            [2, 2, 1],
        ),
        (
            "resume",
            include_str!("../fixtures/tier_cross/arena_resume.pr"),
            [0, 0, 0],
        ),
    ] {
        let stats = stat_build_many(
            &prism::with_prelude(program),
            tag,
            PROMOTE_STATS,
            &["regions entered", "regions exited", "scratch buffers"],
            |src, bin| {
                let cfg = crate::configured(prism::OptLevel::O2, true);
                prism::build_on(src, &prism::default_roots(Path::new(".")), bin, &cfg)
            },
        )
        .unwrap();
        assert_eq!(stats, expected, "{tag}");
    }
}

// Growing the list built under one `with_arena` activation must not grow the
// runtime allocation count at all. Every `Cons` comes from the region; only the
// scalar sum escapes.
#[test]
fn arena_region_fill_allocates_zero_cells_per_element() {
    require_cc();
    let (small, big) = (500_i64, 5_000_i64);
    let lo = stat_src_o2(
        &perf_src_n(PERF_ARENA_REGION_FILL, small),
        "arena_region_fill_lo",
        "PRISM_ALLOC_STATS",
        ALLOCATED_SUFFIX,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let hi = stat_src_o2(
        &perf_src_n(PERF_ARENA_REGION_FILL, big),
        "arena_region_fill_hi",
        "PRISM_ALLOC_STATS",
        ALLOCATED_SUFFIX,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let per = (hi - lo) / (big - small);
    assert_eq!(
        per, 0,
        "arena fill allocates {per} cells/element through prism_alloc ({lo} at n={small}, {hi} \
         at n={big}); constructors under `with_arena` regressed off the region path"
    );
}

// Region activations in a loop: the 65 per-iteration constructor cells come
// from the region, leaving exactly the two loop-invariant evidence closures of
// the handler activation itself. Ratcheted so the region path cannot silently
// regress to per-cell malloc (a fallback reads ~66 here). The two remaining
// allocations are captureless evidence closures; hoisting them would reduce the
// baseline to zero.
#[test]
fn arena_region_loop_allocates_only_activation_constants() {
    require_cc();
    let (small, big) = (50_i64, 500_i64);
    let lo = stat_src_o2(
        &perf_src_n(PERF_ARENA_REGION_LOOP, small),
        "arena_region_loop_lo",
        "PRISM_ALLOC_STATS",
        ALLOCATED_SUFFIX,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let hi = stat_src_o2(
        &perf_src_n(PERF_ARENA_REGION_LOOP, big),
        "arena_region_loop_hi",
        "PRISM_ALLOC_STATS",
        ALLOCATED_SUFFIX,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let per = (hi - lo) / (big - small);
    assert!(
        per <= 2,
        "arena activation loop allocates {per} cells/iteration through prism_alloc ({lo} at \
         n={small}, {hi} at n={big}; baseline 2, the activation's evidence closures); the \
         region path regressed"
    );
}

// ---------------------------------------------------------------------------
// The promotion oracle. Escaping a `with_arena` scope deep-copies every
// arena-owned cell the result reaches, and what that costs is invisible to every
// other gate in the tree: output parity, the leak balance, and the region
// ratchets above all stay green whether the walk copies a shared sub-DAG once or
// once per path that reaches it, because both produce the identical value and
// neither leaks. `PRISM_PROMOTE_STATS` reports the walk's own size and shape, and
// the three fixtures below pin it at nothing escaping, at an unshared spine, and
// at a shared DAG where the two behaviors differ exponentially.
//
// The counters are exact counts, not timings, which is what lets these read as
// equalities against a stated baseline rather than as thresholds. A timing gate
// would owe a distribution over repeated samples to be worth anything, because a
// single favorable run proves nothing; a count of cells copied is the same
// integer on every run of a deterministic program, so one sample is the whole
// distribution and a regression cannot hide in variance.
//
// These are anti-vacuous by construction: with the promotion walk's forwarding
// disabled, `arena_promotion_copies_a_shared_cell_once` reads roughly 2^N rather
// than N (measured 4.3 GB and 4.18 s at depth 26 against 1.4 MB and 0.00 s),
// `arena_promotion_of_an_unshared_list_is_one_copy_per_cell` is unaffected
// because that fixture has no sharing to lose, and
// `arena_promotion_does_nothing_when_nothing_escapes` is unaffected because the
// walk never runs. So the shared fixture is the one carrying the claim and it
// has been shown to fail without the behavior it asserts.

const PROMOTE_STATS: &str = "PRISM_PROMOTE_STATS";
const WALKS_SKIPPED: &str = "promotion walks skipped";

// Counters from one promotion-instrumented run.
struct PromoteStats {
    skipped: i64,
    copied: i64,
    shared: i64,
    nodes: i64,
    edges: i64,
}

impl PromoteStats {
    // Ordered as the fields above; the runtime prints one `prism: <n> <suffix>`
    // line per counter.
    const SUFFIXES: [&'static str; 5] = [
        "cells promoted",
        "promotion copies shared",
        "promotion nodes visited",
        "promotion edges visited",
        WALKS_SKIPPED,
    ];

    fn measure(template: &str, tag: &str, n: i64) -> Self {
        let v = stat_build_many(
            &perf_src_n(template, n),
            tag,
            PROMOTE_STATS,
            &Self::SUFFIXES,
            |src, bin| {
                let mut cfg = prism::Config::from_env();
                cfg.update_flags(|flags| flags.opt_level = prism::OptLevel::O2);
                prism::build_on(src, &prism::default_roots(Path::new(".")), bin, &cfg)
            },
        )
        .unwrap_or_else(|e| panic!("{e}"));
        Self {
            copied: v[0],
            shared: v[1],
            nodes: v[2],
            edges: v[3],
            skipped: v[4],
        }
    }
}

// Nothing reachable from the result is arena-owned, so the walk never runs. A
// promotion that fires here is deep-copying a region the scope was entitled to
// drop wholesale.
#[test]
fn arena_promotion_does_nothing_when_nothing_escapes() {
    require_cc();
    let n = 500;
    let s = PromoteStats::measure(PERF_ARENA_PROMOTE_NONE, "arena_promote_none", n);
    assert_eq!(s.skipped, 1);
    assert_eq!(
        (s.copied, s.shared, s.nodes, s.edges),
        (0, 0, 0, 0),
        "a scope returning a scalar promoted {} cells over {} nodes and {} edges ({} shared) \
         with a {n}-element region; nothing reachable from the result is arena-owned, so the \
         promotion walk should not have run at all",
        s.copied,
        s.nodes,
        s.edges,
        s.shared
    );
}

// A scoped callback may consume an arena cell. The summary must still
// prove that its returned value is independent of the region.
#[test]
fn arena_noescape_callback_returns_a_clean_scalar() {
    require_cc();
    let src = prism::with_prelude(include_str!("../cases/perf/arena_noescape.pr"));
    let facts = prism::dump(DumpPhase::OptimizerFacts, &src).unwrap();
    let report: serde_json::Value = serde_json::from_str(&facts).unwrap();
    assert_eq!(report["arena"]["walks_elided"], 1);
    let skipped = stat_src_o2(&src, "arena_callback", PROMOTE_STATS, WALKS_SKIPPED).unwrap();
    assert_eq!(skipped, 1);
}

// An unshared spine: every cell is reached by exactly one path, so each of the
// three walk measures is one per element and no edge ever finds an existing copy
// to reuse. This is what promotion costs with no sharing to preserve, and it is
// what the shared case is compared against.
#[test]
fn arena_promotion_of_an_unshared_list_is_one_copy_per_cell() {
    let (small, big) = (500_i64, 5_000_i64);
    require_cc();
    let lo = PromoteStats::measure(PERF_ARENA_PROMOTE_LINEAR, "arena_promote_linear_lo", small);
    assert_eq!(lo.skipped, 0);
    let hi = PromoteStats::measure(PERF_ARENA_PROMOTE_LINEAR, "arena_promote_linear_hi", big);
    let span = big - small;
    let (copied, nodes, edges) = (
        (hi.copied - lo.copied) / span,
        (hi.nodes - lo.nodes) / span,
        (hi.edges - lo.edges) / span,
    );
    assert_eq!(
        (copied, nodes, hi.shared),
        (1, 1, 0),
        "promoting an unshared {big}-element list copied {copied} cells and entered {nodes} \
         nodes per element with {} shared reuses (baseline 1, 1, and 0: one copy and one visit \
         per cell, and nothing to share); {edges} edges/element",
        hi.shared
    );
    assert!(
        edges <= 2,
        "promoting an unshared list examined {edges} edges/element ({} at n={small}, {} at \
         n={big}); a `Cons` has two fields, so the walk is revisiting cells",
        lo.edges,
        hi.edges
    );
}

// A shared DAG: each level's two fields point at the same child, so N region
// cells span 2^N root-to-leaf paths. Copying once per cell costs N and copying
// once per path costs 2^N, and the two produce the identical value, so the
// counters are the only thing that can tell them apart. `shared` rising with
// depth is the positive evidence: it counts edges that reused an existing copy,
// which is region sharing surviving into the promoted result.
#[test]
fn arena_promotion_copies_a_shared_cell_once() {
    require_cc();
    let (small, big) = (12_i64, 22_i64);
    let lo = PromoteStats::measure(PERF_ARENA_PROMOTE_SHARED, "arena_promote_shared_lo", small);
    let hi = PromoteStats::measure(PERF_ARENA_PROMOTE_SHARED, "arena_promote_shared_hi", big);
    let span = big - small;
    let (copied, nodes, shared) = (
        (hi.copied - lo.copied) / span,
        (hi.nodes - lo.nodes) / span,
        (hi.shared - lo.shared) / span,
    );
    assert!(
        copied <= 2 && nodes <= 2,
        "promoting a shared DAG out of `with_arena` copied {copied} cells and entered {nodes} \
         nodes per sharing level ({} and {} at depth {small}, {} and {} at depth {big}; \
         baseline 1 each, the single new cell each level adds); the promotion walk is \
         descending into a shared sub-DAG once per path reaching it rather than once per cell",
        lo.copied,
        lo.nodes,
        hi.copied,
        hi.nodes
    );
    assert_eq!(
        shared, 1,
        "promoting a shared DAG reused an existing copy on {shared} edges per sharing level \
         ({} at depth {small}, {} at depth {big}; baseline 1, the second field of each level \
         pointing at the child the first field already promoted); region sharing is not \
         surviving promotion",
        lo.shared, hi.shared
    );
}

// Promotion must visit a shared ordinary spine once per cell, not once per path.
// The visit counters distinguish the linear and exponential traversals.
#[test]
fn arena_promotion_descends_a_shared_ordinary_spine_once() {
    require_cc();
    let (small, big) = (12_i64, 22_i64);
    let lo = PromoteStats::measure(
        PERF_ARENA_PROMOTE_ORDINARY,
        "arena_promote_ordinary_lo",
        small,
    );
    let hi = PromoteStats::measure(
        PERF_ARENA_PROMOTE_ORDINARY,
        "arena_promote_ordinary_hi",
        big,
    );
    let span = big - small;
    let (nodes, edges) = ((hi.nodes - lo.nodes) / span, (hi.edges - lo.edges) / span);
    assert!(
        nodes <= 2 && edges <= 4,
        "promoting a `Wrap` over a shared ordinary spine entered {nodes} nodes and examined \
         {edges} edges per spine level ({} and {} at depth {small}, {} and {} at depth {big}); \
         the descent is re-walking the shared spine once per path reaching it rather than once \
         per cell",
        lo.nodes,
        lo.edges,
        hi.nodes,
        hi.edges
    );
    assert_eq!(
        (hi.copied, hi.shared),
        (1, 0),
        "promoting the ordinary spine copied {} cells and reused {} shared edges (expected the \
         lone arena `Wrap` copied once, nothing shared: the spine is ordinary, so no region cell \
         is duplicated or reused)",
        hi.copied,
        hi.shared
    );
}

// ---------------------------------------------------------------------------
// Wire/Bytes allocation ratchets. The serialization codec threads one growable
// buffer through a linear builder fold (`buf_push`/`buf_append`) instead of a
// right-nested `wire_cat` (a fresh buffer per element), and decode advances a read
// cursor instead of re-slicing. A revert to either turns a pass quadratic (bytes
// copied) or grows its per-element cell count, both silent to parity. These check the
// -O2 behavior: the incremental byte builder extends in place, the hex
// codec is flat, and Wire encode/decode stay linear, never quadratic.

// Cells the program allocates at -O2 for input size `n`, or a panic naming the
// build/run failure. The shared measurement for the ratchets below.
fn alloc_cells_o2(template: &str, tag: &str, n: i64) -> i64 {
    stat_src_o2(
        &perf_src_n(template, n),
        tag,
        "PRISM_ALLOC_STATS",
        ALLOCATED_SUFFIX,
    )
    .unwrap_or_else(|e| panic!("{e}"))
}

// A linear pass over 4x the input allocates ~4x the cells (measured ~4.05x); a
// quadratic one (a re-scan of the accumulated body, or a per-byte re-slice on
// decode) allocates ~16x. This bound sits between, so a linear pass passes with the
// constant-factor slack the generic codec carries while a quadratic blowup fails.
const LINEAR_ALLOC_RATIO_BOUND: i64 = 6;

const PERF_STRING_BUILDER: &str = include_str!("../cases/perf/string_builder.pr");
const BUILDER_WRITES: i64 = 1_000;
const BUILDER_WRITES_LARGE: i64 = 4 * BUILDER_WRITES;

// Count bytes, since copying a growing prefix still allocates only one cell per write.
#[test]
fn string_builder_allocation_is_linear() {
    assert_linear_text(PERF_STRING_BUILDER, "builder_small", "builder_large");
}

#[test]
fn json_array_allocation_is_linear() {
    assert_linear_text(
        include_str!("../cases/perf/json_array.pr"),
        "json_small",
        "json_large",
    );
}

fn assert_linear_text(source: &str, small: &str, large: &str) {
    require_cc();
    let bytes = |n, tag| {
        stat_src_o2(
            &perf_src_n(source, n),
            tag,
            ALLOC_STATS,
            ALLOCATED_BYTES_SUFFIX,
        )
        .unwrap()
    };
    let lo = bytes(BUILDER_WRITES, small);
    let hi = bytes(BUILDER_WRITES_LARGE, large);
    assert!(
        lo > 0 && hi < LINEAR_ALLOC_RATIO_BOUND * lo,
        "{small} allocated {lo} then {hi} bytes for 4x input"
    );
}

// Encoding a list of derived records to `Bytes` is a linear pass: the derived
// per-field encoder and the container fold both accumulate into one growable buffer
// through `buf_append`, so cell count grows in proportion to the element count. The
// ratio bound fails a quadratic regression (a right-nested container concatenation
// that re-copies the accumulated body per element).
#[test]
fn wire_encode_allocation_is_linear() {
    require_cc();
    let (small, big) = (1000_i64, 4000_i64);
    let (lo, hi) = (
        alloc_cells_o2(PERF_WIRE_ENCODE, "wire encode", small),
        alloc_cells_o2(PERF_WIRE_ENCODE, "wire encode", big),
    );
    assert!(
        lo > 0 && hi < LINEAR_ALLOC_RATIO_BOUND * lo,
        r"wire encode allocation is super-linear: {lo} cells at n={small}, {hi} at n={big} (>= {LINEAR_ALLOC_RATIO_BOUND}x growth for 4x input); the buffer-builder fold regressed to a quadratic encode"
    );
}

// Decoding the same container is a linear pass: `wire_uncons` advances the read
// cursor with an O(1) offset bump and no slice, so materializing the result grows
// with the element count. A regression to slicing the remaining bytes per peel is
// quadratic; the ratio bound catches it.
#[test]
fn wire_decode_allocation_is_linear() {
    require_cc();
    let (small, big) = (1000_i64, 4000_i64);
    let (lo, hi) = (
        alloc_cells_o2(PERF_WIRE_DECODE, "wire decode", small),
        alloc_cells_o2(PERF_WIRE_DECODE, "wire decode", big),
    );
    assert!(
        lo > 0 && hi < LINEAR_ALLOC_RATIO_BOUND * lo,
        r"wire decode allocation is super-linear: {lo} cells at n={small}, {hi} at n={big} (>= {LINEAR_ALLOC_RATIO_BOUND}x growth for 4x input); the cursor decode regressed to a per-byte re-slice"
    );
}

// Threading one uniquely-owned `Bytes` through `bytes_push` extends the underlying
// buffer in place (FBIP), the amortized-doubling growth allocating O(log n)
// buffers; the only per-element allocation is the `Bytes(buf, off)` wrapper the
// push returns, a flat slope of one cell per element. A copy-on-shared regression
// (the buffer losing unique ownership and being copied every push) adds a second
// cell per element and this slope doubles.
#[test]
fn bytes_push_builder_extends_in_place() {
    require_cc();
    let (small, big) = (1000_i64, 10_000_i64);
    let (lo, hi) = (
        alloc_cells_o2(PERF_BUF_CHUNKS, "buf chunks", small),
        alloc_cells_o2(PERF_BUF_CHUNKS, "buf chunks", big),
    );
    // At most the one wrapper cell per element; a small constant slack absorbs the
    // handful of buffer doublings.
    assert!(
        hi <= lo + (big - small) + 64,
        r"bytes_push allocated ~{} cells per element ({lo} at n={small}, {hi} at n={big}); more than the one wrapper cell means the buffer is copied per push and FBIP reuse broke",
        (hi - lo) / (big - small)
    );
}

// Hex encode then decode over a single-allocation input (`buf_new`) is flat: both
// directions accumulate into one buffer builder and emit their result in a single
// `string_of_buf`/`bytes_of_buf`, so allocation is independent of length. A revert
// to per-character string concatenation would allocate one cell per element.
#[test]
fn bytes_codec_allocation_is_flat() {
    require_cc();
    let (small, big) = (1000_i64, 10_000_i64);
    let (lo, hi) = (
        alloc_cells_o2(PERF_BYTES_CODEC, "bytes codec", small),
        alloc_cells_o2(PERF_BYTES_CODEC, "bytes codec", big),
    );
    // Flat: allocation does not grow with length. A small constant slack absorbs
    // the codec's few buffer doublings.
    assert!(
        hi <= lo + 64,
        r"hex codec allocation scales with length: {lo} cells at n={small}, {hi} at n={big}; the builder regressed to per-character concatenation"
    );
}

// Bytes the program allocates at -O2 for input size `n`. Cells and bytes are not
// the same measurement: a string holds its payload inline, so a copy and a window
// onto someone else's bytes are both exactly one cell, and only the byte total
// separates them.
fn alloc_bytes_o2(template: &str, tag: &str, n: i64) -> i64 {
    stat_src_o2(
        &perf_src_n(template, n),
        tag,
        ALLOC_STATS,
        ALLOCATED_BYTES_SUFFIX,
    )
    .unwrap_or_else(|e| panic!("{e}"))
}

// A bignum can never equal a tagged integer. Sending this comparison to
// the general comparator boxes the literal once per iteration. Temporary
// bignums count towards allocated bytes even when the cell count stays flat.
const MIXED_INT_EQUALITY: &str =
    include_str!("../fixtures/programs/unformatted/perf_gate/mixed_int_equality.pr");

#[test]
fn equality_with_a_small_literal_never_boxes_it_per_iteration() {
    require_cc();
    let short = alloc_bytes_o2(MIXED_INT_EQUALITY, "mixed_int_short", 10);
    let long = alloc_bytes_o2(MIXED_INT_EQUALITY, "mixed_int_long", 1000);
    assert_eq!(short, long, "integer equality allocated per iteration");
}

// Slicing a string is a window onto it, not a copy: the result holds a reference
// to the parent and reads through it, so a slice costs the same on three bytes as
// on three megabytes. The probe takes 200 long windows onto one N-byte string, so
// a copying slice would materialize the sum of their lengths (the number the probe
// prints, ~1.8 MB at n=10000 against ~180 KB at n=1000) while a window pays one
// small cell each. What remains proportional to N either way is the parent's own
// construction, one buffer plus one string, so the byte total may grow by a small
// multiple of the size increase and no more.
#[test]
fn string_slice_is_a_window_not_a_copy() {
    require_cc();
    let (small, big) = (1000_i64, 10_000_i64);
    let (lo, hi) = (
        alloc_bytes_o2(PERF_STR_SLICE_WINDOW, "str slice window", small),
        alloc_bytes_o2(PERF_STR_SLICE_WINDOW, "str slice window", big),
    );
    let grew = hi - lo;
    let scale = big - small;
    // Anti-vacuous: the parent is materialized once, so the input really did scale
    // with N and a probe that stopped building a large string would fail here
    // rather than pass the ceiling for free.
    assert!(
        grew >= scale,
        r"the window probe stopped scaling with its input ({lo} bytes at n={small}, {hi} at n={big}); its parent string is no longer proportional to N and the ceiling below would pass vacuously"
    );
    // The parent costs a buffer and a string, so three times the size increase is
    // room to spare for the aliasing path and far under the ~200x a copy pays.
    assert!(
        grew <= 3 * scale + 4096,
        r"string slicing allocates with the parent's size ({lo} bytes at n={small}, {hi} at n={big}, growth {grew} for a {scale}-byte larger parent); the slice copies its window instead of aliasing it"
    );
}

// Escaping a string is one pass over it, not one rebuild per escape. The probe
// encodes a string whose every other byte is a quote, so both the escape count
// and the output length scale with N; appending each clean run and each escape
// into one growable buffer keeps the byte total proportional to N, while an
// accumulator that rebuilds the escaped output at every escape pays the escape
// count times the length escaped so far and grows with N squared. The ceiling
// sits an order of magnitude under that square and well above the linear cost,
// so it separates the two shapes rather than pinning a constant.
#[test]
fn json_escaping_appends_runs_instead_of_rebuilding() {
    require_cc();
    let (small, big) = (200_i64, 2000_i64);
    let (lo, hi) = (
        alloc_bytes_o2(PERF_JSON_ESCAPE_RUNS, "json escape runs", small),
        alloc_bytes_o2(PERF_JSON_ESCAPE_RUNS, "json escape runs", big),
    );
    let grew = hi - lo;
    let scale = big - small;
    // Anti-vacuous: the encoded output really is proportional to N, so a probe
    // that stopped scaling would fail here instead of passing the ceiling for
    // free.
    assert!(
        grew >= scale,
        r"the escape probe stopped scaling with its input ({lo} bytes at n={small}, {hi} at n={big}); its output is no longer proportional to N and the ceiling below would pass vacuously"
    );
    assert!(
        grew <= 150 * scale,
        r"escape-heavy encoding allocates with the square of its input ({lo} bytes at n={small}, {hi} at n={big}, growth {grew} for {scale} more escapes); the escaper rebuilds the output per escape instead of appending runs to one buffer"
    );
}

// Decoding a byte payload accumulates into one buffer that is extended in place,
// not rebuilt per byte. A builder is extended in place only while it is uniquely
// owned, and an accumulator threaded through a failure row is shared at every
// step, so the same loop written inside the row copies the whole accumulation on
// each push and costs the square of N. Nothing about the program's output reveals
// which shape ran, so only the allocation slope catches the regression: the
// ceiling sits several times over the linear cost and an order of magnitude under
// the square.
#[test]
fn byte_payload_decoding_extends_one_buffer_in_place() {
    require_cc();
    let (small, big) = (1000_i64, 8000_i64);
    let (lo, hi) = (
        alloc_bytes_o2(PERF_BYTES_BODY_DECODE, "bytes body decode", small),
        alloc_bytes_o2(PERF_BYTES_BODY_DECODE, "bytes body decode", big),
    );
    let grew = hi - lo;
    let scale = big - small;
    // Anti-vacuous: the decoded payload really is proportional to N, so a probe
    // that stopped scaling would fail here instead of passing the ceiling for
    // free.
    assert!(
        grew >= scale,
        r"the byte-payload probe stopped scaling with its input ({lo} bytes at n={small}, {hi} at n={big}); its payload is no longer proportional to N and the ceiling below would pass vacuously"
    );
    assert!(
        grew <= 1200 * scale,
        r"decoding a byte payload allocates with the square of its length ({lo} bytes at n={small}, {hi} at n={big}, growth {grew} for {scale} more bytes); the reader threads its accumulator through the failure row, so every push copies what it has decoded so far"
    );
}

// The container codec's builder fold, checked statically in the elaborated Core.
// A program that encodes a list must reach `buf_append`, the linear accumulation
// primitive the element fold threads through; its presence proves the container
// encoder builds into one growable buffer rather than nesting immutable `wire_cat`
// concatenations. The runtime slope guards above measure the consequence. This checks
// the mechanism and needs no native build. (A right-nested revert is linear in
// cell count too, since each buffer is a single cell, so the slope guards alone
// only this static check catches it.)
#[test]
fn container_encoder_threads_the_builder_fold() {
    let src = perf_src_n(PERF_WIRE_ENCODE, 8);
    let core = prism::dump(DumpPhase::Core, &src).expect("wire encode compiles");
    assert!(
        core.contains("buf_append"),
        r"the derived list encoder does not reach `buf_append` in Core; the container fold regressed from the linear buffer builder to right-nested `wire_cat` concatenation"
    );
}

#[test]
fn each_update_reuses_uniquely_owned() {
    require_cc();
    // A uniquely-owned list updated through an `each` path must reuse cells in
    // place: `fmap` reuses the spine and the per-element rebuild reuses each
    // record, exactly as the hand-written `fmap(\c -> { c | v = .. }, xs)` would.
    // A path that lowered to anything fresher than that would show zero reuse.
    let hits = stat_src(
        &prism::with_prelude(PERF_EACH_UPDATE_REUSE),
        "each_reuse",
        "PRISM_REUSE_STATS",
        "cells reused",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        hits > 0,
        "a uniquely-owned `each` update reused no cells (hits=0); the path lowering broke FBIP reuse"
    );
}

const PERF_BORROWED_WALK: &str = include_str!("../cases/perf/borrowed_walk.pr");
// The probe walks a 1000-cell list 20 times; without borrowing that is one
// retain per level per pass, so half of it is a generous floor.
const BORROWED_WALK_PAIR_FLOOR: i64 = 10_000;
// Cell traffic the borrowed build may still carry: the list teardown plus
// whatever the prelude print path touches.
const BORROWED_WALK_CELL_SLACK: i64 = 8;

// Borrow inference must remove reference-count pairs, not relocate them: a
// read-only walk over a shared list threads no retains and no releases on
// cells beyond the structure's own teardown. The inference-off build keeps the
// ceiling honest: the identical program pays a pair per level per pass without
// borrowing, so a probe that stops exercising RC pressure fails the floor
// instead of passing the ceiling vacuously. Both builds pin the flag
// explicitly, so the assertion is independent of the configured default.
#[test]
fn borrowed_walk_threads_no_rc_pairs() {
    compare_walk(PERF_BORROWED_WALK, "walk", BORROWED_WALK_CELL_SLACK);
}

#[test]
fn borrowed_search_only_pays_for_terminal_results() {
    // A boxed result per lookup may add a retain and release. The cost
    // must stay independent of the number of rejected elements.
    const SEARCHES: i64 = 20;
    compare_walk(
        include_str!("../cases/perf/borrowed_search.pr"),
        "search",
        BORROWED_WALK_CELL_SLACK + SEARCHES,
    );
}

fn compare_walk(src: &str, name: &str, ceiling: i64) {
    require_cc();
    let full = prism::with_prelude(src);
    let suffixes = &["rc increments on cells", "rc decrements on cells"];
    let build = |infer: bool| {
        move |src: &str, bin: &Path| {
            let mut cfg = prism::Config::from_env();
            cfg.update_flags(|flags| flags.borrow_infer = infer);
            prism::build_on(src, &prism::default_roots(Path::new(".")), bin, &cfg)
        }
    };
    let on = stat_build_many(
        &full,
        &format!("borrowed_{name}_on"),
        "PRISM_RC_STATS",
        suffixes,
        build(true),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let off = stat_build_many(
        &full,
        &format!("borrowed_{name}_off"),
        "PRISM_RC_STATS",
        suffixes,
        build(false),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        off[0] >= BORROWED_WALK_PAIR_FLOOR,
        "the walk probe lost its RC pressure ({} cell retains without borrow inference, floor {BORROWED_WALK_PAIR_FLOOR}); the borrowed ceiling would pass vacuously",
        off[0]
    );
    assert!(
        on[0] <= ceiling && on[1] <= ceiling,
        "a borrowed read-only walk still threads cell RC traffic ({} retains, {} releases, bound {ceiling}); borrowing is relocating pairs instead of removing them",
        on[0],
        on[1]
    );
}

#[test]
fn fbip_reuse_fires_at_runtime() {
    require_cc();
    let hits = stat(
        "examples/records_demo.pr",
        "PRISM_REUSE_STATS",
        "cells reused",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        hits > 0,
        "drop-guided in-place reuse did not fire on records_demo.pr (hits=0); the reuse pass regressed"
    );
}

#[test]
fn buffer_write_bytes_grow_only_with_initial_capacity() {
    require_cc();
    let bytes = |size| {
        let full = perf_src_n(include_str!("../cases/perf/buffer_write.pr"), size);
        stat_src_o2(
            &full,
            &format!("buffer-write-{size}"),
            ALLOC_STATS,
            ALLOCATED_BYTES_SUFFIX,
        )
        .unwrap()
    };
    let (small, large) = (100, 10_000);
    assert_eq!(
        bytes(large) - bytes(small),
        (large - small) * i64::try_from(size_of::<f64>()).unwrap()
    );
}

// A possible singular pivot keeps the loop on cells. Compare allocation
// traffic to the same loop with the exit removed, independent of CPU load.
#[test]
fn buffer_write_with_inline_throw_stays_within_twice_promoted_lu_bytes() {
    require_cc();
    let checked = include_str!("../cases/perf/flat_lu.pr");
    let direct = checked.replace("throw Singular(j)", "()");
    assert_ne!(checked, direct);
    let bytes = |src: &str, tag| {
        stat_src_o2(
            &prism::with_prelude(src),
            tag,
            ALLOC_STATS,
            ALLOCATED_BYTES_SUFFIX,
        )
        .unwrap()
    };
    assert!(bytes(checked, "lu-checked") <= 2 * bytes(&direct, "lu-direct"));
}

#[test]
fn float_updates_allocate_only_setup_and_result_cells() {
    require_cc();
    let template = include_str!("../cases/perf/lu_update.pr");
    let cells =
        |n, tag| stat_src_o2(&perf_src_n(template, n), tag, ALLOC_STATS, ALLOCATED_SUFFIX).unwrap();
    assert_eq!(cells(10, "short-update"), cells(10_000, "long-update"));
}

// A sweep reads one buffer and writes the other in place. Reference-count
// traffic and allocations must be independent of both the grid and the fill.
#[test]
fn stencil_sweep_costs_no_cells_or_rc_traffic_per_point() {
    require_cc();
    let template = include_str!("../cases/perf/stencil.pr");
    let suffixes = &[ALLOCATED_SUFFIX, "rc increments on cells"];
    let counters = |n, tag| {
        let stats = &[ALLOC_STATS, "PRISM_RC_STATS"];
        let build = |src: &str, bin: &Path| {
            let mut cfg = prism::Config::from_env();
            cfg.update_flags(|flags| flags.opt_level = prism::OptLevel::O2);
            prism::build_on(src, &prism::default_roots(Path::new(".")), bin, &cfg)
        };
        stat_build_counters(&perf_src_n(template, n), tag, stats, suffixes, build)
            .unwrap_or_else(|e| panic!("{e}"))
    };
    let (small, large) = (8, 64);
    let (few, many) = (
        counters(small, "stencil-small"),
        counters(large, "stencil-large"),
    );
    assert_eq!(few, many);
    let ir = prism::dump(DumpPhase::Llvm, &perf_src_n(template, large)).unwrap();
    let workers: Vec<_> = ir
        .split("define i64 @prismunique_")
        .skip(1)
        .map(|f| f.split('}').next().unwrap())
        .collect();
    // Both the boundary fill and the inner sweep must have a worker.
    assert_eq!(workers.len(), 2);
    for worker in workers {
        assert!(worker.contains("store i64"));
        assert!(!worker.contains("@prism_tbuf_set"));
        assert!(!worker.contains("@prism_box"));
    }
    let alias = prism::with_prelude(include_str!("../fixtures/tier_equiv/buffer_alias.pr"));
    let guarded = prism::dump(DumpPhase::Llvm, &alias).unwrap();
    assert!(guarded.contains("@prism_tbuf_set"));
    // The first store detaches the alias. Subsequent iterations can
    // borrow element zero even when writing another index.
    assert!(guarded.contains("@prismunique_"));
}

// The output has one entry per row, independent of the column count.
// At 8192 columns this pair of reductions took 1.06x the instructions
// of benches/tensor_chain.c on Apple silicon (-O2 -ffp-contract=off).
#[test]
fn tensor_chain_only_grows_the_three_inputs() {
    require_cc();
    let template = include_str!("../cases/perf/tensor_chain.pr");
    let bytes = |cols, tag| {
        stat_src_o2(
            &perf_src_n(template, cols),
            tag,
            ALLOC_STATS,
            ALLOCATED_BYTES_SUFFIX,
        )
        .unwrap()
    };
    let (rows, inputs) = (256, 3);
    let (small, large) = (8, 8192);
    let growth = bytes(large, "tensor-wide") - bytes(small, "tensor-narrow");
    assert_eq!(
        growth,
        inputs * rows * (large - small) * i64::try_from(size_of::<f64>()).unwrap()
    );
}

// At 512 columns the product retired 1.14x the instructions of
// benches/tensor_matmul.c on Apple silicon (-O2 -ffp-contract=off).
#[test]
fn tensor_matmul_only_grows_the_right_operand_and_output() {
    require_cc();
    let template = include_str!("../cases/perf/tensor_matmul.pr");
    let bytes = |cols, tag| {
        stat_src_o2(
            &perf_src_n(template, cols),
            tag,
            ALLOC_STATS,
            ALLOCATED_BYTES_SUFFIX,
        )
        .unwrap()
    };
    let (rows, buffers) = (512, 2);
    let (small, large) = (8, 512);
    let growth = bytes(large, "matmul-wide") - bytes(small, "matmul-narrow");
    assert_eq!(
        growth,
        buffers * rows * (large - small) * i64::try_from(size_of::<f64>()).unwrap()
    );
}

#[test]
fn matrix_row_update_has_constant_cell_cost() {
    require_cc();
    let template = r"import Data.Matrix (..)

fn main() =
  let m = zeros(2, __N__)
  let result = subtract_scaled_row(m, 1, 0, 0.5, 0)
  println(result[1, 0])
";
    let cells =
        |n, tag| stat_src_o2(&perf_src_n(template, n), tag, ALLOC_STATS, ALLOCATED_SUFFIX).unwrap();
    assert_eq!(cells(10, "short-row"), cells(10_000, "long-row"));
}

#[test]
fn promoted_loop_allocates_no_cells() {
    require_cc();
    for (name, template) in [
        ("local_scalar", PERF_STACK_LOCAL),
        ("counted", PERF_FLAT_VAR_FOR),
        ("return", PERF_FLAT_EARLY_RETURN),
        ("break", PERF_STACK_BREAK_WHILE),
        ("local_pair", PERF_STACK_VAR_WHILE),
        ("local_nested", PERF_NESTED_LOCAL),
    ] {
        let full = perf_src_n(template, 1_000);
        let cells = stat_src_o2(&full, name, ALLOC_STATS, ALLOCATED_SUFFIX).unwrap();
        assert_eq!(cells, 0, "{name}");
    }
}

const TRMC_GALLERY_DEPTH: &str = "descend(50_000)";
const TRMC_STRESS_DEPTH: &str = "descend(400_000)";

// Build `full` and run it under a constrained native stack (`stack_kb`). Returns
// Ok only if it exits successfully; a constant-stack program passes a tight
// limit, an O(n)-stack one (a loop reified into the free monad, whose resumption
// is not a tail call) overflows and is killed by the OS (SIGSEGV).
fn runs_in_bounded_stack(full: &str, tag: &str, stack_kb: u32) -> Result<(), String> {
    let bin = env::temp_dir().join(format!(
        "prism_scale_{}_{}",
        std::process::id(),
        tag.replace([' ', '/', '.'], "_")
    ));
    let cleanup = || {
        for ext in ["bc", "ll"] {
            let _ = fs::remove_file(bin.with_extension(ext));
        }
        let _ = fs::remove_file(&bin);
    };
    if let Err(e) = prism::build(full, &bin) {
        cleanup();
        return Err(format!("{tag}: build failed: {e}"));
    }
    // `ulimit -s` bounds the stack for the child only; a constant-stack loop is
    // unaffected, an O(n) one cannot finish.
    let out = Command::new("sh")
        .arg("-c")
        .arg(format!("ulimit -s {stack_kb}; exec {}", bin.display()))
        .output();
    cleanup();
    let out = out.map_err(|e| format!("{tag}: spawn failed: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            r"{tag}: did not complete in a {stack_kb}KB stack (status {:?}); it grows the native stack per iteration instead of running as a constant-stack loop",
            out.status.code()
        ))
    }
}

// Scale + bounded-stack gate. A loop must run in CONSTANT native stack, so it
// completes a million iterations under a tight stack limit. This catches the
// stack-overflow cliff (an O(n)-deep non-tail recursion) that a small-input test
// never reaches: the blind spot that let `var` loops ship overflowing at ~50k.
// The pure tail-recursion case is the harness's own sanity check (it already
// loops via `musttail`); the `var` loops must now too, via mutable-cell erasure.
#[test]
fn loops_run_in_constant_stack() {
    require_cc();
    let nested =
        include_str!("../fixtures/tier_equiv/counted_exit.pr").replace("nested(4)", "nested(700)");
    runs_in_bounded_stack(&prism::with_prelude(&nested), "nested ranges", 2048).unwrap();
    let n = 1_000_000;
    let cases: &[(&str, &str)] = &[
        ("pure tail recursion", PERF_STACK_TAIL_RECURSION),
        ("var while-loop", PERF_STACK_VAR_WHILE),
        ("promoted local", PERF_STACK_LOCAL),
        ("nested promoted locals", PERF_NESTED_LOCAL),
        ("var for-loop", PERF_STACK_VAR_FOR),
    ];
    let mut fails = Vec::new();
    for (name, template) in cases {
        if let Err(e) = runs_in_bounded_stack(&perf_src_n(template, n), name, 2048) {
            fails.push(e);
        }
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

// Tail recursion modulo constructor at scale. `descend` recurses inside `Cons`
// and `total` inside `+`, so neither is a tail call as written; the first must
// lower to a hole-passing loop and the second to an accumulator loop. The
// gallery example keeps the depth small enough for the browser worker, so the
// stress depth lives here: the same source, eight times deeper, under a stack
// that a per-call frame would exhaust.
#[test]
fn constructor_context_recursion_runs_in_constant_stack() {
    require_cc();
    let example = include_str!("../../examples/trmc.pr");
    let deep = example.replace(TRMC_GALLERY_DEPTH, TRMC_STRESS_DEPTH);
    assert_ne!(
        deep, example,
        "the gallery depth moved; update the stress rewrite"
    );
    runs_in_bounded_stack(&prism::with_prelude(&deep), "constructor recursion", 2048).unwrap();
}

// Imperative loops using `break`/`continue`/early `return`. Their loop control
// used to reify into the free monad, whose resumption is a first-class closure
// apply (not a tail call), so the native stack grew O(n) and they overflowed at
// scale. `erase_control` now rewrites them to direct control flow (a `ctl:Int`
// thread plus, for `break`/`return`, a `musttail` driver), so they run in constant
// stack like any `var` loop. A million iterations under a 2048KB stack proves it.
#[test]
fn free_monad_loops_run_in_constant_stack() {
    require_cc();
    let n = 1_000_000;
    let cases: &[(&str, &str)] = &[
        ("continue-heavy while loop", PERF_STACK_CONTINUE_WHILE),
        ("break while loop", PERF_STACK_BREAK_WHILE),
        ("early-return loop", PERF_STACK_EARLY_RETURN),
    ];
    let mut fails = Vec::new();
    for (name, template) in cases {
        if let Err(e) = runs_in_bounded_stack(&perf_src_n(template, n), name, 2048) {
            fails.push(e);
        }
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

// A hand-rolled parameter-passing `State` loop: a `get`-style `rd` clause
// (`r(s)(s)`) and a `put`-style `wr` clause (`r(())(v)`) over one accumulator,
// with the answer the producer value (`return x => \_s -> x`). State fusion
// recognizes the two-op shape and threads the accumulator through `spin` as an
// explicit loop: zero `EOp` cells and constant stack, the same state-rung
// guarantee as the writer-style fold. Each iteration would otherwise leave a pending-apply
// frame on the native stack and reify a continuation cell.
#[test]
fn param_passing_effect_loop_runs_in_constant_stack() {
    require_cc();
    let n = 1_000_000;
    let full = perf_src_n(PERF_PARAM_PASSING_STATE, n);
    runs_in_bounded_stack(&full, "parameter-passing state loop", 2048)
        .unwrap_or_else(|e| panic!("{e}"));
    // State fusion allocates no `EOp` cells; routing through the `@region` driver
    // would allocate O(n) cells.
    match stat_src(&full, "param-passing state", "PRISM_EFFOP_STATS", "eff ops allocated") {
        Ok(0) => {}
        Ok(c) => panic!("parameter-passing State loop allocated {c} eff-op cell(s); want 0 (state fusion regressed)"),
        Err(e) => panic!("{e}"),
    }
}

// Asymptotic-work gate: the counter that would have caught the EBounce regression.
// A deep non-tail effectful recursion (`deep_abort`: N nested frames each holding a
// live cons cell, an abort at the bottom) is *honestly* O(N) allocation under both
// a linear and a quadratic trampoline, so allocation counts cannot tell them apart
// -- only the driver's actual work-step count does. Run at N and 4N and assert the
// growth ratio is sub-octic: a linear driver does ~4x the steps, a quadratic one
// (the EBounce re-association that re-walks the left-nested spine each bounce) does
// ~16x. The type-aligned dequeue replaced `EOp`'s nested-closure continuation
// with an O(1)-snoc queue, so `ebind` no longer re-walks the spine; this is the
// permanent ratchet that checks that in, and would catch its reintroduction (the
// re-association blowup that made `deep_abort` quadratic and had to be reverted).
#[test]
fn driver_work_is_linear_on_deep_nontail_recursion() {
    require_cc();
    let prog = |n: i64| perf_src_n(PERF_DEEP_RESUME, n);
    let small = 2000_i64;
    let big = 4 * small;
    let steps_small = stat_src(
        &prog(small),
        "drive_small",
        "PRISM_DRIVE_STATS",
        "drive steps",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let steps_big = stat_src(&prog(big), "drive_big", "PRISM_DRIVE_STATS", "drive steps")
        .unwrap_or_else(|e| panic!("{e}"));
    // Integer ratio test (no float): linear work quadruples (4x), quadratic ~16x.
    assert!(
        steps_small > 0 && steps_big < 8 * steps_small,
        r"driver work is super-linear: {steps_small} steps at n={small}, {steps_big} at n={big}; a >= 8x growth means the trampoline re-associates quadratically (the EBounce regression)"
    );
}

// Concurrency constant-stack gate. A fiber that yields a million times drives the
// cooperative scheduler a million steps: each `yield` reifies a `Cmd`, re-enqueues
// the fiber, and the pure `drive` loop resumes it off the native stack under the
// whole-program trampoline, so the scheduler steps in constant native stack rather
// than growing a frame per yield. Both shipped policies discharge the same `Async`
// effect (FIFO `run_async` enqueues at the back, LIFO `run_lifo` at the front), so
// both must complete a million yields under a 2048KB stack; a per-yield stack frame
// would overflow well before then.
#[test]
fn scheduler_yield_loop_runs_in_constant_stack() {
    require_cc();
    let n = 1_000_000;
    let prog = |run: &str| {
        perf_src(
            PERF_SCHEDULER_YIELD,
            &[
                (N_PLACEHOLDER, n.to_string()),
                (RUN_STRATEGY_PLACEHOLDER, run.to_string()),
            ],
        )
    };
    let mut fails = Vec::new();
    for run in ["run_async", "run_lifo"] {
        if let Err(e) = runs_in_bounded_stack(&prog(run), run, 2048) {
            fails.push(e);
        }
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

// ---------------------------------------------------------------------------
// Join points in match compilation (static Core-size ratchet).
//
// Unlike the runtime ratchets above, this one needs no native build: it checks a
// property of the elaborated Core itself. A guarded match compiles each arm to
// `if guard then body else <fallthrough>` plus a wildcard arm that also routes
// to the fallthrough. Placing the fallthrough in both positions by clone made N
// guarded arms emit 2^N copies of it (verified: the shared default body appeared
// 2, 4, 16, 64 times at N = 1, 2, 4, 6). The join-point lowering binds the
// fallthrough once as a thunk and reaches it with a `Force` from each position,
// so its body is emitted once no matter how many guarded arms precede it, and
// total Core size grows linearly rather than exponentially in N.
//
// Prelude-free (`println` is a builtin, the type is inline) so the check is a
// pure function of the match compiler, independent of stdlib state.
fn guarded_match(n: usize) -> String {
    let mut s = String::from(
        r"type T = A | B(Int)
fn test(p : (T, Int)) : Int =
  match p of
",
    );
    for i in 0..n {
        // A refutable head (`B(x)`) on each arm keeps the wildcard fallthrough
        // arm alive through match compilation, which is what triggers the
        // two-position placement the join point shares.
        writeln!(s, "    (B(x), y) if x + y == {i} => {i}").unwrap();
    }
    // A distinctive default whose occurrence count is the fallthrough copy count.
    s.push_str("    _ => 31337\n");
    s.push_str(
        r"fn main() : Unit ! {IO} =
  println(test((B(2), 3)))
",
    );
    s
}

#[test]
fn guarded_match_fallthrough_is_shared_not_duplicated() {
    // The shared fallthrough body must be emitted a constant number of times,
    // regardless of how many guarded arms precede it: 2^N duplication would grow
    // this without bound.
    let copies = |n: usize| {
        prism::dump(DumpPhase::Core, &guarded_match(n))
            .expect("guarded match compiles")
            .matches("31337")
            .count()
    };
    let (c4, c16) = (copies(4), copies(16));
    assert!(
        c4 <= 2 && c16 == c4,
        r"guarded-match fallthrough duplicated: {c4} copies at 4 arms, {c16} at 16; the join point must emit the fallthrough body a constant number of times (2^N regression)"
    );

    // Total Core size must grow linearly, not exponentially: doubling the guarded
    // arm count roughly doubles the size (the 2^N form quadrupled it every two
    // arms). A 3x bound on a 2x doubling leaves slack while failing the blowup by
    // a wide margin (the pre-join form was ~29x larger at 8 arms than at 4).
    let size = |n: usize| {
        prism::dump(DumpPhase::Core, &guarded_match(n))
            .expect("guarded match compiles")
            .len()
    };
    let (s8, s16) = (size(8), size(16));
    assert!(
        s16 < 3 * s8,
        r"guarded-match Core size is super-linear: {s8} bytes at 8 arms, {s16} at 16 (a 2x arm count must stay well under the 3x bound); the fallthrough is being duplicated"
    );
}

// The fixed plate reaches tolerance after 243 sweeps. Allow two cells per
// sweep (the residual and its closure), plus bounded startup and printing.
#[test]
fn grid_heat_keeps_both_buffers_and_promotes_nothing() {
    const SWEEPS: i64 = 243;
    const SETUP_CELLS: i64 = 32;
    require_cc();
    // Keep corpus discovery cheap for the interpreter. Scale the same solver
    // to the full plate for the native instruction and allocation budgets.
    let plate = include_str!("../../examples/heat.pr")
        .replace("13", "256")
        .replace("12", "255");
    let src = prism::with_prelude(&plate);
    let scratch = TempDir::new("heat", "grid");
    let bin = scratch.join("heat");
    let mut cfg = crate::configured(OptLevel::O2, true);
    cfg.update_flags(|f| f.backend_opt = BackendOpt::O2);
    prism::build_on(&src, &prism::default_roots(Path::new(".")), &bin, &cfg).unwrap();
    let out = Command::new(&bin)
        .env(ALLOC_STATS, "1")
        .env(CHECK_LEAKS, "1")
        .env(PROMOTE_STATS, "1")
        .output()
        .unwrap();
    let stats = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success() && leak_free(&stats), "{stats}");
    assert_eq!(out.stdout, b"2297.385767745648\n");
    assert_eq!(counter_report(&stats, "regions exited"), Some(SWEEPS));
    assert_eq!(counter_report(&stats, "cells promoted"), Some(0));
    assert!(
        counter_report(&stats, ALLOCATED_SUFFIX).unwrap() <= SETUP_CELLS + 2 * SWEEPS,
        "{stats}"
    );

    // The instruction counter is available on Apple silicon. Other hosts
    // use the allocation and vectorization gates without requiring Fortran.
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        const FORTRAN_INSTRUCTIONS: u64 = 276_487_669;
        let timed = Command::new("/usr/bin/time")
            .arg("-l")
            .arg(&bin)
            .output()
            .unwrap();
        assert!(timed.status.success());
        let report = String::from_utf8_lossy(&timed.stderr);
        let count = report
            .lines()
            .find_map(|l| l.trim().strip_suffix("instructions retired"))
            .expect("missing instruction count")
            .trim()
            .parse::<u64>()
            .unwrap();
        assert!(
            count > 0 && 5 * count <= 6 * FORTRAN_INSTRUCTIONS,
            "{report}"
        );
    }
}

#[test]
fn grid_inner_updates_branch_only_on_the_loop_condition() {
    let cfg = crate::configured(OptLevel::O2, true);
    let roots = prism::default_roots(Path::new("."));
    for src in [
        include_str!("../../examples/heat.pr"),
        include_str!("../cases/perf/flat_lu.pr"),
    ] {
        let ir = prism::dump_on(DumpPhase::Llvm, &prism::with_prelude(src), &roots, &cfg).unwrap();
        let worker = ir
            .split("define i64 @prismunique_")
            .skip(1)
            .filter_map(|f| f.split_once('}'))
            .map(|(body, _)| body)
            .find(|body| body.contains("fmul double"))
            .expect("missing numeric update worker");
        assert_eq!(worker.matches("br i1 ").count(), 1, "{worker}");
        assert!(!worker.contains("@prism_tbuf_"), "{worker}");
    }
}
