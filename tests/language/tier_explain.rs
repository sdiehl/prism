// The prose description must agree with the strategy and reachability
// facts exposed by `dump tier` and `dump effect-plan`.

use prism::{dump, with_prelude, DumpPhase, EffectStrategy};

fn explain(src: &str) -> String {
    dump(DumpPhase::TierExplain, &with_prelude(src)).expect("tier-explain")
}

// The sentence for one definition, by name.
fn line(out: &str, name: &str) -> String {
    out.lines()
        .find(|l| l.starts_with(&format!("{name}:")))
        .unwrap_or_else(|| panic!("no sentence for `{name}` in:\n{out}"))
        .to_string()
}

const PURE_SRC: &str = "
fn double(x : Int) : Int = x * 2

fn main() = println(double(21))
";

// State by parameter passing: `tick` and `counter` still perform `get`/`put`,
// `run_counter` discharges them at its handler.
const STATE_SRC: &str = include_str!("../../examples/eff_state.pr");

// The multishot handler and an independent stream share a program.
const LOCAL_SRC: &str = include_str!("../../tests/cases/run/local_mono_multishot.pr");

#[test]
fn effect_plan_explains_a_verified_cells_only_retry() {
    let source = include_str!("../fixtures/tier_cross/operation_carrier.pr");
    let plan = dump(DumpPhase::EffectPlan, &with_prelude(source)).unwrap();
    let reason = plan
        .lines()
        .find_map(|row| row.strip_prefix("cells-only "))
        .expect("a stored callback crosses the operation boundary");
    assert!(
        reason.contains("`reg_memo` payload expected Thunk("),
        "{plan}"
    );
    assert!(reason.contains("storage requires Thunk("), "{plan}");
    for direct in [PURE_SRC, STATE_SRC, LOCAL_SRC] {
        let ordinary = dump(DumpPhase::EffectPlan, &with_prelude(direct)).unwrap();
        assert!(!ordinary.contains("cells-only "), "{ordinary}");
    }
}

#[test]
fn pure_program_reports_the_cheapest_rung() {
    let out = explain(PURE_SRC);
    let rung = EffectStrategy::Pure.to_string();
    assert!(
        line(&out, "program")
            .contains(&format!("lowered to {rung} because no unhandled operation")),
        "a program with no operation must name the cheapest rung and no cause:\n{out}"
    );
    assert!(
        line(&out, "double").contains("performs no operation"),
        "a definition reaching no operation must say so:\n{out}"
    );
}

// The cause names the operations themselves, read off the latent map, and
// distinguishes a definition that still performs from one that handles what it
// performs.
#[test]
fn performing_and_handling_are_different_causes() {
    let out = explain(STATE_SRC);
    let rung = EffectStrategy::StateFusion.to_string();
    assert!(
        line(&out, "program").contains(&format!("lowered to {rung} because")),
        "the program sentence must name the verified strategy:\n{out}"
    );
    let tick = line(&out, "tick");
    assert!(
        tick.contains("still performs") && tick.contains("`get`") && tick.contains("`put`"),
        "a performing definition must name its operations:\n{out}"
    );
    assert!(
        line(&out, "run_counter").contains("handles every operation it can run"),
        "a definition that discharges what it reaches must say so, not `performs no operation`:\n{out}"
    );
}

#[test]
fn captures_are_reported() {
    let out = explain(LOCAL_SRC);
    assert!(
        line(&out, "smap").contains("captures an effectful computation"),
        "a capturing definition must report its capture:\n{out}"
    );
}

#[test]
fn escaping_computations_use_the_consolidated_route_by_default() {
    let out = explain(LOCAL_SRC);
    let rung = EffectStrategy::StateFusion.to_string();
    for name in ["program", "peeked", "double"] {
        assert!(
            line(&out, name).contains(&format!("lowered to {rung}")),
            "{out}"
        );
    }
}

// Every line is a cause sentence, or the witness chain under the sentence of a
// definition carrying a costing fact.
#[test]
fn every_line_is_one_sentence_or_its_chain() {
    for src in [PURE_SRC, STATE_SRC, LOCAL_SRC] {
        for l in explain(src).lines().filter(|l| !l.is_empty()) {
            assert!(
                (l.contains(" because ") && l.ends_with('.')) || l.starts_with("  via main"),
                "not a cause sentence or a chain: {l}"
            );
        }
    }
}

// The chains are a golden: shortest paths from `main`, ties broken by name, the
// edge into the first costing definition drawn `=>`. A definition reached only
// through a costing one keeps `->` after it.
#[test]
fn chains_name_the_path_and_the_edge_that_costs() {
    let chains: Vec<String> = explain(STATE_SRC)
        .lines()
        .filter(|l| l.starts_with("  via"))
        .map(str::to_string)
        .collect();
    assert_eq!(
        chains,
        [
            "  via main -> run_counter => counter",
            "  via main -> run_counter => counter -> tick",
        ]
    );
}

// The chain order is a projection of names to strings, not interning order: a
// fresh process, which interns in another order than this test binary, prints
// the same lines (the CLI adds a final newline).
#[test]
fn tier_explain_is_stable_across_processes() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_prism"))
        .args([
            "dump",
            "tier-explain",
            "tests/cases/run/local_mono_multishot.pr",
        ])
        .output()
        .expect("spawn prism");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim_end(),
        explain(LOCAL_SRC).trim_end()
    );
}

// The dump is a pure function of the source: two runs are byte-identical.
#[test]
fn tier_explain_is_deterministic() {
    assert_eq!(explain(LOCAL_SRC), explain(LOCAL_SRC));
}

#[test]
fn suspension_evidence_distinguishes_handlers_captures_and_unknown_calls() {
    let cases: &[(&str, &[&str])] = &[
        (
            include_str!("../fixtures/language/finally/resumed_across.pr"),
            &[
                "main  NonSuspending  direct resumption inside installed handler",
                "go  Unknown  handler for ask supplied by caller",
            ],
        ),
        (
            include_str!("../fixtures/language/finally/delayed.pr"),
            &[
                "step  MaySuspend  continuation for pause used as a value or captured",
                "drive  Unknown  opaque callback in drive",
            ],
        ),
        (
            include_str!("../fixtures/language/soundness/scoped_tail.pr"),
            &[
                "consume  NonSuspending  no deferred or unresolved calls",
                "with_builder  Unknown  opaque callback in with_builder",
            ],
        ),
        (
            include_str!("../fixtures/language/soundness/scoped_wait.pr"),
            &[
                "dispatch  Unknown  opaque callback in dispatch",
                "work  Unknown  handler for park supplied by caller",
            ],
        ),
        (
            include_str!("../fixtures/language/soundness/scoped_park.pr"),
            &[
                "use_ticket  NonSuspending  no deferred or unresolved calls",
                "work  MaySuspend  Concurrent.recv can reach a saving handler for Concurrent.poll_recv",
            ],
        ),
        (
            include_str!("../fixtures/language/finally/parked.pr"),
            &["segment  MaySuspend  Concurrent.recv can reach a saving handler for Concurrent.poll_recv"],
        ),
        (
            include_str!("../../examples/fixtures/net/reactor.pr"),
            &[
                "worker  MaySuspend  Concurrent.await_ready can reach a saving handler for Concurrent.poll_ready",
                "waiting  MaySuspend  Concurrent.await_ready can reach a saving handler for Concurrent.poll_ready",
            ],
        ),
        (
            include_str!("../../examples/fixtures/net/scoped_wait.pr"),
            &["worker  MaySuspend  Concurrent.recv can reach a saving handler for Concurrent.poll_recv"],
        ),
    ];
    for (source, rows) in cases {
        let plan = dump(DumpPhase::EffectPlan, &with_prelude(source)).unwrap();
        for row in *rows {
            let expected = format!("suspension  {row}");
            assert!(
                plan.lines().any(|line| line == expected),
                "{expected} missing from {plan}"
            );
        }
    }
}
