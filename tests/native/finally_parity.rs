// A handler's `finally` clause, native. Whole-program free-monad lowering
// honours it everywhere; state fusion honours it unless a catching clause does
// something, since an abandoned cleanup there runs as the abort propagates;
// pure lowering takes a bracket in a program that performs nothing. The other
// rungs decline it, so on every forced floor the native run must observe what
// the interpreter does, cleanup lines included and in the same order. The
// clause's degenerate sibling, a handler that catches nothing and has no
// cleanup, rides along: it is plain sequencing on every rung.

use std::path::{Path, PathBuf};

use prism::{EffectStrategy, EffectTier};

use crate::support::{check_native_parity, interpreted, parallel_check, require_cc, source};

const FIXTURES: &str = "tests/fixtures/language/finally";

// The programs and the rung each lands on when no floor is forced.
const PROGRAMS: &[(&str, EffectStrategy)] = &[
    ("well_typed", EffectStrategy::StateFusion),
    ("pure_bracket", EffectStrategy::Pure),
    ("abandoned", EffectStrategy::StateFusion),
    ("resumed_across", EffectStrategy::StateFusion),
    ("nested", EffectStrategy::StateFusion),
    ("return_aborts", EffectStrategy::WholeProgramFreeMonad),
    ("masked", EffectStrategy::StateFusion),
    ("reentered", EffectStrategy::WholeProgramFreeMonad),
    ("once_clauses", EffectStrategy::StateFusion),
    ("replayed", EffectStrategy::WholeProgramFreeMonad),
    ("catches_nothing", EffectStrategy::StateFusion),
    ("loud_catcher", EffectStrategy::WholeProgramFreeMonad),
];

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(FIXTURES)
        .join(format!("{name}.pr"))
}

#[test]
fn cleanup_programs_land_on_the_rungs_that_honour_the_clause() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for (name, expected) in PROGRAMS {
        let path = fixture(name);
        let tier = prism::effect_strategy_full(&source(&path), root)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(tier, *expected, "{name}");
    }
}

#[test]
fn cleanup_programs_agree_with_the_interpreter_on_every_floor() {
    require_cc();
    let paths: Vec<_> = PROGRAMS
        .iter()
        .map(|(name, _)| fixture(name))
        .chain(ABANDONMENT.iter().map(|(name, _)| fixture(name)))
        .collect();
    let roots = prism::default_roots(Path::new("."));
    let mut fails = Vec::new();
    for &tier in &EffectTier::ALL {
        let cfg = crate::forced(tier, true);
        let tag = format!("finally-{}", tier.label());
        let (roots, cfg) = (&roots, &cfg);
        fails.extend(parallel_check(&paths, |case| {
            check_native_parity(case, &tag, |full, bin| {
                prism::build_on(full, roots, bin, cfg)
            })
        }));
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

// A dropped continuation can leave more than one cleanup pending. Pin the
// order independently of the compiler and interpreter, including when a
// cleanup itself pauses or a second catcher abandons the first.
const ABANDONMENT: &[(&str, &[&str])] = &[
    (
        "catcher_aborts",
        &[
            "caught quit 1",
            "caught bail 2",
            "leave inner",
            "leave middle",
            "20",
        ],
    ),
    (
        "drained_op",
        &["caught", "leave inner", "leave outer", "107"],
    ),
    ("reentered_many", &["cleanup", "caught 20", "cleanup", "30"]),
    (
        "nested_triggers",
        &[
            "inner caught 2",
            "leave b",
            "leave a",
            "3",
            "halted 11",
            "leave d",
            "leave c",
            "11",
        ],
    ),
    (
        "drain_abandoned",
        &[
            "leave inner",
            "vetoed",
            "leave outer",
            "-1",
            "refusing",
            "vetoed",
            "leave second",
            "leave first",
            "-1",
        ],
    ),
    (
        "drain_resumed",
        &[
            "caught",
            "leave inner begins",
            "paused inner",
            "leave inner ends",
            "leave outer begins",
            "paused outer",
            "leave outer ends",
            "107",
        ],
    ),
];

#[test]
fn abandonment_traces_hold_in_the_interpreter() {
    for (name, lines) in ABANDONMENT {
        let expected = format!("{}\n", lines.join("\n"));
        assert_eq!(interpreted(&source(&fixture(name))), expected, "{name}");
    }
}

#[test]
fn abandonment_traces_agree_across_tiers() {
    require_cc();
    let roots = prism::default_roots(Path::new("."));
    let configs = EffectTier::ALL.map(|tier| (tier.label(), crate::forced(tier, true)));
    let points = configs.each_ref().map(|(label, config)| (*label, config));
    for (name, _) in ABANDONMENT {
        let path = fixture(name);
        crate::tier_cross::diff_survivors(&path, &source(&path), &roots, &points)
            .unwrap_or_else(|error| panic!("{error}"));
    }
}
