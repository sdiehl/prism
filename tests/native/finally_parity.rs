// A cleanup runs after the return clause on success and after the catching
// clause on abandonment. Every optimization level must preserve the interpreter's
// ordering, including when an outstanding cleanup itself suspends.

use std::path::{Path, PathBuf};

use prism::{EffectStrategy, OptLevel};

use crate::support::{check_native_parity, interpreted, parallel_check, require_cc, source};

const FIXTURES: &str = "tests/fixtures/language/finally";

// Preparation can erase all handlers in some cleanup programs.
const PROGRAMS: &[(&str, EffectStrategy)] = &[
    ("well_typed", EffectStrategy::StateFusion),
    ("pure_bracket", EffectStrategy::Pure),
    ("abandoned", EffectStrategy::StateFusion),
    ("resumed_across", EffectStrategy::StateFusion),
    ("nested", EffectStrategy::StateFusion),
    ("return_aborts", EffectStrategy::StateFusion),
    ("masked", EffectStrategy::StateFusion),
    ("reentered", EffectStrategy::StateFusion),
    ("once_clauses", EffectStrategy::StateFusion),
    ("replayed", EffectStrategy::StateFusion),
    ("catches_nothing", EffectStrategy::StateFusion),
    ("loud_catcher", EffectStrategy::StateFusion),
];

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(FIXTURES)
        .join(format!("{name}.pr"))
}

#[test]
fn cleanup_programs_land_on_the_rungs_that_honour_the_clause() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let cfg = crate::configured(OptLevel::O1, true);
    for (name, expected) in PROGRAMS.iter().copied().chain(
        ABANDONMENT
            .iter()
            .map(|(name, _)| (*name, EffectStrategy::StateFusion)),
    ) {
        let path = fixture(name);
        let tier = prism::driver::effect_strategy_on(&source(&path), root, &cfg)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(tier, expected, "{name}");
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
    for (label, opt) in crate::LEVELS {
        let cfg = crate::configured(opt, true);
        let tag = format!("finally-{label}");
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
    ("buffer_write", &["cleanup 3", "caught 3", "after 3"]),
    ("buffer_local", &["cleanup 3", "caught 3", "after 3"]),
    (
        "delayed",
        &[
            "save", "inner", "outer", "outside", "resume", "return", "inner", "outer", "42",
            "resume", "return", "inner", "outer", "42",
        ],
    ),
    (
        "parked",
        &[
            // Already buffered.
            "segment",
            "return",
            "segment",
            "7",
            // Normal wake.
            "park",
            "segment",
            "parent",
            "return",
            "segment",
            "owner",
            "42",
            // Repeated cancellation.
            "park",
            "segment",
            "parent",
            "cancelled",
            "segment",
            "owner",
            "0",
            // A failing parent cancels the child before the owner exits.
            "park",
            "segment",
            "parent",
            "cancelled",
            "segment",
            "owner",
            "-1",
        ],
    ),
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
    let configs = crate::LEVELS.map(|(label, opt)| (label, crate::configured(opt, true)));
    let points = configs.each_ref().map(|(label, config)| (*label, config));
    for (name, _) in ABANDONMENT {
        let path = fixture(name);
        crate::tier_cross::diff_survivors(&path, &source(&path), &roots, &points)
            .unwrap_or_else(|error| panic!("{error}"));
    }
}
