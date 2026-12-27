// The differential gate for the Prism-side layout pass. The compiler's `lex`
// pipeline (raw tokens plus the offside layout) stays authoritative; each
// committed `prism-syntax-tokens-v1` artifact embeds both the exact source text
// and that authoritative post-layout token stream (`parse`). The harness
// `tests/fixtures/syntax/consumers/layout_check.pr` decodes an artifact, re-lays
// the embedded text with `Syntax.Layout.layout`, and reports whether the Prism
// pass reproduces every post-layout token (wire kind, byte span, and decoded
// value), including the virtual block delimiters. This test asserts that
// verdict: a divergence is a failure, not a silent fallback.

use crate::fixtures::{fixture_dir, syntax_verdict, SYNTAX_DIR};
use prism::DumpPhase;

use super::fixture_stems;

const HARNESS: &str = "consumers/layout_check.pr";

// Every committed syntax-tokens stem: the layout pass must reproduce the
// post-layout stream of all of them, interpolation and declaration bodies
// included.
const STEMS: [&str; 11] = [
    "classes",
    "contracts",
    "decls",
    "effects",
    "exprs",
    "interp",
    "numerals",
    "patterns",
    "roundtrip",
    "stable",
    "types",
];

fn assert_clean(stem: &str) {
    let out = syntax_verdict(stem, HARNESS, DumpPhase::SyntaxTokens);
    assert!(
        out.starts_with("ok "),
        "{stem}: Prism layout diverged from the compiler's parse stream: {out}"
    );
}

macro_rules! layout_gate {
    ($($name:ident => $stem:literal),+ $(,)?) => {
        $(#[test]
        fn $name() {
            assert_clean($stem);
        })+
    };
}

layout_gate! {
    layout_classes => "classes",
    layout_contracts => "contracts",
    layout_decls => "decls",
    layout_effects => "effects",
    layout_exprs => "exprs",
    layout_interp => "interp",
    layout_numerals => "numerals",
    layout_patterns => "patterns",
    layout_roundtrip => "roundtrip",
    layout_stable => "stable",
    layout_types => "types",
}

// Every syntax-tokens artifact (bar the wrong-schema fixture) is covered by the
// layout gate, so a new corpus file cannot slip past it.
#[test]
fn layout_covers_every_stem() {
    let found = fixture_stems(&fixture_dir(SYNTAX_DIR), ".syntax-tokens.json", "mismatch");

    let mut expected: Vec<String> = STEMS.iter().map(ToString::to_string).collect();
    expected.sort_unstable();

    assert_eq!(
        found, expected,
        "syntax-tokens fixtures and the layout-gate stem list have drifted apart"
    );
}
