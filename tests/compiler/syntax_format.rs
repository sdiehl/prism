// The differential gate for the library formatter. The compiler's own
// formatter stays authoritative: the harness
// `tests/fixtures/syntax/consumers/format_check.pr` runs `Syntax.Format.format`
// over a fixture source, and this test compares the result byte for byte with
// `prism::format` on the same text. The harness also reports on the unparser,
// which must print a parsed tree to text that is a fixed point of itself and
// already canonical to the formatter.

use crate::fixtures::{fixture_dir, read, run_harness, SYNTAX_DIR};

use super::fixture_stems;

const HARNESS: &str = "consumers/format_check.pr";
const UNPARSE_OK: &str = "unparse: ok";

// Every well-formed syntax fixture source.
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

fn assert_parity(stem: &str) {
    let dir = fixture_dir(SYNTAX_DIR);
    let source = dir.join(format!("{stem}.pr"));
    let out = run_harness(&dir.join(HARNESS), &source);
    let (verdict, formatted) = out.split_once('\n').unwrap_or((out.as_str(), ""));
    assert_eq!(verdict, UNPARSE_OK, "{stem}: unparser verdict");
    let expected = prism::format(&read(&source)).expect("fixture formats");
    assert_eq!(
        formatted, expected,
        "{stem}: library formatter diverged from the compiler's formatter"
    );
}

macro_rules! format_gate {
    ($($name:ident => $stem:literal),+ $(,)?) => {
        $(#[test]
        fn $name() {
            assert_parity($stem);
        })+
    };
}

format_gate! {
    format_classes => "classes",
    format_contracts => "contracts",
    format_decls => "decls",
    format_effects => "effects",
    format_exprs => "exprs",
    format_interp => "interp",
    format_numerals => "numerals",
    format_patterns => "patterns",
    format_roundtrip => "roundtrip",
    format_stable => "stable",
    format_types => "types",
}

// Every fixture source that parses is in the stem list, so a new corpus file
// cannot slip past the differential gate.
#[test]
fn format_covers_every_stem() {
    let found = fixture_stems(&fixture_dir(SYNTAX_DIR), ".pr", "malformed");
    let expected: Vec<String> = STEMS.iter().map(|s| (*s).to_string()).collect();
    assert_eq!(found, expected);
}
