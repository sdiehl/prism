//! The embedded standard library: curated `Data.*` modules resolve
//! like any import from the in-binary stdlib root, the always-on prelude opens
//! them with glob imports, and a glob import (`import M (..)`) brings every
//! export into unqualified scope.

use std::path::Path;

use indoc::indoc;
use prism::{check, interpret, with_prelude};

const RECURSION_LAWS: &str = include_str!("../stdlib_fixtures/recursion_laws.pr");

fn out(src: &str) -> String {
    let run = interpret(&with_prelude(src)).expect("resolves and runs");
    run.out.iter().fold(String::new(), |mut s, v| {
        s.push_str(&v.show());
        s.push('\n');
        s
    })
}

fn err(src: &str) -> String {
    check(&with_prelude(src))
        .expect_err("should fail")
        .to_string()
}

#[test]
fn prelude_opens_stdlib_unqualified() {
    // Names that now live in `Data.*` modules stay available without an import,
    // because the prelude glob-opens them.
    assert_eq!(
        out("fn main() = print(sum(map(\\(x) -> x * 2, [1, 2, 3])))"),
        "12\n"
    );
    assert_eq!(
        out("fn main() = print(starts_with(\"he\", \"hello\"))"),
        "true\n"
    );
}

#[test]
fn stdlib_module_is_importable_qualified() {
    // The same module is reachable as an explicit qualified import.
    assert_eq!(
        out("import Data.Foldable\nfn main() = print(Data.Foldable.sum([4, 5, 6]))"),
        "15\n"
    );
}

#[test]
fn persistent_collections_and_guest_language() {
    for source in [
        include_str!("../stdlib_fixtures/analysis_laws.pr"),
        include_str!("../stdlib_fixtures/scopes.pr"),
        include_str!("../stdlib_fixtures/traversal.pr"),
        include_str!("../stdlib_fixtures/unification.pr"),
        include_str!("../stdlib_fixtures/collection_laws.pr"),
        include_str!("../stdlib_fixtures/guest_language.pr"),
    ] {
        assert_eq!(out(source), "true\n");
    }
}

// The filesystem libraries against a tree held in memory: glob matching,
// discovery order, and what a temporary scope and an atomic replacement leave
// behind when the producer fails or the scope is abandoned.
#[test]
fn globs_discovery_and_scoped_storage_hold_in_memory() {
    for source in [
        include_str!("../stdlib_fixtures/glob.pr"),
        include_str!("../stdlib_fixtures/filesystem.pr"),
    ] {
        assert_eq!(out(source), "true\n");
    }
}

// The TOML reader over every value form and table header the format has, and
// each refusal with the position a reader would point at.
#[test]
fn toml_documents_read_or_refuse_with_a_position() {
    assert_eq!(out(include_str!("../stdlib_fixtures/toml.pr")), "true\n");
}

// The manifest editor over each way a `config()` can hold its dependencies:
// the bytes it changes when the list is written in place, and its reason when
// the list is computed.
#[test]
fn a_manifest_gains_a_dependency_or_is_left_alone() {
    assert_eq!(
        out(include_str!("../stdlib_fixtures/project_edit.pr")),
        "true\n"
    );
}

#[test]
fn control_recursion_laws_effects_and_order_hold() {
    assert_eq!(
        out(RECURSION_LAWS),
        indoc! {r#"
            tree structural laws: OK, passed 100 tests.
            term structural laws: OK, passed 100 tests.
            materialized cata-ana equals hylo: OK, passed 100 tests.
            true
            (5, ["a", "branch", "b", "c"])
            true
        "#}
    );
}

#[test]
fn data_pretty_layout_is_deterministic_and_preserves_invariants() {
    let nested = include_str!("../fixtures/programs/unformatted/stdlib/nested.pr");
    assert_eq!(
        out(nested),
        r"call(one two)
call(
  one
  two
)
"
    );

    let hardline = r#"import Data.Pretty as P
fn main() =
  println(
    P.render(
      80,
      P.group(P.cat(P.text("left"), P.cat(P.hardline(), P.text("right")))),
    ),
  )
"#;
    assert_eq!(out(hardline), "left\nright\n");

    let unicode = r#"import Data.Pretty as P
fn main() =
  println(
    P.render(
      3,
      P.group(P.cat(P.text("λ"), P.cat(P.line(), P.text("x")))),
    ),
  )
"#;
    assert_eq!(out(unicode), "λ x\n");

    let negative_nest = r#"import Data.Pretty as P
fn main() =
  println(P.render(1, P.nest(-4, P.sep([P.text("a"), P.text("b")]))))
"#;
    assert_eq!(out(negative_nest), "a\nb\n");

    let braces = r#"import Data.Pretty as P
fn main() = println(P.render(80, P.braces(P.text("x"))))
"#;
    assert_eq!(out(braces), "{x}\n");
}

#[test]
fn stdlib_selective_import() {
    assert_eq!(
        out("import Data.List (reverse)\nfn main() = print(reverse([1, 2, 3]))"),
        "[3, 2, 1]\n"
    );
}

#[test]
fn stdlib_alias_import() {
    assert_eq!(
        out("import Data.Map as M\nfn main() = print(M.map_size(M.map_insert(1, 2, M.map_empty)))"),
        "1\n"
    );
}

#[test]
fn glob_import_opens_all_exports() {
    // `import M (..)` is the unqualified-everything form the prelude uses; a user
    // can spell it too.
    let src = r"import Data.Map (..)
fn main() = print(map_size(map_insert(1, 10, map_insert(2, 20, map_empty))))";
    assert_eq!(out(src), "2\n");
}

#[test]
fn prelude_makes_stdlib_qualifier_available() {
    // The prelude opens the stdlib, so its modules are reachable qualified even
    // without the user importing them.
    assert_eq!(
        out("fn main() = print(Data.Foldable.sum([1, 2, 3]))"),
        "6\n"
    );
}

#[test]
fn unknown_module_qualifier_errors() {
    assert!(err("fn main() = print(Data.Nope.thing(1))").contains("Data.Nope"));
}

#[test]
fn project_module_can_import_stdlib() {
    // A non-root module reaches stdlib functions through an explicit import,
    // exercising cross-module resolution against the embedded stdlib root.
    let base = Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/stdlib_fixtures"
    ));
    let run = prism::interpret_at(
        &with_prelude("import Helper\nfn main() = print(Helper.total([1,2,3,4]))"),
        base,
    )
    .expect("resolves and runs");
    assert_eq!(run.out[0].show(), "10");
}
