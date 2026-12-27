//! Multi-module resolution: qualified, selective, and aliased imports;
//! private-name namespacing, canonical disjoint namespaces, and the scoping
//! rules that let modules share a short name.

use std::path::Path;

use prism::{check_at, interpret_at, with_prelude};
use rstest::rstest;

fn base() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/modules"))
}

fn out(src: &str) -> String {
    let run = interpret_at(&with_prelude(src), base()).expect("should resolve and run");
    run.out.iter().fold(String::new(), |mut s, v| {
        s.push_str(&v.show());
        s.push('\n');
        s
    })
}

fn err(src: &str) -> String {
    check_at(&with_prelude(src), base())
        .expect_err("should fail to resolve")
        .to_string()
}

#[derive(Clone, Copy, Debug)]
enum RunCase {
    QualifiedImport,
    SelectiveImport,
    Alias,
    QualifiedConstructor,
    PrivateExportedWrapper,
    SelectiveSynonym,
    QualifiedSynonym,
    QualifiedNewtype,
    OpaqueExports,
    DottedModulePath,
    FullPathQualifier,
    SharedNamesQualified,
    RootDefinitionShadowsImport,
    PubImportReexportsQualified,
    PubImportSelectivelyImportable,
    PubImportAllReexportsEverything,
    ReexportsChain,
    ImportOutranksPreludeGlob,
    SiblingsShareShortNameQualified,
    SiblingsShareShortNameUnusedOk,
}

impl RunCase {
    const fn src(self) -> &'static str {
        match self {
            Self::QualifiedImport => "import Math\nfn main() = print(Math.square(Math.bump(3)))",
            Self::SelectiveImport => "import Math (square)\nfn main() = print(square(5))",
            Self::Alias => "import Math as M\nfn main() = print(M.square(6))",
            Self::QualifiedConstructor => {
                "import Shape\nfn main() = print(Shape.area(Shape.Circle(4)))"
            }
            Self::PrivateExportedWrapper => "import Box\nfn main() = print(Box.make(7))",
            Self::SelectiveSynonym => {
                r"import Pairs (Pair, mk)
fn snd(p : Pair(Int)) : Int = match p of { (a, b) => b }
fn main() = print(snd(mk(4)))"
            }
            Self::QualifiedSynonym => {
                "import Pairs\nfn main() = match Pairs.mk(9) of { (a, b) => print(a) }"
            }
            Self::QualifiedNewtype => {
                "import Ids\nfn main() = print(Ids.same(Ids.UserId(3), Ids.mk(3)))"
            }
            Self::OpaqueExports => {
                r"import Stack
fn main() =
  let s = Stack.push(5, Stack.empty())
  print(Stack.top(s) == Stack.top(Stack.push(5, Stack.empty())))"
            }
            Self::DottedModulePath => "import Geo.Util\nfn main() = print(Util.one())",
            Self::FullPathQualifier => "import Geo.Util\nfn main() = print(Geo.Util.one())",
            Self::SharedNamesQualified => {
                r"import Apple
import Banana
fn main() = print(Apple.dup() + Banana.dup())"
            }
            Self::RootDefinitionShadowsImport => {
                r"import Math
fn square(x : Int) : Int = x
fn main() = print(square(5))"
            }
            Self::PubImportReexportsQualified => {
                "import Facade\nfn main() = print(Facade.square(5))"
            }
            Self::PubImportSelectivelyImportable => {
                "import Facade (square)\nfn main() = print(square(6))"
            }
            Self::PubImportAllReexportsEverything => {
                "import FacadeAll\nfn main() = print(FacadeAll.bump(3))"
            }
            Self::ReexportsChain => "import Facade2\nfn main() = print(Facade2.square(7))",
            // A module may export short names the prelude also opens; the
            // importer's own import outranks the prelude's glob, so `map` here is
            // Walk's one-argument one, not `Data.List.map`.
            Self::ImportOutranksPreludeGlob => {
                "import Walk (..)\nfn main() = print(apply(fresh, 7) + children(1) + map(10))"
            }
            // Two sibling modules exporting the same short name coexist. Only the
            // uses that need it have to say which module they mean.
            Self::SiblingsShareShortNameQualified => {
                r"import Walk (..)
import Rename (..)
fn main() = print(Walk.children(1) + Rename.children(1) + rename(0) + fresh(1))"
            }
            // The overlap alone is not an error: nothing refers to `children` bare.
            Self::SiblingsShareShortNameUnusedOk => {
                r"import Walk (..)
import Rename (..)
fn main() = print(rename(fresh(0)))"
            }
        }
    }

    const fn want(self) -> &'static str {
        match self {
            Self::QualifiedImport | Self::QualifiedConstructor => "16\n",
            Self::SelectiveImport | Self::PubImportReexportsQualified => "25\n",
            Self::Alias | Self::PubImportSelectivelyImportable => "36\n",
            Self::PrivateExportedWrapper => "7\n",
            Self::DottedModulePath | Self::FullPathQualifier => "1\n",
            Self::SelectiveSynonym | Self::PubImportAllReexportsEverything => "4\n",
            Self::QualifiedSynonym => "9\n",
            Self::QualifiedNewtype | Self::OpaqueExports => "true\n",
            Self::SharedNamesQualified => "3\n",
            Self::RootDefinitionShadowsImport => "5\n",
            Self::ReexportsChain => "49\n",
            Self::ImportOutranksPreludeGlob => "19\n",
            Self::SiblingsShareShortNameQualified => "114\n",
            Self::SiblingsShareShortNameUnusedOk => "101\n",
        }
    }
}

#[rstest]
fn module_programs_resolve_and_run(
    #[values(
        RunCase::QualifiedImport,
        RunCase::SelectiveImport,
        RunCase::Alias,
        RunCase::QualifiedConstructor,
        RunCase::PrivateExportedWrapper,
        RunCase::SelectiveSynonym,
        RunCase::QualifiedSynonym,
        RunCase::QualifiedNewtype,
        RunCase::OpaqueExports,
        RunCase::DottedModulePath,
        RunCase::FullPathQualifier,
        RunCase::SharedNamesQualified,
        RunCase::RootDefinitionShadowsImport,
        RunCase::PubImportReexportsQualified,
        RunCase::PubImportSelectivelyImportable,
        RunCase::PubImportAllReexportsEverything,
        RunCase::ReexportsChain,
        RunCase::ImportOutranksPreludeGlob,
        RunCase::SiblingsShareShortNameQualified,
        RunCase::SiblingsShareShortNameUnusedOk
    )]
    case: RunCase,
) {
    assert_eq!(out(case.src()), case.want(), "{case:?}");
}

#[derive(Clone, Copy, Debug)]
enum RejectCase {
    PrivateSelectiveImport,
    OpaqueConstructorHidden,
    OpaqueConstructorUnmatchable,
    SharedNameUnqualified,
    SelectiveImportIsolation,
    QualifiedPrivateName,
    UnqualifiedAmbiguity,
    PlainImportDoesNotReexport,
    SelectiveImportMissingName,
    UnknownQualifier,
    UnimportedModule,
    SiblingAmbiguityNamesOwners,
}

impl RejectCase {
    const fn src(self) -> &'static str {
        match self {
            Self::PrivateSelectiveImport => "import Box (unwrap)\nfn main() = print(0)",
            Self::OpaqueConstructorHidden => {
                "import Stack\nfn main() = print(Stack.top(Stack.Push(9, Stack.empty())))"
            }
            Self::OpaqueConstructorUnmatchable => {
                r"import Stack
fn main() = match Stack.empty() of { Stack.Empty => print(0), _ => print(1) }"
            }
            Self::SharedNameUnqualified => {
                r"import Apple
import Banana
fn main() = print(dup())"
            }
            Self::SelectiveImportIsolation => "import Math (square)\nfn main() = print(bump(1))",
            Self::QualifiedPrivateName => "import Math\nfn main() = print(Math.helper(1))",
            Self::UnqualifiedAmbiguity => {
                r"import LibA (map)
import LibB (map)
fn main() = print(map(1))"
            }
            Self::PlainImportDoesNotReexport => {
                "import PlainFacade\nfn main() = print(PlainFacade.square(5))"
            }
            Self::SelectiveImportMissingName => "import Math (nope)\nfn main() = print(0)",
            Self::UnknownQualifier => "import Math\nfn main() = print(Nope.square(1))",
            Self::UnimportedModule => "import Missing\nfn main() = print(0)",
            // The overlap is only an error where it is used bare, and the report
            // names the modules offering it.
            Self::SiblingAmbiguityNamesOwners => {
                r"import Walk (..)
import Rename (..)
fn main() = print(children(1))"
            }
        }
    }

    const fn needle(self) -> &'static str {
        match self {
            Self::PrivateSelectiveImport => "does not export `unwrap`",
            Self::OpaqueConstructorHidden => "does not export `Push`",
            Self::OpaqueConstructorUnmatchable => "does not export `Empty`",
            Self::SharedNameUnqualified | Self::SelectiveImportIsolation => "unbound variable",
            Self::QualifiedPrivateName => "does not export `helper`",
            Self::UnqualifiedAmbiguity => "`map` is ambiguous",
            Self::PlainImportDoesNotReexport => "does not export `square`",
            Self::SelectiveImportMissingName => "does not export `nope`",
            Self::UnknownQualifier => "Nope",
            Self::UnimportedModule => "Missing",
            Self::SiblingAmbiguityNamesOwners => {
                "`children` is ambiguous: exported by Walk and Rename; qualify the reference"
            }
        }
    }
}

#[rstest]
fn module_programs_reject_with_expected_surface(
    #[values(
        RejectCase::PrivateSelectiveImport,
        RejectCase::OpaqueConstructorHidden,
        RejectCase::OpaqueConstructorUnmatchable,
        RejectCase::SharedNameUnqualified,
        RejectCase::SelectiveImportIsolation,
        RejectCase::QualifiedPrivateName,
        RejectCase::UnqualifiedAmbiguity,
        RejectCase::PlainImportDoesNotReexport,
        RejectCase::SelectiveImportMissingName,
        RejectCase::UnknownQualifier,
        RejectCase::UnimportedModule,
        RejectCase::SiblingAmbiguityNamesOwners
    )]
    case: RejectCase,
) {
    let e = err(case.src());
    assert!(e.contains(case.needle()), "{case:?}: {e}");
}

fn warnings(src: &str) -> Vec<String> {
    check_at(&with_prelude(src), base())
        .expect("should type check")
        .reports
        .warnings
        .iter()
        .map(|warning| warning.msg.clone())
        .collect()
}

#[test]
fn type_local_instance_is_not_an_orphan() {
    // Stack derives Eq in its own module, anchored to the type: no warning.
    let ws = warnings("import Stack\nfn main() = print(0)");
    assert!(!ws.iter().any(|w| w.contains("orphan")), "{ws:?}");
}

#[test]
fn instance_far_from_class_and_type_warns_orphan() {
    // `Orphan` defines Eq(Widget) but owns neither Eq (prelude) nor Widget (Typ).
    let ws = warnings("import Orphan\nfn main() = print(0)");
    assert!(
        ws.iter().any(|w| w.contains("orphan instance `weq`")),
        "{ws:?}"
    );
}

#[test]
fn overlap_across_modules_is_coherence_error() {
    // Two independently-authored Eq(Widget) instances assembled into one program:
    // coherence forbids silent ambiguity, so it is a definition-site error unless
    // the importer designates a canonical one (the open-world "importer decides").
    let e = err(r"import Orphan
import OrphanB
fn main() = print(0)");
    assert!(
        e.contains("instances for") && e.contains("canonical"),
        "{e}"
    );
}

#[test]
fn user_definition_shadows_the_prelude_instead_of_replacing_it() {
    // The prelude's `even` is `mod(n, 2) == 0`. A user `mod` used to be the same
    // symbol as the prelude's and captured that call, so `even(4)` answered
    // `false`. The user's definition now shadows rather than replaces: the
    // prelude keeps calling its own.
    assert_eq!(
        out("fn mod(a, b) = 999\nfn main() = print(even(4))"),
        "true\n"
    );
}

#[test]
fn a_shadowing_definition_still_wins_at_the_users_own_use_sites() {
    assert_eq!(
        out("fn mod(a, b) = 999\nfn main() = print(mod(7, 2))"),
        "999\n"
    );
}

#[test]
fn list_sugar_outside_the_users_file_keeps_the_preludes_list() {
    // `a :: b` and `[a, b]` spell no constructor for resolution to rewrite, so
    // under a user `List` the library's sugar built the user's type and failed
    // against its own signatures. The user's sugar still builds the user's.
    assert_eq!(
        out(r#"type List(a) = Nil | Cons(a, List(a))
fn len(xs) =
  match xs of
    [] => 0
    _ :: rest => 1 + len(rest)
fn main() =
  print(len(1 :: 2 :: []))
  print(str_join("-", split(32, "a b c")) == "a-b-c")"#),
        "2\ntrue\n"
    );
}

#[test]
fn an_unshadowed_prelude_name_is_reachable_unqualified() {
    assert_eq!(out("fn main() = print(mod(7, 2))"), "1\n");
}

#[test]
fn canonical_designation_resolves_cross_module_overlap() {
    // The importer breaks the tie with a canonical binding; the program checks.
    let ws = warnings(
        r"import Typ (Widget)
import Orphan
import OrphanB
canonical Eq(Widget) = weq
fn main() = print(0)",
    );
    assert!(!ws.iter().any(|w| w.contains("instances for")), "{ws:?}");
}

#[test]
fn entry_bindings_do_not_replace_wired_operations() {
    assert_eq!(
        out("import Data.String (chars)
fn chr(x : Int) = x + 1
fn print(n : Int) = n + 100
fn main() = println(print(chr(0)))"),
        "101\n"
    );
}

#[test]
fn entry_list_does_not_capture_derived_or_shaped_lists() {
    assert_eq!(
        out("import Project
import Shapes (first)
type List(a) = Nil | Cons(a, List(a))
fn main() = print(first())"),
        "7\n"
    );
}

#[test]
fn bare_constructor_branch_can_take_its_parameter_from_its_sibling() {
    assert_eq!(
        out("fn pick(t : Int) =
  let choice = if t > 0 then None else Some(t)
  match choice of
    Some(n) => n
    None => 42
fn main() = print(pick(1))"),
        "42\n"
    );
}
