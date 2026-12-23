use crate::support::idempotent_format as fmt;
// A module's imports are its header. An import written below a declaration is
// lifted to the end of the leading import block, or above the first declaration
// when there is none, and the comment written directly above it moves with it.

#[test]
fn a_late_import_joins_the_leading_block() {
    let src = r"-- | Module doc.

import Data.Maybe (..)

-- | Why.
pub type E = A | B deriving (Eq, Show)

-- | Lists.
import Data.List (append, reverse)

fn f() = 1
";
    let want = r"-- | Module doc.

import Data.Maybe (..)
-- | Lists.
import Data.List (append, reverse)

-- | Why.
pub type E = A | B deriving (Eq, Show)

fn f() = 1
";
    assert_eq!(fmt(src), want);
}

#[test]
fn a_late_import_with_no_leading_block_goes_above_the_first_declaration() {
    let src = r"-- | Module doc.

-- | Doc of f.
fn f() = 1

import Data.List (reverse)

fn g() = reverse([1])
";
    let want = r"-- | Module doc.

import Data.List (reverse)

-- | Doc of f.
fn f() = 1

fn g() = reverse([1])
";
    assert_eq!(fmt(src), want);
}

#[test]
fn long_named_reexports_pack_names_and_preserve_aliases() {
    let src = "pub import Elaborate.Derive as D (Spec, Derived, methods_of, visitors_of, imported_specs, derive_specs, derive_body)\n";
    let want = "pub import Elaborate.Derive as D (
  Spec, Derived, methods_of, visitors_of, imported_specs, derive_specs,
  derive_body
)
";
    assert_eq!(fmt(src), want);
    assert_eq!(fmt("import Foo (bar, baz)\n"), "import Foo (bar, baz)\n");
}

#[test]
fn reexports_keep_interior_comments_and_visibility() {
    let src = "pub import Foo (
  abc, -- keep this
  def
)
";
    assert_eq!(fmt(src), src);
}
