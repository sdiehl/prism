//! Versioned canonical spelling used to compare checker output.
//!
//! Rust and the self-hosted checker compare schemes as strings under this
//! contract:
//!
//! - Input is the stable `tc-facts` scheme spelling.
//! - A single leading `forall` is alpha-normalized by renaming its binders to
//!   `$0`, `$1`, and so on in first-use order at identifier boundaries.
//! - A spelling with no leading `forall` is already canonical.
//!
//! The bootstrap protocol and parity fixture pin both implementations. Changes
//! require a [`SCHEME_CANON_CONTRACT`] bump in both checkers.

use std::collections::HashMap;

use prism_common::format::FormatTag;

/// Version identifier for the canonical scheme spelling.
///
/// Stamped into the bootstrap report and demanded of the shadow checker's
/// protocol header, so a drifted normalization is rejected.
pub const SCHEME_CANON_CONTRACT: FormatTag = FormatTag::new("prism-scheme-canon-v2");

const FORALL_PREFIX: &str = "forall ";
const BINDER_BODY_SEPARATOR: &str = ". ";

/// Normalize a stable type spelling to the canonical scheme contract.
#[must_use]
pub fn canonical_scheme(scheme: &str) -> String {
    let Some(rest) = scheme.strip_prefix(FORALL_PREFIX) else {
        return scheme.to_owned();
    };
    let Some((binders, body)) = rest.split_once(BINDER_BODY_SEPARATOR) else {
        return scheme.to_owned();
    };
    // Allocation order differs across solvers. Preserve sharing and unused
    // binders while numbering each reference on its first occurrence.
    let mut names: HashMap<_, Option<String>> = binders
        .split_whitespace()
        .map(|name| (name, None))
        .collect();
    let mut next = 0;
    let mut normalized = String::with_capacity(body.len());
    let mut start = 0;
    for (end, separator) in body
        .char_indices()
        .filter(|(_, ch)| !(ch.is_ascii_alphanumeric() || matches!(ch, '_' | '$')))
        .chain(std::iter::once((body.len(), '\0')))
    {
        let token = &body[start..end];
        if let Some(slot) = names.get_mut(token) {
            let reference = slot.get_or_insert_with(|| {
                let label = format!("${next}");
                next += 1;
                label
            });
            normalized.push_str(reference);
        } else {
            normalized.push_str(token);
        }
        if end < body.len() {
            normalized.push(separator);
            start = end + separator.len_utf8();
        }
    }
    let canonical_binders = (0..names.len())
        .map(|index| format!("${index}"))
        .collect::<Vec<_>>()
        .join(" ");
    format!("forall {canonical_binders}. {normalized}")
}

#[cfg(test)]
mod tests {
    use super::canonical_scheme;

    // The committed golden for contract v2: representative spellings and their
    // exact canonical forms. A diff here is a contract change and requires a
    // version bump on both the Rust and shadow-checker sides.
    #[test]
    fn golden_canonical_spellings() {
        let golden = [
            ("Int", "Int"),
            ("(Int) -> Bool", "(Int) -> Bool"),
            ("forall a. (a) -> a", "forall $0. ($0) -> $0"),
            (
                "forall a b. (a, Maybe(b)) -> a",
                "forall $0 $1. ($0, Maybe($1)) -> $0",
            ),
            (
                "forall a e. (a) -> Unit ! {IO | e}",
                "forall $0 $1. ($0) -> Unit ! {IO | $1}",
            ),
            (
                "forall e a. ((a) -> a ! {Tick, e}, a) -> a ! {Tick, e}",
                "forall $0 $1. (($0) -> $0 ! {Tick, $1}, $0) -> $0 ! {Tick, $1}",
            ),
            (
                "forall a. (List(a), (a) -> Bool) -> List(a)",
                "forall $0. (List($0), ($0) -> Bool) -> List($0)",
            ),
        ];
        for (input, expected) in golden {
            assert_eq!(canonical_scheme(input), expected, "for input {input:?}");
        }
    }

    // Canonicalization is a projection: applying it twice is applying it once.
    // The live-report counterpart (every `rust` fact in a bootstrap report is
    // its own canonical form) rides `tests/bootstrap.rs`.
    #[test]
    fn canonicalization_is_idempotent() {
        let spellings = [
            "Int",
            "(Int) -> Bool",
            "forall a b. (a, Maybe(b)) -> a",
            "forall a e. (a) -> Unit ! {IO | e}",
            "forall e a. ((a) -> a ! {Tick, e}, a) -> a ! {Tick, e}",
            "forall $0. ($0) -> $0",
        ];
        for spelling in spellings {
            let once = canonical_scheme(spelling);
            assert_eq!(canonical_scheme(&once), once, "for input {spelling:?}");
        }
    }

    // Alpha-variant inputs collapse to one canonical form; binder names cannot
    // leak into the contract.
    #[test]
    fn binder_names_are_erased() {
        let variants = [
            "forall a b. (a, Maybe(b)) -> a",
            "forall x y. (x, Maybe(y)) -> x",
            "forall y x. (x, Maybe(y)) -> x",
            "forall t0 t1. (t0, Maybe(t1)) -> t0",
        ];
        let expected = "forall $0 $1. ($0, Maybe($1)) -> $0";
        for variant in variants {
            assert_eq!(canonical_scheme(variant), expected, "for input {variant:?}");
        }
    }

    #[test]
    fn first_use_preserves_sharing_and_unused_binders() {
        assert_ne!(
            canonical_scheme("forall a b. (a, b) -> a"),
            canonical_scheme("forall a b. (a, b) -> b")
        );
        assert_ne!(
            canonical_scheme("forall a b. (a) -> a"),
            canonical_scheme("forall a. (a) -> a")
        );
    }

    // Replacement happens only at identifier-token boundaries: a binder that is
    // a prefix, suffix, or infix of another token never rewrites it.
    #[test]
    fn replacement_respects_token_boundaries() {
        assert_eq!(
            canonical_scheme("forall a. (Va, aV, a_a, a1) -> a"),
            "forall $0. (Va, aV, a_a, a1) -> $0"
        );
    }
}
