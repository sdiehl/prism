mod expect;
mod phase;
mod state;
mod walk;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::marker::PhantomData;

use prism_common::sym::Sym;
use prism_common::worklist::Stack;

use super::super::{CoreFnSig, CoreType, TypedCoreFn};
use super::{CoreViolation, VerifyEnv};
use state::ReuseShell;

pub use phase::TypedCorePhase;

/// Check all stored Core judgments without inference or unification.
///
/// # Errors
/// Returns every independently observed violation. Errors at a parent whose
/// premise is already invalid may be omitted to avoid cascading diagnostics.
pub(in crate::core::typed) fn check_functions<P: TypedCorePhase>(
    functions: &[TypedCoreFn],
    env: &VerifyEnv,
    replacements: Option<&[bool]>,
) -> Result<(), Vec<CoreViolation>> {
    // Only the ownership of the original assembly and an immutable environment
    // permit a subset check. Every body still sees the complete signature table.
    if let Some(changed) = replacements {
        assert_eq!(functions.len(), changed.len());
        if !changed.contains(&true) {
            return Ok(());
        }
    }
    let mut globals = BTreeMap::new();
    let mut duplicate_globals = BTreeSet::new();
    for function in functions {
        if globals.insert(function.name(), function.sig()).is_some() {
            duplicate_globals.insert(function.name());
        }
    }

    let mut violations = Vec::new();
    let mut stack = Stack::new();
    for (index, function) in functions.iter().enumerate() {
        if replacements.is_some_and(|changed| !changed[index]) {
            continue;
        }
        let mut checker = Checker::<P>::new(function.name(), env, &globals);
        if duplicate_globals.contains(&function.name()) {
            checker.fail(super::Violation::DuplicateGlobal);
        }
        stack.enter(|stk| checker.function(stk, function)).finish();
        violations.extend(checker.violations);
    }

    if violations.is_empty() {
        Ok(())
    } else {
        Err(violations)
    }
}

struct Checker<'a, P> {
    function: Sym,
    env: &'a VerifyEnv,
    globals: &'a BTreeMap<Sym, &'a CoreFnSig>,
    // Each binding records the suspension depth it was introduced at, so a
    // reference from a deeper depth is known to read a closure capture slot.
    locals: BTreeMap<Sym, Vec<(CoreType, usize)>>,
    thunk_depth: usize,
    // Linear-resource state, tracked by whole-map snapshot on purpose: a
    // suspension checks its walk against the pre-state to detect a captured
    // token or freed shell, and a branch join merges the per-arm states, so
    // the snapshots are compared and merged as values, not merely restored
    // (which is why this is not the RC inserter's undo-replay scope map).
    // Entries exist only for reuse tokens live in the enclosing scope, so a
    // snapshot is almost always a clone of an empty map.
    token_uses: BTreeMap<Sym, Vec<u8>>,
    token_capacities: BTreeMap<Sym, Vec<usize>>,
    reuse_shells: BTreeMap<Sym, Vec<ReuseShell>>,
    allowed_types: BTreeSet<Sym>,
    allowed_rows: BTreeSet<Sym>,
    path: Vec<Cow<'static, str>>,
    violations: Vec<CoreViolation>,
    phase: PhantomData<P>,
}
