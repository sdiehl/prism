//! Construction authority for whole-program typed Core.
//!
//! Passes may freely assemble unchecked witnesses, but only the independent
//! whole-program verifier can mint the authoritative phase marker consumed by
//! the next compiler transition.

use std::collections::BTreeSet;
use std::marker::PhantomData;

use prism_common::sym::Sym;

use super::verify::{check_functions, CoreViolation, TypedCorePhase, VerifyEnv};
use super::{TypedComp, TypedCoreFn};
use crate::core::Core;
use crate::flags::CheckedPass;

/// Whole-program typed Core awaiting independent verification at phase `P`.
///
/// This is the honest result type for rewrites and partial SCC work: its
/// functions carry witnesses awaiting the independent whole-program check,
/// and only independent verification can promote them to the authoritative [`TypedCore`]
/// marker the next compiler transition consumes.
#[derive(Debug, PartialEq)]
pub struct UncheckedTypedCore<P> {
    fns: Vec<TypedCoreFn>,
    phase: PhantomData<fn() -> P>,
}

// Manual so a phase-generic caller can clone without requiring `P: Clone`.
impl<P> Clone for UncheckedTypedCore<P> {
    fn clone(&self) -> Self {
        Self::new(self.fns.clone())
    }
}

impl<P> UncheckedTypedCore<P> {
    /// Assemble functions without claiming that their witnesses verify.
    #[must_use]
    pub const fn new(fns: Vec<TypedCoreFn>) -> Self {
        Self {
            fns,
            phase: PhantomData,
        }
    }

    /// Inject a defect into an unchecked proposal in differential tests.
    /// The verifier and balance checker always see the actual candidate.
    #[must_use]
    #[allow(clippy::missing_const_for_fn)] // one signature with and without test hooks
    pub fn for_check(self, pass: CheckedPass, force: bool) -> Self {
        #[cfg(feature = "test-hooks")]
        if force {
            let mut functions = self.into_functions();
            match pass {
                CheckedPass::State | CheckedPass::Fusion => {
                    if let Some(first) = functions.first_mut() {
                        first.dict_arity = first.params.len() + 1;
                    }
                }
                CheckedPass::RefUpdate | CheckedPass::ArenaExit | CheckedPass::Ranges => {} // Checked after erasure.
                CheckedPass::Ownership | CheckedPass::Reuse => {
                    super::rc::inject_surplus_token(&mut functions);
                }
            }
            return Self::new(functions);
        }
        let _ = (pass, force);
        self
    }

    /// Functions in deterministic program order.
    #[must_use]
    pub fn functions(&self) -> &[TypedCoreFn] {
        &self.fns
    }

    /// Decompose an unchecked assembly for regrouping or another rewrite.
    #[must_use]
    pub fn into_functions(self) -> Vec<TypedCoreFn> {
        self.fns
    }
}

/// Independently verified whole-program typed Core at phase `P`.
///
/// There is intentionally no public `new` or `from_functions`: forgeable typed
/// nodes are valid verifier inputs, but only the independent verifier can mint this marker.
///
/// ```compile_fail
/// use prism_core::core::{TypedCore, TypedCoreFn, TypedElaborated};
/// let _ = TypedCore::<TypedElaborated>::new(Vec::<TypedCoreFn>::new());
/// ```
///
/// ```compile_fail
/// use prism_core::core::{TypedCore, TypedCoreFn, TypedElaborated};
/// let _ = TypedCore::<TypedElaborated>::from_functions(Vec::<TypedCoreFn>::new());
/// ```
///
/// ```compile_fail
/// use prism_core::core::{TypedCoreFn, TypedElaborated, UncheckedTypedCore};
/// let draft = UncheckedTypedCore::<TypedElaborated>::new(Vec::<TypedCoreFn>::new());
/// let _ = draft.erase();
/// ```
#[derive(Debug, PartialEq)]
pub struct TypedCore<P> {
    fns: Vec<TypedCoreFn>,
    phase: PhantomData<fn() -> P>,
}

// Manual so a phase-generic caller can clone without requiring `P: Clone`.
impl<P> Clone for TypedCore<P> {
    fn clone(&self) -> Self {
        Self::from_verified(self.fns.clone())
    }
}

impl<P> TypedCore<P> {
    const fn from_verified(fns: Vec<TypedCoreFn>) -> Self {
        Self {
            fns,
            phase: PhantomData,
        }
    }

    /// Functions in deterministic program order.
    #[must_use]
    pub fn functions(&self) -> &[TypedCoreFn] {
        &self.fns
    }

    /// Restrict to a subset of the verified functions without re-verification.
    ///
    /// This is not a second minting path: every retained function already
    /// carries the marker's judgment. It is sound only for a reference-closed
    /// subset (each kept body names only kept functions): checking is
    /// per-function against the table of function signatures, so dropping
    /// functions no kept body references removes no judgment a kept function
    /// depends on. The optimizer stage runner audits its input
    /// unconditionally, so a caller passing a non-closed set fails there
    /// rather than miscompiling downstream.
    #[must_use]
    pub fn retain_reachable(self, keep: &BTreeSet<Sym>) -> Self {
        Self::from_verified(
            self.fns
                .into_iter()
                .filter(|f| keep.contains(&f.name()))
                .collect(),
        )
    }

    /// Consume the proof-bearing wrapper before transforming or regrouping it.
    #[must_use]
    pub fn into_unchecked(self) -> UncheckedTypedCore<P> {
        UncheckedTypedCore::new(self.fns)
    }

    /// Consume all type/effect witnesses, yielding executable Core.
    #[must_use]
    pub fn erase(self) -> Core {
        Core {
            fns: self.fns.into_iter().map(TypedCoreFn::erase).collect(),
        }
    }
}

/// Verify a complete assembly and mint its authoritative phase marker.
///
/// `P` identifies the legal node vocabulary. The compiler transition that
/// produced the assembly remains the authority that the phase actually ran.
///
/// # Errors
/// Every independently observed invalid scope, type, effect, handler, phase,
/// ownership, or reuse judgment.
pub fn verify<P: TypedCorePhase>(
    core: UncheckedTypedCore<P>,
    env: &VerifyEnv,
) -> Result<TypedCore<P>, Vec<CoreViolation>> {
    check_functions::<P>(core.functions(), env, None)?;
    Ok(TypedCore::from_verified(core.into_functions()))
}

/// Recheck an existing authoritative value without creating another minting
/// path. Primarily useful at assertions and cache boundaries.
///
/// # Errors
/// Every independently observed invalid stored judgment.
pub fn audit<P: TypedCorePhase>(
    core: &TypedCore<P>,
    env: &VerifyEnv,
) -> Result<(), Vec<CoreViolation>> {
    check_functions::<P>(core.functions(), env, None)
}

/// A verified assembly paired with the exact environment that checked it.
/// Consuming the stage invalidates any right to skip future checks.
#[derive(Debug)]
pub struct VerifiedStage<'a, P> {
    core: TypedCore<P>,
    env: &'a VerifyEnv,
}

/// Pending body replacements. This module owns the change set. Passes have
/// no mutable access to the original functions, signatures or environment.
#[derive(Debug)]
pub struct BodyEdits<'a, P> {
    draft: UncheckedTypedCore<P>,
    changed: Vec<bool>,
    env: &'a VerifyEnv,
}

impl<'a, P: TypedCorePhase> VerifiedStage<'a, P> {
    /// Check the entire input, including duplicate globals and references.
    ///
    /// # Errors
    /// Returns all independent verifier findings.
    pub fn check(
        draft: UncheckedTypedCore<P>,
        env: &'a VerifyEnv,
    ) -> Result<Self, Vec<CoreViolation>> {
        Ok(Self {
            core: verify(draft, env)?,
            env,
        })
    }

    #[must_use]
    pub const fn core(&self) -> &TypedCore<P> {
        &self.core
    }

    #[must_use]
    pub const fn env(&self) -> &'a VerifyEnv {
        self.env
    }

    #[must_use]
    pub fn into_core(self) -> TypedCore<P> {
        self.core
    }

    pub(super) fn rewrite(
        self,
        mut replace: impl FnMut(&TypedComp) -> Option<TypedComp>,
    ) -> BodyEdits<'a, P> {
        let mut draft = self.core.into_unchecked();
        let changed = draft
            .fns
            .iter_mut()
            .map(|function| {
                if let Some(body) = replace(&function.body) {
                    function.body = body;
                    true
                } else {
                    false
                }
            })
            .collect();
        BodyEdits {
            draft,
            changed,
            env: self.env,
        }
    }
}

impl<'a, P: TypedCorePhase> BodyEdits<'a, P> {
    #[must_use]
    pub fn functions(&self) -> &[TypedCoreFn] {
        self.draft.functions()
    }

    /// Verify each replaced body in program order against all global signatures.
    ///
    /// # Errors
    /// Returns the same findings as a full check of the resulting assembly.
    pub fn verify(self) -> Result<VerifiedStage<'a, P>, Vec<CoreViolation>> {
        check_functions::<P>(self.functions(), self.env, Some(&self.changed))?;
        Ok(VerifiedStage {
            core: TypedCore::from_verified(self.draft.into_functions()),
            env: self.env,
        })
    }
}
