//! Typed effect lowering: the `Elaborated -> EffectLowered` phase transition.
//!
//! The builder preserves witnesses and independently verifies its output
//! before stamping the `EffectLowered` phase.

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;

pub mod abi;
pub mod arena;
mod bracket;
mod checks;
mod cleanup;
mod convention;
pub mod diagnostics;
mod erase_control;
mod erase_nontail;
mod erase_var;
pub mod explain;
#[cfg(test)]
pub mod fixtures;
pub mod flow;
pub mod latent;
pub mod ops;
pub mod plan;
pub mod state;
mod subtract;
pub mod trampoline;
pub mod walk;

use crate::core::effect_abi::{
    add_synthetic_ctor, EBOUNCE, EOP, EPURE, ERESUME, PEND, SDONE, SMORE, TQCONS, TQNIL,
};
use crate::core::fbip::ref_updates;
use crate::core::{arena_escape, ranges};
use crate::core::{EffectStrategy, LoweredCore, NativeSignature, OpGrades};
use crate::flags::{CheckedPass, DynFlags, EffectLowerOptions, EffectRoute, PassFuel, Proposal};
use crate::types::ty::{EffRow, Label};
use crate::types::{CtorInfo, Type};
use prism_common::sym::Sym;
use prism_syntax::error::TypedCoreEffectLoweringFailure;
use prism_syntax::names::ENTRY_POINT;

use super::inline::calls_in;
use super::specialize::specialize;
use super::specialize_support::free_comp_vars;
use super::traverse::{Rewrite, Visit};
use super::verify::{union_rows, VerifyEnv};
use super::{
    audit, verify, ArenaPrepared, CompSig, CoreInstantiation, CoreType, CoreViolation,
    EffectLowered, Elaborated, ReuseLowered, TypedBinder, TypedComp, TypedCompKind, TypedCore,
    TypedCoreFn, TypedCorePhase, TypedPattern, TypedValue, TypedValueKind, UncheckedTypedCore,
};
use diagnostics::DriftLog;
use plan::Behaviors;
pub use plan::{raw_effects, EffectPlan};

/// A verified lowering.
///
#[derive(Debug)]
pub struct TypedLowering {
    core: TypedCore<EffectLowered>,
    env: VerifyEnv,
    ctors: BTreeMap<String, CtorInfo>,
    strategy: EffectStrategy,
    cell_reason: Option<String>,
    refusal: Option<String>,
}

#[derive(Debug)]
struct LoweringFacts {
    env: VerifyEnv,
    ctors: BTreeMap<String, CtorInfo>,
    strategy: EffectStrategy,
    cell_reason: Option<String>,
    refusal: Option<String>,
}

/// A downstream pass failed, or its output did not verify under the lowering's
/// retained authority.
#[derive(Debug)]
pub enum TypedLoweringTransitionError<E> {
    /// The downstream pass returned its own failure.
    Pass(E),
    /// The pass returned a value incompatible with the retained environment or
    /// final structural stage.
    Invariant(TypedCoreEffectLoweringFailure),
}

/// A fully consumed typed lowering and the decision metadata that belongs to it.
///
/// The driver creates this through [`TypedLowering::try_erase_core`] or
/// [`TypedLowering::try_finish_core`]. Both transitions recheck the typed value
/// under its retained environment and perform the final structural validation.
#[derive(Debug)]
pub struct FinishedLowering {
    core: LoweredCore,
    ctors: BTreeMap<String, CtorInfo>,
    strategy: EffectStrategy,
}

impl FinishedLowering {
    /// Check exit results against the exact final ownership program.
    ///
    /// # Errors
    /// Strict mode rejects an exit certificate with incomplete site coverage.
    pub fn certify_arena_exits(&mut self, mode: Proposal) -> Result<usize, Sym> {
        let (facts, refused) = arena_escape::certify(&self.core, mode)?;
        self.core.4 = facts;
        Ok(refused)
    }
    /// Compute optional entry bounds on the final verified program.
    pub fn certify_ranges(&mut self, mode: Proposal) -> bool {
        let result = ranges::certify(&self.core, mode);
        let rejected = result.is_err();
        self.core.3 = result.unwrap_or_default();
        rejected
    }

    /// Attach optional ownership evidence after the driver checks RC balance.
    ///
    /// # Errors
    /// In strict mode, returns the owner of the first invalid proposal.
    pub fn certify_ref_updates(&mut self, mode: Proposal) -> Result<usize, Sym> {
        ref_updates::certify(&mut self.core, mode)
    }

    /// The validated erased program at the final lowering stage.
    #[must_use]
    pub const fn core(&self) -> &LoweredCore {
        &self.core
    }

    /// The constructor table paired with the final program.
    #[must_use]
    pub const fn constructors(&self) -> &BTreeMap<String, CtorInfo> {
        &self.ctors
    }

    /// The strategy of the verified program.
    #[must_use]
    pub const fn strategy(&self) -> EffectStrategy {
        self.strategy
    }

    /// Consume the artifact at the explicit backend boundary.
    #[must_use]
    pub fn into_core(self) -> LoweredCore {
        self.core
    }

    /// Consume the final artifact for a backend that owns both products.
    #[must_use]
    pub fn into_core_and_constructors(self) -> (LoweredCore, BTreeMap<String, CtorInfo>) {
        (self.core, self.ctors)
    }
}

impl TypedLowering {
    /// A failed verification is distinct from an ordinary construction decline.
    #[must_use]
    pub fn refusal(&self) -> Option<&str> {
        self.refusal.as_deref()
    }

    fn into_core_and_facts(self) -> (TypedCore<EffectLowered>, LoweringFacts) {
        (
            self.core,
            LoweringFacts {
                env: self.env,
                ctors: self.ctors,
                strategy: self.strategy,
                cell_reason: self.cell_reason,
                refusal: self.refusal,
            },
        )
    }

    /// The verified effect-lowered program produced by the selected strategy.
    #[must_use]
    pub const fn core(&self) -> &TypedCore<EffectLowered> {
        &self.core
    }

    /// Snapshot the verified lowered program for native artifact lookup.
    ///
    /// # Errors
    /// Returns the structural stage violations of the erased snapshot.
    pub fn native_snapshot(&self) -> Result<LoweredCore, Vec<String>> {
        erase_with_signatures(self.core.clone())
    }

    /// The verifier environment paired with [`Self::core`].
    #[must_use]
    pub const fn env(&self) -> &VerifyEnv {
        &self.env
    }

    /// The constructor table paired with [`Self::core`], including synthetics.
    #[must_use]
    pub const fn constructors(&self) -> &BTreeMap<String, CtorInfo> {
        &self.ctors
    }

    /// The strategy of the verified program.
    #[must_use]
    pub const fn strategy(&self) -> EffectStrategy {
        self.strategy
    }

    /// Rewrite the program while keeping it paired with the verifier context
    /// and lowering decision that produced it.
    ///
    /// The callback cannot replace the environment, constructors or
    /// strategy independently, so downstream passes do not need to dismantle
    /// this artifact merely to transform its Core program.
    ///
    /// # Errors
    /// Returns the callback's error, or an invariant failure when the rewritten
    /// tree does not verify under the retained environment.
    pub fn try_map_core<E>(
        self,
        rewrite: impl FnOnce(
            TypedCore<EffectLowered>,
            &VerifyEnv,
        ) -> Result<TypedCore<EffectLowered>, E>,
    ) -> Result<Self, TypedLoweringTransitionError<E>> {
        let (core, facts) = self.into_core_and_facts();
        let core = rewrite(core, &facts.env).map_err(TypedLoweringTransitionError::Pass)?;
        audit(&core, &facts.env)
            .map_err(|violations| verification_failure(&violations))
            .map_err(TypedLoweringTransitionError::Invariant)?;
        Ok(facts.with_core(core))
    }

    /// Consume the verified effect-lowered tree through canonical erasure.
    ///
    /// # Errors
    /// Returns an invariant failure if the retained typed authority or the
    /// erased structural stage no longer validates.
    pub fn try_erase_core(
        self,
    ) -> Result<FinishedLowering, TypedLoweringTransitionError<Infallible>> {
        let (core, facts) = self.into_core_and_facts();
        facts.finish(core)
    }

    /// Consume the program and its verifier authority in one final transition.
    ///
    /// The callback performs ownership and reuse lowering but returns the final
    /// typed stage. This method rechecks that stage under the retained
    /// environment, erases it, and validates the structural boundary.
    ///
    /// # Errors
    /// Returns the callback's error, or an invariant failure when its typed or
    /// erased output does not validate under the retained authority.
    pub fn try_finish_core<E>(
        self,
        finish: impl FnOnce(TypedCore<EffectLowered>, &VerifyEnv) -> Result<TypedCore<ReuseLowered>, E>,
    ) -> Result<FinishedLowering, TypedLoweringTransitionError<E>> {
        let (core, facts) = self.into_core_and_facts();
        let core = finish(core, &facts.env).map_err(TypedLoweringTransitionError::Pass)?;
        facts.finish(core)
    }
}

impl LoweringFacts {
    fn with_core(self, core: TypedCore<EffectLowered>) -> TypedLowering {
        TypedLowering {
            core,
            env: self.env,
            ctors: self.ctors,
            strategy: self.strategy,
            cell_reason: self.cell_reason,
            refusal: self.refusal,
        }
    }

    fn finish<P: TypedCorePhase, E>(
        self,
        core: TypedCore<P>,
    ) -> Result<FinishedLowering, TypedLoweringTransitionError<E>> {
        audit(&core, &self.env)
            .map_err(|violations| verification_failure(&violations))
            .map_err(TypedLoweringTransitionError::Invariant)?;
        let core = erase_with_signatures(core).map_err(|violations| {
            TypedLoweringTransitionError::Invariant(TypedCoreEffectLoweringFailure::Internal {
                msg: format!(
                    "final lowered Core failed structural validation:\n{}",
                    violations.join("\n")
                ),
            })
        })?;
        Ok(FinishedLowering {
            core,
            ctors: self.ctors,
            strategy: self.strategy,
        })
    }
}

fn erase_with_signatures<P: TypedCorePhase>(
    core: TypedCore<P>,
) -> Result<LoweredCore, Vec<String>> {
    let signatures = core
        .functions()
        .iter()
        .filter_map(|f| NativeSignature::of(f.sig()).map(|sig| (f.name(), sig)))
        .collect();

    let mut lowered = LoweredCore::validate(core.erase())?;
    lowered.1 = signatures;
    Ok(lowered)
}

fn verification_failure(violations: &[CoreViolation]) -> TypedCoreEffectLoweringFailure {
    TypedCoreEffectLoweringFailure::Verification {
        first: violations
            .first()
            .map_or_else(String::new, ToString::to_string),
        count: violations.len(),
    }
}

#[cfg(test)]
mod transition_tests {
    use std::collections::BTreeMap;

    use prism_common::sym::Sym;
    use prism_syntax::error::TypedCoreEffectLoweringFailure;
    use prism_syntax::names::ENTRY_POINT;

    use crate::core::EffectStrategy;
    use crate::types::ty::EffRow;
    use crate::types::Type;

    use super::super::{
        verify, CompSig, ConstructorSig, CoreFnSig, CoreType, EffectLowered, ReuseLowered,
        TypedComp, TypedCompKind, TypedCore, TypedCoreFn, TypedCorePhase, TypedValue,
        TypedValueKind, UncheckedTypedCore, VerifyEnv,
    };
    use super::{TypedLowering, TypedLoweringTransitionError};

    fn foreign_core<P: TypedCorePhase>(env: &VerifyEnv) -> TypedCore<P> {
        let result = CoreType::Source(Type::Con(Sym::new("Foreign"), Vec::new()));
        let value = TypedValue::new(
            result.clone(),
            TypedValueKind::Ctor {
                name: Sym::new("Foreign"),
                tag: 0,
                instantiation: Vec::new(),
                fields: Vec::new(),
            },
        );
        let body = TypedComp::new(
            CompSig::new(result, EffRow::Empty),
            TypedCompKind::Return(value),
        );
        let function = TypedCoreFn::new(
            Sym::new(ENTRY_POINT),
            Vec::new(),
            body.clone(),
            CoreFnSig::new(Vec::new(), Vec::new(), body.sig().clone()),
            0,
        );
        verify(UncheckedTypedCore::new(vec![function]), env).expect("foreign Core verifies")
    }

    fn foreign_env() -> VerifyEnv {
        let mut env = VerifyEnv::new();
        let result = CoreType::Source(Type::Con(Sym::new("Foreign"), Vec::new()));
        env.insert_constructor(
            Sym::new("Foreign"),
            ConstructorSig::new(Vec::new(), 0, Vec::new(), result),
        );
        env
    }

    fn empty_lowering() -> TypedLowering {
        let env = VerifyEnv::new();
        let core = verify(UncheckedTypedCore::new(Vec::new()), &env).expect("empty Core verifies");
        TypedLowering {
            core,
            env,
            ctors: BTreeMap::new(),
            strategy: EffectStrategy::Pure,
            cell_reason: None,
            refusal: None,
        }
    }

    #[test]
    fn transitions_reject_core_verified_under_an_unrelated_environment() {
        let env = foreign_env();
        let rewritten = foreign_core::<EffectLowered>(&env);
        let error = empty_lowering()
            .try_map_core(|_, _| Ok::<_, ()>(rewritten))
            .expect_err("map must retain its original verifier environment");
        assert!(matches!(
            error,
            TypedLoweringTransitionError::Invariant(
                TypedCoreEffectLoweringFailure::Verification { .. }
            )
        ));

        let finished = foreign_core::<ReuseLowered>(&env);
        let error = empty_lowering()
            .try_finish_core(|_, _| Ok::<_, ()>(finished))
            .expect_err("finish must retain its original verifier environment");
        assert!(matches!(
            error,
            TypedLoweringTransitionError::Invariant(
                TypedCoreEffectLoweringFailure::Verification { .. }
            )
        ));
    }
}

/// Lower a verified `Elaborated` program into a verified `EffectLowered` one.
///
/// # Errors
/// [`TypedCoreEffectLoweringFailure::Verification`] if the built tree does not
/// verify (never stamped in that case).
pub fn lower_effects(
    core: TypedCore<Elaborated>,
    env: &VerifyEnv,
    ctors: &BTreeMap<String, CtorInfo>,
    flags: &DynFlags,
    grades: &OpGrades,
) -> Result<TypedLowering, TypedCoreEffectLoweringFailure> {
    lower_effects_with_options(core, env, ctors, &EffectLowerOptions::from(flags), grades)
}

/// Lower with the normalized, responsibility-specific option value.
///
/// This is the compiler route; [`lower_effects`] remains a compatibility seam
/// for embeddings that still construct `DynFlags` directly.
///
/// # Errors
/// Returns a typed-lowering failure when preparation, rewriting, or verification
/// cannot preserve the Core invariants.
pub fn lower_effects_with_options(
    core: TypedCore<Elaborated>,
    env: &VerifyEnv,
    ctors: &BTreeMap<String, CtorInfo>,
    options: &EffectLowerOptions,
    grades: &OpGrades,
) -> Result<TypedLowering, TypedCoreEffectLoweringFailure> {
    let prepared = prepare_with_options(core, env, ctors, options, grades)?;
    prepared
        .lower_with(|_, _| ())
        .map(|(lowered, (), _)| lowered)
}

/// Preparation determines which functions are reachable,
/// where allocation happens, and which effects are left once local variables and
/// loop control are gone.
///
#[derive(Debug)]
pub struct Prepared {
    behavior: Behaviors,
    options: EffectLowerOptions,
    fns: Vec<TypedCoreFn>,
    env: VerifyEnv,
    ctors: BTreeMap<String, CtorInfo>,
}

impl Prepared {
    /// Render a diagnostic from the exact input and verified output of lowering.
    /// The callback only borrows the artifacts, so neither tree escapes with the report.
    ///
    /// # Errors
    /// Propagates construction and independent verification failures.
    pub fn inspect<T>(
        self,
        render: impl FnOnce(&[TypedCoreFn], &TypedLowering) -> T,
    ) -> Result<T, TypedCoreEffectLoweringFailure> {
        self.lower_with(render).map(|(_, report, _)| report)
    }

    /// Lower and hand the remaining budget to the late optimizer.
    ///
    /// # Errors
    /// Returns any construction or independent verification failure.
    pub fn lower_counted(
        self,
    ) -> Result<(TypedLowering, PassFuel), TypedCoreEffectLoweringFailure> {
        self.lower_with(|_, _| ())
            .map(|(lowered, (), fuel)| (lowered, fuel))
    }

    fn lower_with<T>(
        self,
        render: impl FnOnce(&[TypedCoreFn], &TypedLowering) -> T,
    ) -> Result<(TypedLowering, T, PassFuel), TypedCoreEffectLoweringFailure> {
        let mut fuel = self.options.fuel;
        if self.behavior.residual {
            let result = lower_effectful(&self, &mut fuel)?;
            let report = render(&self.fns, &result);
            Ok((result, report, fuel))
        } else {
            // Pure lowering verifies the prepared functions without rewriting them.
            let result = lowered(self.fns, self.env, self.ctors, EffectStrategy::Pure, false)?;
            let report = render(result.core.functions(), &result);
            Ok((result, report, fuel))
        }
    }

    /// Reachable functions after effect preparation.
    #[must_use]
    pub fn functions(&self) -> &[TypedCoreFn] {
        &self.fns
    }

    /// The verifier environment paired with [`Self::functions`].
    #[must_use]
    pub const fn env(&self) -> &VerifyEnv {
        &self.env
    }

    /// The constructor table paired with [`Self::functions`].
    #[must_use]
    pub const fn constructors(&self) -> &BTreeMap<String, CtorInfo> {
        &self.ctors
    }
}

/// Narrow an elaborated program to what effect lowering must see: the
/// functions reachable from the entry point, with the environment and
/// constructor table they verify under.
///
/// # Errors
/// As [`lower_effects`].
pub fn prepare(
    core: TypedCore<Elaborated>,
    env: &VerifyEnv,
    ctors: &BTreeMap<String, CtorInfo>,
    flags: &DynFlags,
    grades: &OpGrades,
) -> Result<Prepared, TypedCoreEffectLoweringFailure> {
    prepare_with_options(core, env, ctors, &EffectLowerOptions::from(flags), grades)
}

/// Prepare effect lowering from its narrow normalized option value.
///
/// # Errors
/// Returns a typed-lowering failure when preparation cannot preserve the Core
/// invariants.
pub fn prepare_with_options(
    core: TypedCore<Elaborated>,
    env: &VerifyEnv,
    ctors: &BTreeMap<String, CtorInfo>,
    options: &EffectLowerOptions,
    grades: &OpGrades,
) -> Result<Prepared, TypedCoreEffectLoweringFailure> {
    prepare_inner(core, env, ctors, *options, grades)
}

// An indirect row-polymorphic method can be called at both a direct
// and a reified callback convention. Expose known implementations before
// splitting conventions, even when optional specialization is disabled.
fn resolve_methods(
    core: TypedCore<ArenaPrepared>,
    env: &VerifyEnv,
) -> Result<TypedCore<ArenaPrepared>, TypedCoreEffectLoweringFailure> {
    let applies_row = |comp: &TypedComp| match comp.kind() {
        TypedCompKind::App { instantiation, .. } => instantiation
            .iter()
            .any(|arg| matches!(arg, CoreInstantiation::Row(_))),
        _ => false,
    };
    if !core
        .functions()
        .iter()
        .any(|f| f.dict_arity() > 0 && walk::any_subcomp(f.body(), applies_row))
    {
        return Ok(core);
    }
    let (output, _) = specialize(core).map_err(|err| TypedCoreEffectLoweringFailure::Internal {
        msg: err.to_string(),
    })?;
    let mut functions = output.into_functions();
    retain_reachable(&mut functions);
    verify(UncheckedTypedCore::new(functions), env).map_err(|errors| verification_failure(&errors))
}

fn prepare_inner(
    core: TypedCore<Elaborated>,
    env: &VerifyEnv,
    ctors: &BTreeMap<String, CtorInfo>,
    mut options: EffectLowerOptions,
    grades: &OpGrades,
) -> Result<Prepared, TypedCoreEffectLoweringFailure> {
    // Dead prelude code must not introduce unreachable operations.
    let mut fns = core.into_unchecked().into_functions();
    retain_reachable(&mut fns);

    // Scope-directed arena lowering precedes convention selection. A
    // constructor built under a `with_arena` scope becomes `alloc` + `init_at`,
    // which the installed handler discharges into a `bump`, and each installer's
    // handler activation is bracketed with the runtime region hooks. The hook
    // builtins' verifier signatures are seeded here so every later phase
    // verifies the bracketed tree under the same environment. A no-op when no
    // `with_arena` is present, so the non-arena corpus stays byte-identical.
    let mut env = env.clone();
    arena::insert_builtin_sigs(&mut env);
    // Arena and convention conversion are required to produce valid Core.
    options.fuel.spend("arena");
    let arena = arena::prepare_graded(fns, &env, grades, options.arena != Proposal::Disable)?;
    options.fuel.spend("convention");
    let fns = convention::split(resolve_methods(arena, &env)?, &env)?
        .into_unchecked()
        .into_functions();

    // Escape-checked local state becomes mutable cells before loop erasure.
    let mut behavior = Behaviors::default().after(&fns);
    let (fns, used_step) = if options.erasures() && options.fuel.spend("erase-var") {
        let vars_gone = erase_var::erase_local_vars(
            &fns,
            grades,
            &EffectPlan::analyze(&fns),
            &behavior,
            &env,
            &DriftLog::new(options.quiet()),
        );
        // Reachability depends on the rewritten tree. A plan is a fact
        // about one tree, so this one is recomputed: on the vars-gone tree an
        // erased `var` no longer reads as a latent effect that would make an
        // otherwise pure loop body look foreign.
        behavior = behavior.after(&vars_gone);
        if behavior.can_compose() && options.fuel.spend("erase-control") {
            let erased =
                erase_control::erase_control(&vars_gone, &EffectPlan::analyze(&vars_gone), grades);
            (erased.fns, erased.used_step)
        } else {
            (vars_gone, false)
        }
    } else {
        (fns, false)
    };
    // A handler that catches nothing and owes no cleanup is plain sequencing,
    // and a program whose only remaining handlers are brackets around code that
    // performs nothing sequences them too, so it classifies pure.
    let fns = if options.fuel.spend("sequence-transparent") {
        bracket::sequence_transparent(&fns)
    } else {
        fns
    };
    let fns = if options.fuel.spend("sequence-pure") {
        bracket::sequence_pure(&fns).unwrap_or(fns)
    } else {
        fns
    };
    // The `SMore`/`SDone` constructors a `return` erasure threads must be on
    // the tables for every path below, the verifier's included.
    let ctors = if used_step {
        let mut c = ctors.clone();
        add_synthetic_ctor(&mut c, SMORE);
        add_synthetic_ctor(&mut c, SDONE);
        erase_control::insert_step_constructors(&mut env);
        c
    } else {
        ctors.clone()
    };
    Ok(Prepared {
        behavior: behavior.after(&fns),
        options,
        fns,
        env,
        ctors,
    })
}

/// Assign operation ids once from the whole prepared program. Strategies may
/// lower disjoint subsets, but every subset keeps these ABI-visible numbers.
///
/// # Errors
/// [`TypedCoreEffectLoweringFailure::Internal`] when the program declares more
/// operations than an `i64` can number.
pub fn operation_ids(fns: &[TypedCoreFn]) -> Result<ops::OpIds, TypedCoreEffectLoweringFailure> {
    let mut ops = BTreeSet::new();
    for f in fns {
        walk::collect_ops(f.body(), &mut ops);
    }
    ops::OpIds::assign(&ops).ok_or_else(|| TypedCoreEffectLoweringFailure::Internal {
        msg: "more than i64::MAX effect ops".into(),
    })
}

/// The threaded program with its witnesses intact, plus the environment it must
/// verify under in its final phase.
///
/// For the verifier-activation tests: this exposes the State phase builder
/// directly while keeping its witnesses.
///
/// # Errors
/// As [`lower_effects`].
#[cfg(any(test, feature = "test-hooks"))]
pub fn threaded_state_typed(
    core: TypedCore<Elaborated>,
    env: &VerifyEnv,
    ctors: &BTreeMap<String, CtorInfo>,
    flags: &DynFlags,
    grades: &OpGrades,
) -> Result<Option<(TypedCore<EffectLowered>, VerifyEnv)>, TypedCoreEffectLoweringFailure> {
    let options = EffectLowerOptions::from(flags);
    let prepared = prepare_with_options(core, env, ctors, &options, grades)?;
    let ops = operation_ids(&prepared.fns)?;
    // Apply the same off-tail threading used by production lowering.
    let fns = if prepared.behavior.can_compose() && options.thread_nontail() {
        erase_nontail::erase_nontail_resumes(&prepared.fns)
    } else {
        prepared.fns
    };
    let carriers = flow::Carriers::of(&prepared.env);
    let (latent, thunk_flow) = flow::deep_latent(&fns, &carriers);
    let mut env = prepared.env;
    // The Step constructors an early-exit lowering mints must be on the
    // verifier's tables. State threading is the Elaborated -> EffectLowered
    // builder, so a checked
    // LoweredRepr in its output is legal by the output phase alone; no monadic
    // constructor universe is installed, because a pure state output emits none.
    erase_control::insert_step_constructors(&mut env);
    let analysis = state::StateAnalysis::new(&ops, &latent, &thunk_flow, &env, BTreeSet::new());
    let Some(plan) =
        state::fold_with_behavior(&fns, &analysis, false, &prepared.behavior.after(&fns))
    else {
        return Ok(None);
    };
    let mut fresh = prism_common::fresh::Fresh::new();
    let Some(state::Threaded { functions, env }) = state::thread_program(
        &fns,
        &plan,
        &analysis,
        &DriftLog::new(options.quiet()),
        &mut fresh,
    ) else {
        return Ok(None);
    };
    verify(UncheckedTypedCore::<EffectLowered>::new(functions), &env)
        .map(|core| Some((core, env)))
        .map_err(|violations| verification_failure(&violations))
}

fn lower_effectful(
    prepared: &Prepared,
    fuel: &mut PassFuel,
) -> Result<TypedLowering, TypedCoreEffectLoweringFailure> {
    let options = prepared.options;
    let fns = prepared.functions();
    let env = prepared.env();
    let ctors = prepared.constructors();
    let ops = operation_ids(fns)?;
    let drift = DriftLog::new(options.quiet());

    // The consolidated route sees the program with every operation that
    // reaches the entry point handled there, so a program that lets an
    // operation escape to `main` has the shape of one whose `main` handles it.
    let carriers = flow::Carriers::of(env);
    // The work a clause does after resuming is a function of the handler's one
    // answer type, so it composes into an accumulator and the clause folds like
    // any other.
    let nontail = (prepared.behavior.can_compose()
        && options.thread_nontail()
        && fuel.spend("erase-nontail"))
    .then(|| erase_nontail::erase_nontail_resumes(fns));
    let source = nontail.as_ref().map_or(fns, Vec::as_slice);
    let instantiated = fuel
        .spend("instantiate-carriers")
        .then(|| state::instantiate_carriers(source))
        .flatten();
    let base = instantiated.as_ref().map_or(source, Vec::as_slice);
    let (state_latent, state_flow) = flow::deep_latent(base, &carriers);
    let discharged = fuel
        .spend("discharge-entry")
        .then(|| state::discharge_entry(base, &state_latent, env))
        .flatten();
    let state_fns = discharged.as_ref().map_or(base, |d| d.fns.as_slice());
    let entry = discharged
        .as_ref()
        .map_or_else(BTreeSet::new, |d| d.ops.clone());
    let (state_latent, state_flow) = discharged.as_ref().map_or((state_latent, state_flow), |d| {
        flow::deep_latent(&d.fns, &carriers)
    });
    let state_analysis = state::StateAnalysis::new(&ops, &state_latent, &state_flow, env, entry);

    // Keep the same typed builder and operation identities when an evidence
    // parameter cannot cross a value boundary. Retry from the untouched
    // inputs and fresh names, never from a rejected candidate.
    let behavior = prepared.behavior.after(state_fns);
    let mut refusal = None;
    for cells_only in [false, true] {
        // Cells are the mandatory fallback when no optional rung remains.
        if cells_only {
            if options.effect_route == EffectRoute::Selective {
                return Err(TypedCoreEffectLoweringFailure::Unsupported {
                    shape: state_analysis.take_decline(),
                });
            }
            fuel.spend("cells");
        } else if options.effect_route == EffectRoute::Cells
            || options.state == Proposal::Disable
            || !fuel.spend("thread-state")
        {
            continue;
        }
        let reason = cells_only.then(|| state_analysis.take_decline());
        let Some(plan) =
            state::fold_with_behavior(state_fns, &state_analysis, cells_only, &behavior)
        else {
            continue;
        };
        let mut fresh = prism_common::fresh::Fresh::new();
        let Some(state::Threaded {
            mut functions,
            mut env,
        }) = state::thread_program(state_fns, &plan, &state_analysis, &drift, &mut fresh)
        else {
            continue;
        };
        // A chain of forwarded resumptions must bounce through the driver
        // instead of growing the native stack on each queue application.
        let constructors = if plan.reified.is_empty() {
            let mut constructors = ctors.clone();
            install_step_runtime(&functions, &mut env, &mut constructors);
            constructors
        } else {
            for function in &mut functions {
                *function = abi::PureBinds.rewrite_function_from_hooks(function, &());
            }
            functions.push(abi::ebind_fn());
            functions.push(abi::qapply_fn());
            functions = trampoline::trampolinize(&functions, &mut fresh).ok_or_else(|| {
                TypedCoreEffectLoweringFailure::Internal {
                    msg: "cannot trampoline reified continuations".to_owned(),
                }
            })?;
            functions.push(trampoline::prism_drive_fn());
            let (extended, constructors) = install_cell_runtime(&functions, &env, ctors);
            env = extended;
            constructors
        };
        let force = options.state == Proposal::Refuse
            && (!cells_only || options.effect_route == EffectRoute::Cells);
        let candidate = lowered(
            functions,
            env,
            constructors,
            EffectStrategy::StateFusion,
            force,
        );
        let mut result = match candidate {
            Err(error @ TypedCoreEffectLoweringFailure::Verification { .. })
                if !cells_only
                    && options.effect_route == EffectRoute::Auto
                    && options.state != Proposal::Strict =>
            {
                refusal = Some(error.to_string());
                continue;
            }
            other => other?,
        };
        result.cell_reason = refusal.clone().or(reason);
        result.refusal = refusal;
        return Ok(result);
    }
    if let Some(msg) = refusal {
        return Err(TypedCoreEffectLoweringFailure::Internal { msg });
    }
    Err(state_analysis.declined().map_or_else(
        || TypedCoreEffectLoweringFailure::Internal {
            msg: "cells construction declined without identifying a shape".into(),
        },
        |shape| TypedCoreEffectLoweringFailure::Unsupported { shape },
    ))
}

fn install_cell_runtime(
    functions: &[TypedCoreFn],
    env: &VerifyEnv,
    ctors: &BTreeMap<String, CtorInfo>,
) -> (VerifyEnv, BTreeMap<String, CtorInfo>) {
    let mut lowered_env = env.clone();
    abi::insert(&mut lowered_env);
    let mut lowered_ctors = ctors.clone();
    for name in [EPURE, EOP, TQNIL, TQCONS] {
        assert!(add_synthetic_ctor(&mut lowered_ctors, name));
    }
    if functions_use_constructor(functions, ERESUME) {
        assert!(add_synthetic_ctor(&mut lowered_ctors, ERESUME));
    }
    assert!(add_synthetic_ctor(&mut lowered_ctors, EBOUNCE));
    if functions_use_constructor(functions, PEND) {
        abi::insert_pending(&mut lowered_env);
        assert!(add_synthetic_ctor(&mut lowered_ctors, PEND));
    }
    install_step_runtime(functions, &mut lowered_env, &mut lowered_ctors);
    (lowered_env, lowered_ctors)
}

// State fusion can introduce the same early-exit protocol as control erasure,
// so keep the verifier and
// executable constructor tables in lockstep, and add the pair together whenever
// either constructor is live.
fn install_step_runtime(
    functions: &[TypedCoreFn],
    env: &mut VerifyEnv,
    ctors: &mut BTreeMap<String, CtorInfo>,
) {
    if functions_use_constructor(functions, SMORE) || functions_use_constructor(functions, SDONE) {
        erase_control::insert_step_constructors(env);
        for name in [SMORE, SDONE] {
            if !ctors.contains_key(name) {
                assert!(add_synthetic_ctor(ctors, name));
            }
        }
    }
}

#[must_use]
pub fn functions_use_constructor(functions: &[TypedCoreFn], wanted: &str) -> bool {
    let mut scan = ConstructorUse {
        wanted,
        found: false,
    };
    for function in functions {
        scan.walk_comp(function.body());
        if scan.found {
            break;
        }
    }
    scan.found
}

struct ConstructorUse<'a> {
    wanted: &'a str,
    found: bool,
}

impl Visit for ConstructorUse<'_> {
    fn comp(&mut self, _comp: &TypedComp) -> bool {
        !self.found
    }

    fn value(&mut self, value: &TypedValue) -> bool {
        if let TypedValueKind::Ctor { name, .. } = value.kind() {
            self.found = name.as_str() == self.wanted;
        }
        !self.found
    }

    fn pattern(&mut self, pattern: &TypedPattern) {
        if let TypedPattern::Ctor { name, .. } = pattern {
            self.found = name.as_str() == self.wanted;
        }
    }
}

// Verify the built program, then stamp the phase marker. The marker is never
// forged around an unverified tree.
fn lowered(
    fns: Vec<TypedCoreFn>,
    env: VerifyEnv,
    ctors: BTreeMap<String, CtorInfo>,
    strategy: EffectStrategy,
    force: bool,
) -> Result<TypedLowering, TypedCoreEffectLoweringFailure> {
    let out = verify(
        UncheckedTypedCore::<EffectLowered>::new(fns).for_check(CheckedPass::State, force),
        &env,
    )
    .map_err(|violations| verification_failure(&violations))?;
    Ok(TypedLowering {
        core: out,
        env,
        ctors,
        strategy,
        cell_reason: None,
        refusal: None,
    })
}

// The functions reachable from the entry point, over direct calls and
// first-class references to top-level names.
fn retain_reachable(functions: &mut Vec<TypedCoreFn>) {
    if functions.iter().any(|f| f.name().as_str() == ENTRY_POINT) {
        let live = reachable(functions);
        functions.retain(|f| live.contains(&f.name()));
    }
}

fn reachable(fns: &[TypedCoreFn]) -> BTreeSet<Sym> {
    reachable_from(fns, vec![Sym::new(ENTRY_POINT)])
}

fn reachable_from(fns: &[TypedCoreFn], mut queue: Vec<Sym>) -> BTreeSet<Sym> {
    let map: BTreeMap<Sym, &TypedCoreFn> = fns.iter().map(|f| (f.name(), f)).collect();
    let mut visited: BTreeSet<Sym> = BTreeSet::new();
    while let Some(name) = queue.pop() {
        if visited.contains(&name) {
            continue;
        }
        visited.insert(name);
        if let Some(f) = map.get(&name) {
            queue.extend(calls_in(f.body()));
            queue.extend(
                free_comp_vars(f.body())
                    .into_iter()
                    .filter(|n| map.contains_key(n)),
            );
        }
    }
    visited
}

// A value looked through any Reinterpret/NewtypeRepr wrapper. Rewrites keep the
// original wrapped value.
#[must_use]
pub fn peel(mut value: &TypedValue) -> &TypedValue {
    loop {
        match &value.kind {
            TypedValueKind::Reinterpret(inner)
            | TypedValueKind::NewtypeRepr { value: inner, .. } => value = inner,
            _ => return value,
        }
    }
}

// The variable a value names once representation wrappers are peeled.
#[must_use]
pub fn as_var(value: &TypedValue) -> Option<Sym> {
    match &peel(value).kind {
        TypedValueKind::Var { name, .. } => Some(*name),
        _ => None,
    }
}

// A bind returns its continuation's result with the union of both effect rows.
fn bind(head: TypedComp, binder: TypedBinder, tail: TypedComp) -> TypedComp {
    let sig = CompSig::new(
        tail.sig().result().clone(),
        union_effects(head.sig().effects(), tail.sig().effects()),
    );
    TypedComp::new(
        sig,
        TypedCompKind::Bind(Box::new(head), binder, Box::new(tail)),
    )
}

#[must_use]
pub fn binder_var(binder: &TypedBinder) -> TypedValue {
    TypedValue::new(
        binder.ty().clone(),
        TypedValueKind::Var {
            name: binder.name(),
            instantiation: Vec::new(),
        },
    )
}

#[must_use]
pub const fn unit_value() -> TypedValue {
    TypedValue::new(CoreType::Source(Type::Unit), TypedValueKind::Unit)
}

// Test-only bridge for sibling typed passes that must prove they remain
// transparent to the phase-private representation wrapper without widening
// production construction authority.
#[cfg(any(test, feature = "test-hooks"))]
#[must_use]
pub fn test_lowered_repr(value: TypedValue, ty: CoreType) -> TypedValue {
    abi::lowered_repr(value, ty)
}

// The verified row union for rebuilt sigs. Everything the erasures rebuild
// carries compatible rows, so a `union_rows` failure is an internal invariant
// violation unreachable on well-typed input, never a real program.
//
// Keep the release build conservative. On the
// unreachable failure path we widen to the multiset union of both children's
// rows (keeping every effect at its per-label MAX multiplicity, never discarding
// or collapsing one child's) under the left tail, which is byte-identical to
// `union_rows` on every valid program because that path is never taken there.
// The `debug_assert!` keeps the invariant loud in development and tests; the
// loud release-mode teeth are the verifier's strict `row_included`, which runs
// in the release cold gate and rejects any row whose multiplicity a producer got
// wrong, so the honest failure is gate-visible without a tier-observable crash.
#[must_use]
pub fn union_effects(left: &EffRow, right: &EffRow) -> EffRow {
    match union_rows(left, right) {
        Ok(row) => row,
        Err(error) => {
            debug_assert!(
                false,
                "typed effect-lowering row union invariant: {error}; left={}, right={}",
                left.show(),
                right.show()
            );
            widen_union(left, right)
        }
    }
}

// The total, conservative row widening `union_effects` degrades to when its
// exact union declines: the multiset union of both rows (per-label MAX
// multiplicity, the more-applied label winning an args clash, matching
// `union_rows`) under the left tail. Never discards an effect and never
// collapses a repeat; only reachable on already-broken input.
fn widen_union(left: &EffRow, right: &EffRow) -> EffRow {
    // Per name: the more-applied label plus each side's occurrence count.
    let mut names: BTreeMap<Sym, (Label, usize, usize)> = BTreeMap::new();
    for (label, is_left) in left
        .labels()
        .into_iter()
        .map(|l| (l, true))
        .chain(right.labels().into_iter().map(|l| (l, false)))
    {
        match names.get_mut(&label.name) {
            Some((existing, cl, cr)) => {
                if existing.args.is_empty() && !label.args.is_empty() {
                    existing.args.clone_from(&label.args);
                }
                *(if is_left { cl } else { cr }) += 1;
            }
            None => {
                names.insert(
                    label.name,
                    (label.clone(), usize::from(is_left), usize::from(!is_left)),
                );
            }
        }
    }
    let mut out: Vec<Label> = Vec::new();
    for (label, cl, cr) in names.into_values() {
        for _ in 0..cl.max(cr) {
            out.push(label.clone());
        }
    }
    EffRow::canonical(out, left.tail().clone())
}
