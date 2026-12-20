//! Shared whole-program and sharded module assembly and closure discovery.
use super::{closure_tag, Cg, Isa, LamBody, LamInfo};
use prism_common::sym::Sym;
use prism_core::core::tailrec::reassoc;
use prism_core::core::{reachable_fns, Comp, LoweredCore, Value};
use prism_core::types::CtorInfo;
use prism_syntax::names::{closure_cap, generated_param};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

impl<I: Isa> Cg<'_, I> {
    /// Summary collection discards the text but must visit exactly the same
    /// closures, including nested bodies discovered while draining the queue.
    fn discover(
        &mut self,
        core: &LoweredCore,
        selected: Option<&BTreeSet<Sym>>,
        mut emit: impl FnMut(String),
    ) -> Result<(), String> {
        let live = reachable_fns(core);
        for f in &core.fns {
            if live.contains(&f.name) && selected.is_none_or(|members| members.contains(&f.name)) {
                let body = reassoc(&f.body);
                emit(self.function(f, &body)?);
                if self.workers.contains_key(&f.name) {
                    emit(
                        self.direct_body(f, &body, true)?
                            .ok_or("aggregate worker plan drift")?,
                    );
                }
            }
        }
        let mut index = 0;
        while index < self.lams.len() {
            emit(self.lam_fn(index)?);
            index += 1;
        }
        Ok(())
    }

    /// Stable tag order gives both module modes the same dispatch table.
    /// Each newly discovered partial application strictly reduces arity.
    fn plan_adapters(&mut self) -> Result<usize, String> {
        self.lams.sort_by_key(|lambda| lambda.tag);
        let ordinary_lams = self.lams.len();
        loop {
            let before = (self.lams.len(), self.used_apply.len());
            for arity in self.apply_arities() {
                self.plan_dispatch(arity)?;
            }
            if (self.lams.len(), self.used_apply.len()) == before {
                break;
            }
        }
        Ok(ordinary_lams)
    }
}
pub(crate) enum SelectedEmissionError {
    Codegen(String),
}

impl From<String> for SelectedEmissionError {
    fn from(error: String) -> Self {
        Self::Codegen(error)
    }
}

/// Lowers fully prepared Core through an external instruction backend.
///
/// The shared walker owns evaluation order, representation, reference counting,
/// and tail-call lowering. The [`Isa`] implementation only spells instructions.
///
/// Takes the stage-checked lowered product, never a bare `Core`: the pipeline
/// constructs [`LoweredCore`] after verified effect lowering, and an external
/// producer goes through [`LoweredCore::validate_structural`], so a supposedly
/// lowered program cannot be forged from public parts.
///
/// # Errors
/// Returns a diagnostic when the lowered Core violates a code-generation
/// invariant or the backend cannot emit a required construct.
pub fn emit_with_isa<I: Isa>(
    isa: &I,
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
) -> Result<String, String> {
    emit_lowered_with_isa(isa, core, ctors)
}

// The crate-internal entry for callers that already hold the pipeline's own
// lowered `Core` (the LLVM module builder, whose product was constructed behind
// the same verified boundary).
pub(crate) fn emit_lowered_with_isa<I: Isa>(
    isa: &I,
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
) -> Result<String, String> {
    emit_with_isa_selection(isa, core, ctors, None, true).map_err(|error| match error {
        SelectedEmissionError::Codegen(error) => error,
    })
}

/// Lower a selected set of top-level definitions while retaining the complete
/// program arity table for cross-SCC calls. This boundary is intentionally
/// limited to definitions that do not mint closures or indirect-call
/// dispatchers; those require the whole-program closure-tag plan.
///
/// # Errors
/// Returns a diagnostic when selection is empty, a selected definition is not
/// independently emit-able, or ordinary code generation fails.
pub(crate) fn emit_selected_with_isa<I: Isa>(
    isa: &I,
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
    selected: &BTreeSet<Sym>,
) -> Result<String, SelectedEmissionError> {
    if selected.is_empty() {
        return Err(SelectedEmissionError::Codegen(
            "ICE: empty backend SCC selection".to_string(),
        ));
    }
    emit_with_isa_selection(isa, core, ctors, Some(selected), false)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosureSummary {
    lams: Vec<ClosureShape>,
    used_apply: BTreeSet<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct ClosureShape {
    tag: usize,
    owner: String,
    params: usize,
    free_vars: usize,
}

impl ClosureSummary {
    fn of(lams: &[LamInfo], used_apply: &BTreeSet<usize>) -> Self {
        Self {
            lams: lams
                .iter()
                .map(|lambda| ClosureShape {
                    tag: lambda.tag,
                    owner: lambda.owner.to_string(),
                    params: lambda.params.len(),
                    free_vars: lambda.free_vars.len(),
                })
                .collect(),
            used_apply: used_apply.clone(),
        }
    }

    #[must_use]
    pub fn validate(&self) -> bool {
        let mut tags = BTreeSet::new();
        let mut owner_counts = BTreeMap::<&str, usize>::new();
        for lambda in &self.lams {
            if !tags.insert(lambda.tag) {
                return false;
            }
            *owner_counts.entry(&lambda.owner).or_default() += 1;
        }
        owner_counts.into_iter().all(|(owner, count)| {
            let owner = Sym::new(owner);
            (0..count).all(|ordinal| tags.contains(&closure_tag(owner, ordinal)))
        })
    }
}

#[derive(Clone, Debug)]
pub(crate) struct ClosurePlan {
    lams: Vec<LamInfo>,
    adapters: BTreeMap<(usize, usize), usize>,
    used_apply: BTreeSet<usize>,
    ordinary_lams: usize,
}

impl ClosurePlan {
    pub(crate) fn fingerprint(&self) -> String {
        let mut hasher = blake3::Hasher::new();
        // Cache-bust counter for the closure-plan shard key, not a compat version:
        // a bump misses stale codegen shards; no old plan is ever read back.
        hasher.update(b"prism-closure-plan-v2");
        for lambda in &self.lams {
            hasher.update(&lambda.tag.to_le_bytes());
            hasher.update(lambda.owner.as_str().as_bytes());
            hasher.update(&lambda.params.len().to_le_bytes());
            hasher.update(&lambda.free_vars.len().to_le_bytes());
            match &lambda.body {
                LamBody::Core(_) => {
                    hasher.update(b"core");
                }
                LamBody::Curry { target } => {
                    hasher.update(b"curry");
                    hasher.update(&self.lams[*target].tag.to_le_bytes());
                }
            }
        }
        for arity in &self.used_apply {
            hasher.update(&arity.to_le_bytes());
        }
        hasher.finalize().to_hex().to_string()
    }

    pub(crate) fn dispatch_arities(&self) -> BTreeSet<usize> {
        let mut arities = self
            .lams
            .iter()
            .map(|lambda| lambda.params.len())
            .collect::<BTreeSet<_>>();
        arities.extend(self.used_apply.iter().copied());
        arities
    }

    pub(crate) const fn has_adapters(&self) -> bool {
        self.ordinary_lams < self.lams.len()
    }
}

pub(crate) fn closure_summary_with_isa<I: Isa>(
    isa: &I,
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
    selected: &BTreeSet<Sym>,
) -> Result<ClosureSummary, String> {
    let mut cg = Cg::new(isa, ctors, core);
    cg.discover(core, Some(selected), |_| {})?;
    let summary = ClosureSummary::of(&cg.lams, &cg.used_apply);
    if summary.validate() {
        Ok(summary)
    } else {
        Err("ICE: invalid SCC closure summary".to_string())
    }
}

pub(crate) fn plan_closures_from_summaries_with_isa<I: Isa>(
    isa: &I,
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
    summaries: &[ClosureSummary],
) -> Result<ClosurePlan, String> {
    if !summaries.iter().all(ClosureSummary::validate) {
        return Err("ICE: invalid SCC closure summary".to_string());
    }
    let mut cg = Cg::new(isa, ctors, core);
    for summary in summaries {
        cg.used_apply.extend(summary.used_apply.iter().copied());
        for lambda in &summary.lams {
            let owner = Sym::new(&lambda.owner);
            let params = (0..lambda.params)
                .map(|index| Sym::new(&generated_param(index)))
                .collect();
            let free_vars = (0..lambda.free_vars)
                .map(|index| Sym::new(&closure_cap(index)))
                .collect();
            cg.lams.push(LamInfo {
                tag: lambda.tag,
                owner,
                params,
                free_vars,
                body: LamBody::Core(Comp::Return(Value::Unit)),
            });
            *cg.owner_ordinals.entry(owner).or_default() += 1;
            if !cg.used_closure_tags.insert(lambda.tag) {
                return Err("ICE: closure tag collision across SCC summaries".to_string());
            }
        }
    }
    let ordinary_lams = cg.plan_adapters()?;
    Ok(ClosurePlan {
        lams: cg.lams,
        adapters: cg.adapters,
        used_apply: cg.used_apply,
        ordinary_lams,
    })
}

pub(crate) fn plan_closures_with_isa<I: Isa>(
    isa: &I,
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
) -> Result<ClosurePlan, String> {
    let selected = core
        .fns
        .iter()
        .map(|function| function.name)
        .collect::<BTreeSet<_>>();
    let summary = closure_summary_with_isa(isa, core, ctors, &selected)?;
    plan_closures_from_summaries_with_isa(isa, core, ctors, &[summary])
}

fn cg_from_closure_plan<'a, I: Isa>(
    isa: &'a I,
    core: &'a LoweredCore,
    ctors: &'a BTreeMap<String, CtorInfo>,
    plan: &ClosurePlan,
) -> Cg<'a, I> {
    let mut cg = Cg::new(isa, ctors, core);
    cg.lams.clone_from(&plan.lams);
    cg.adapters.clone_from(&plan.adapters);
    cg.used_apply.clone_from(&plan.used_apply);
    cg.used_closure_tags = cg.lams.iter().map(|lambda| lambda.tag).collect();
    cg
}

pub(crate) fn emit_closure_adapters_with_isa<I: Isa>(
    isa: &I,
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
    plan: &ClosurePlan,
) -> Result<String, String> {
    let mut cg = cg_from_closure_plan(isa, core, ctors, plan);
    let mut bodies = String::new();
    for index in plan.ordinary_lams..cg.lams.len() {
        bodies.push_str(&cg.lam_fn(index)?);
        bodies.push('\n');
    }
    Ok(finish_module(isa, &cg, &bodies, ""))
}

pub(crate) fn emit_closure_dispatch_with_isa<I: Isa>(
    isa: &I,
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
    plan: &ClosurePlan,
    arity: usize,
) -> Result<String, String> {
    let mut cg = cg_from_closure_plan(isa, core, ctors, plan);
    let dispatch = cg.apply_dispatch(arity)?;
    Ok(finish_module(isa, &cg, "", &dispatch))
}

pub(crate) fn emit_selected_plan_with_isa<I: Isa>(
    isa: &I,
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
    selected: &BTreeSet<Sym>,
) -> Result<String, String> {
    if selected.is_empty() {
        return Err("ICE: empty backend global-plan selection".to_string());
    }
    emit_with_isa_selection(isa, core, ctors, Some(selected), true).map_err(|error| match error {
        SelectedEmissionError::Codegen(error) => error,
    })
}

fn emit_with_isa_selection<I: Isa>(
    isa: &I,
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
    selected: Option<&BTreeSet<Sym>>,
    owns_closure_plan: bool,
) -> Result<String, SelectedEmissionError> {
    let mut cg = Cg::new(isa, ctors, core);
    let mut fn_bodies = String::new();
    cg.discover(core, selected, |body| {
        fn_bodies.push_str(&body);
        fn_bodies.push('\n');
    })?;

    if !owns_closure_plan {
        return Ok(finish_module(isa, &cg, &fn_bodies, ""));
    }

    // The sharded backend validates each SCC's closure summary before folding
    // them; hold the whole-program plan to the same check, so a tag minted out
    // of its owner's dense ordinal range fails here with the sharded backend
    // off too.
    if !ClosureSummary::of(&cg.lams, &cg.used_apply).validate() {
        return Err(SelectedEmissionError::Codegen(
            "ICE: invalid whole-program closure summary".to_string(),
        ));
    }

    let mut lam_idx = cg.plan_adapters()?;

    // Emit the curry-adapter bodies planned above (the lambdas appended since the
    // closure loop drained).
    while lam_idx < cg.lams.len() {
        fn_bodies.push_str(&cg.lam_fn(lam_idx)?);
        fn_bodies.push('\n');
        lam_idx += 1;
    }

    // Every lambda arity needs a dispatcher, as does every arity an `App` calls,
    // even with no matching lambda (a 0-arg apply on a dead path still has to
    // resolve as a symbol).
    let mut dispatch = String::new();
    for n in cg.apply_arities() {
        dispatch.push_str(&cg.apply_dispatch(n)?);
        dispatch.push('\n');
    }

    Ok(finish_module(isa, &cg, &fn_bodies, &dispatch))
}

fn finish_module<I: Isa>(isa: &I, cg: &Cg<'_, I>, fn_bodies: &str, dispatch: &str) -> String {
    let mut out = String::new();
    let mut seen = BTreeSet::new();
    isa.prelude(&mut out, &mut seen);
    // Runtime declares beyond the static prelude are per-use, so modules that
    // never leave the immediate fast path stay byte-stable. `declare` dedups
    // against the prelude, since some runtime symbols appear in both.
    for sym in &cg.used_rt {
        let arity = super::rt::SIGNATURES[sym].params.len();
        isa.declare(&mut out, &mut seen, sym, arity);
    }
    // The owned-libm transcendentals, declared with their `f64 -> f64` signature.
    for sym in &cg.used_fcall {
        isa.declare_f(&mut out, &mut seen, sym);
    }
    for (i, s) in cg.strs.iter().enumerate() {
        isa.str_global(&mut out, i, s);
    }
    out.push('\n');
    out.push_str(fn_bodies);
    out.push_str(dispatch);
    out
}

#[cfg(test)]
mod tests {
    use super::{closure_tag, ClosureShape, ClosureSummary, Sym};
    #[test]
    fn a_closure_summary_needs_unique_dense_tags() {
        let shape = |ordinal| ClosureShape {
            tag: closure_tag(Sym::new("main"), ordinal),
            owner: "main".to_string(),
            params: 1,
            free_vars: 0,
        };
        let summary = |ordinals: &[usize]| ClosureSummary {
            lams: ordinals.iter().map(|o| shape(*o)).collect(),
            used_apply: [1].into(),
        };
        assert!(summary(&[0, 1]).validate());
        assert!(!summary(&[0, 2]).validate());
        assert!(!summary(&[0, 0]).validate());
    }
}
