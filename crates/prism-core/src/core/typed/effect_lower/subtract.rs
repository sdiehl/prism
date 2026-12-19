//! Effect-label discharge for the typed erasures.
//!
//! An erased handler was the proof that its private effect never escaped its
//! region, so every sig in the rewritten region has that one label subtracted
//! from its row. Rows are unions of leaf rows, so uniform label removal is
//! exactly the recomputation; the rewrite also reaches rows nested inside
//! witness types (thunk and closure signatures) and row instantiation
//! arguments. Source-level types are the checker's own and carry the private
//! label only through row-polymorphic instantiation, which the instantiation
//! hook discharges.

use crate::types::ty::EffRow;
use prism_common::sym::Sym;
use prism_common::worklist::{Descend, Stack, Stk};

use super::super::specialize_support::Rewrite;
use super::super::{CompSig, CoreFnSig, CoreInstantiation, CoreType, LoweredType, TypedCoreFn};

pub(crate) fn subtract_row(row: &EffRow, label: Sym) -> EffRow {
    // Rows are multisets: `mask` adds one copy of a label, so discharging one
    // handler removes exactly one occurrence, leaving any surplus copies for
    // the handlers still outstanding.
    let mut removed = false;
    EffRow::canonical(
        row.labels()
            .into_iter()
            .filter(|l| {
                if !removed && l.name == label {
                    removed = true;
                    false
                } else {
                    true
                }
            })
            .cloned(),
        row.tail().clone(),
    )
}

/// Discharge one private effect label from every sig in a region, leaving the
/// term structure untouched. Erasure rewrites that also replace nodes (the
/// var-to-cell pass) layer their node cases on top of these hooks.
pub(crate) struct SubtractEffect {
    pub label: Sym,
}

impl SubtractEffect {
    pub(crate) fn sig(&self, sig: &CompSig) -> CompSig {
        let label = self.label;
        let result = sig.result();
        CompSig::new(
            flat_type(result, label).unwrap_or_else(|| {
                Stack::new()
                    .enter(|stk| type_step(stk, result, label))
                    .finish()
            }),
            subtract_row(sig.effects(), label),
        )
    }

    pub(crate) fn ty(&self, ty: &CoreType) -> CoreType {
        let label = self.label;
        flat_type(ty, label)
            .unwrap_or_else(|| Stack::new().enter(|stk| type_step(stk, ty, label)).finish())
    }

    fn fun(&self, sig: &CoreFnSig) -> CoreFnSig {
        let label = self.label;
        Stack::new().enter(|stk| fun_step(stk, sig, label)).finish()
    }
}

/// A type with no component types, discharged in place.
fn flat_type(ty: &CoreType, label: Sym) -> Option<CoreType> {
    match ty {
        CoreType::Source(_) | CoreType::Lowered(LoweredType::Word) => Some(ty.clone()),
        CoreType::Lowered(kind) => Some(CoreType::Lowered(match kind {
            LoweredType::Eff(row) => LoweredType::Eff(subtract_row(row, label)),
            LoweredType::Queue(row) => LoweredType::Queue(subtract_row(row, label)),
            LoweredType::QueueView(row) => LoweredType::QueueView(subtract_row(row, label)),
            LoweredType::Word => unreachable!("word handled above"),
        })),
        CoreType::Thunk(_) | CoreType::Function(_) | CoreType::Ref(_) | CoreType::ReuseToken(_) => {
            None
        }
    }
}

async fn sig_step(stk: &mut Stk, sig: &CompSig, label: Sym) -> CompSig {
    CompSig::new(
        type_step(stk, sig.result(), label).await,
        subtract_row(sig.effects(), label),
    )
}

async fn fun_step(stk: &mut Stk, sig: &CoreFnSig, label: Sym) -> CoreFnSig {
    let mut params = Vec::with_capacity(sig.params().len());
    for param in sig.params() {
        params.push(type_step(stk, param, label).await);
    }
    CoreFnSig::new(
        sig.quantifiers().to_vec(),
        params,
        sig_step(stk, sig.body(), label).await,
    )
}

async fn type_step(stk: &mut Stk, ty: &CoreType, label: Sym) -> CoreType {
    if let Some(flat) = flat_type(ty, label) {
        return flat;
    }
    stk.descend(|stk| async move {
        match ty {
            CoreType::Thunk(sig) => CoreType::Thunk(Box::new(sig_step(stk, sig, label).await)),
            CoreType::Function(sig) => {
                CoreType::Function(Box::new(fun_step(stk, sig, label).await))
            }
            CoreType::Ref(inner) => CoreType::Ref(Box::new(type_step(stk, inner, label).await)),
            CoreType::ReuseToken(inner) => {
                CoreType::ReuseToken(Box::new(type_step(stk, inner, label).await))
            }
            CoreType::Source(_) | CoreType::Lowered(_) => ty.clone(),
        }
    })
    .await
}

impl Rewrite for SubtractEffect {
    type Ctx = ();

    fn function(&mut self, function: &TypedCoreFn, cx: &Self::Ctx) -> TypedCoreFn {
        self.rewrite_function_from_hooks(function, cx)
    }

    fn fn_sig(&mut self, sig: &CoreFnSig, (): &()) -> CoreFnSig {
        self.fun(sig)
    }

    fn comp_sig(&mut self, sig: &CompSig, (): &()) -> CompSig {
        self.sig(sig)
    }

    fn core_type(&mut self, ty: &CoreType, (): &()) -> CoreType {
        self.ty(ty)
    }

    fn instantiation(&mut self, instantiation: &CoreInstantiation, (): &()) -> CoreInstantiation {
        match instantiation {
            CoreInstantiation::Row(row) => CoreInstantiation::Row(subtract_row(row, self.label)),
            CoreInstantiation::Type(_) => instantiation.clone(),
        }
    }
}
