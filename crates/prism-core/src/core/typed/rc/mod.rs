//! Reference-count insertion for witness-carrying Core.

mod census;
mod ops;
mod rename;
mod scope;
mod spine;
#[cfg(test)]
mod tests;
mod worklist;

use std::collections::BTreeSet;

use crate::core::fbip::Sigs;
use crate::types::scalar_plan;
use prism_common::sym::Sym;

use super::ownership::SourceOwned;
use super::{
    EffectLowered, Elaborated, Owned, TypedCore, TypedValue, TypedValueKind, UncheckedTypedCore,
};

pub(super) fn insert_source(
    core: TypedCore<Elaborated>,
    sigs: &Sigs,
) -> UncheckedTypedCore<SourceOwned> {
    worklist::insert(core, sigs)
}

type Set = BTreeSet<Sym>;

/// Insert precise reference-count operations without erasing type witnesses.
#[must_use]
pub fn insert_rc(core: TypedCore<EffectLowered>, sigs: &Sigs) -> UncheckedTypedCore<Owned> {
    worklist::insert(core, sigs)
}

/// Keep the calling convention but retain borrowed aliases explicitly in
/// functions where the shorter loan-based insertion was refused.
#[must_use]
pub fn insert_rc_except(
    core: TypedCore<EffectLowered>,
    sigs: &Sigs,
    conservative: &Set,
) -> UncheckedTypedCore<Owned> {
    worklist::insert_except(core, sigs, conservative)
}

#[cfg(feature = "test-hooks")]
pub(super) fn inject_surplus_token(functions: &mut [super::TypedCoreFn]) {
    for function in functions {
        if let Some(param) = function.params.first() {
            let witness = TypedValue::new(
                param.ty.clone(),
                TypedValueKind::Var {
                    name: param.name,
                    instantiation: Vec::new(),
                },
            );
            let body = std::mem::replace(&mut function.body, super::TypedComp::unit());
            function.body = ops::dup(witness, body);
            break;
        }
    }
}

fn borrowed_at(mask: Option<&[bool]>, index: usize) -> bool {
    mask.is_some_and(|entries| entries.get(index).copied().unwrap_or(false))
}

fn referenced_binding(mut value: &TypedValue) -> Option<Sym> {
    loop {
        match &value.kind {
            TypedValueKind::Var { name, .. } => return Some(*name),
            TypedValueKind::Reinterpret(inner)
            | TypedValueKind::LoweredRepr {
                value: inner,
                proof: _,
            }
            | TypedValueKind::NewtypeRepr { value: inner, .. } => value = inner,
            _ => return None,
        }
    }
}

// Preserve emission order even for unordered input iterators.
fn by_name(syms: impl IntoIterator<Item = Sym>) -> Vec<Sym> {
    let mut names: Vec<Sym> = syms.into_iter().collect();
    names.sort_by(|lhs, rhs| lhs.as_str().cmp(rhs.as_str()));
    names
}

fn anchored_borrow_arg(value: &TypedValue) -> bool {
    referenced_binding(value).is_some() || scalar_without_cell(&value.kind)
}

fn scalar_without_cell(mut kind: &TypedValueKind) -> bool {
    while let TypedValueKind::Reinterpret(inner)
    | TypedValueKind::LoweredRepr {
        value: inner,
        proof: _,
    }
    | TypedValueKind::NewtypeRepr { value: inner, .. } = kind
    {
        kind = &inner.kind;
    }
    kind.literal_scalar_type()
        .and_then(|ty| scalar_plan(&ty).ok())
        .is_some_and(|plan| !plan.owns_fresh_cell())
}
