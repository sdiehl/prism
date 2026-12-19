//! State for the linear right-spine ownership pass.

use std::collections::{BTreeMap, VecDeque};

use prism_common::sym::Sym;

use super::super::specialize_support::{free_comp_var_witnesses, free_comp_vars};
use super::super::{CompSig, TypedBinder, TypedComp, TypedCompKind, TypedValue};
use super::scope::ScopeUndo;
use super::{referenced_binding, Set};
use crate::core::fv::BindLiveness;

pub(super) struct SpineStep {
    pub(super) sig: CompSig,
    pub(super) first: Option<TypedComp>,
    pub(super) binder: TypedBinder,
    pub(super) first_refs: BTreeMap<Sym, TypedValue>,
    pub(super) prev_count: usize,
}

pub(super) struct SpineLevel {
    pub(super) sig: CompSig,
    pub(super) binder: TypedBinder,
    pub(super) first: TypedComp,
    pub(super) shared_ops: Vec<TypedValue>,
    pub(super) dead_ops: Vec<TypedValue>,
}

pub(super) struct SpineState {
    pub(super) steps: VecDeque<SpineStep>,
    pub(super) tail: Option<TypedComp>,
    pub(super) live: BindLiveness,
    pub(super) owned: Set,
    pub(super) borrowed: Set,
    pub(super) undo: ScopeUndo,
    pub(super) levels: Vec<SpineLevel>,
}

impl SpineState {
    pub(super) fn new(mut comp: TypedComp, owned: Set, borrowed: Set) -> Self {
        let mut steps = VecDeque::new();
        loop {
            let (sig, kind) = comp.into_parts();
            match kind {
                TypedCompKind::Bind(first, binder, rest) => {
                    steps.push_back(SpineStep {
                        sig,
                        first_refs: free_comp_var_witnesses(&first),
                        first: Some(*first),
                        binder,
                        prev_count: 0,
                    });
                    comp = *rest;
                }
                kind => {
                    comp = TypedComp::new(sig, kind);
                    break;
                }
            }
        }

        let mut live = BindLiveness::from_tail(free_comp_vars(&comp));
        for step in steps.iter_mut().rev() {
            step.prev_count = live.prepend(step.binder.name, step.first_refs.keys());
        }
        Self {
            steps,
            tail: Some(comp),
            live,
            owned,
            borrowed,
            undo: Vec::new(),
            levels: Vec::new(),
        }
    }
}

pub(super) fn alias_source(comp: &TypedComp) -> Option<Sym> {
    match &comp.kind {
        TypedCompKind::Return(value) => referenced_binding(value),
        _ => None,
    }
}
