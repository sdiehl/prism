//! Phase vocabulary and well-formedness checks for typed Core witnesses.

use std::collections::BTreeSet;

use prism_common::sym::Sym;
use smallvec::smallvec;

use crate::types::ty::{EffRow, Work};
use crate::types::Type;

use super::super::super::ownership::{SourceOwned, SourceReused};
use super::super::super::violation::{QuantifierKind, Site, Violation};
use super::super::super::{
    ArenaPrepared, CompSig, CoreFnSig, CoreInstantiation, CoreQuantifier, CoreType, EffectLowered,
    Elaborated, LoweredType, Owned, ReuseLowered,
};
use super::Checker;

mod sealed {
    pub trait Sealed {}
}

/// A typed-Core stage with a fixed legal node vocabulary.
pub trait TypedCorePhase: sealed::Sealed {
    #[doc(hidden)]
    const ALLOW_EFFECT_NODES: bool;
    #[doc(hidden)]
    const ALLOW_INIT_AT_NODES: bool;
    #[doc(hidden)]
    const ALLOW_REF_NODES: bool;
    #[doc(hidden)]
    const ALLOW_RC_NODES: bool;
    #[doc(hidden)]
    const ALLOW_REUSE_NODES: bool;
    #[doc(hidden)]
    const ALLOW_LOWERED_ABI: bool;
    #[doc(hidden)]
    const NAME: &'static str;
}

macro_rules! phase {
    ($phase:ty, $name:literal, $effect:literal, $init_at:literal, $refs:literal, $rc:literal, $reuse:literal, $lowered:literal) => {
        impl sealed::Sealed for $phase {}
        impl TypedCorePhase for $phase {
            const ALLOW_EFFECT_NODES: bool = $effect;
            const ALLOW_INIT_AT_NODES: bool = $init_at;
            const ALLOW_REF_NODES: bool = $refs;
            const ALLOW_RC_NODES: bool = $rc;
            const ALLOW_REUSE_NODES: bool = $reuse;
            const ALLOW_LOWERED_ABI: bool = $lowered;
            const NAME: &'static str = $name;
        }
    };
}

phase!(
    Elaborated,
    "elaborated",
    true,
    false,
    false,
    false,
    false,
    false
);
phase!(
    ArenaPrepared,
    "arena-prepared",
    true,
    true,
    false,
    false,
    false,
    false
);
phase!(
    EffectLowered,
    "effect-lowered",
    false,
    true,
    true,
    false,
    false,
    true
);
phase!(
    SourceOwned,
    "source-owned",
    true,
    false,
    false,
    true,
    false,
    false
);
phase!(
    SourceReused,
    "source-reused",
    true,
    false,
    false,
    true,
    true,
    false
);
phase!(Owned, "owned", false, true, true, true, false, true);
phase!(
    ReuseLowered,
    "reuse-lowered",
    false,
    true,
    true,
    true,
    true,
    true
);

impl<P: TypedCorePhase> Checker<'_, P> {
    pub(super) fn check_instantiation(&mut self, arguments: &[CoreInstantiation]) {
        for argument in arguments {
            match argument {
                CoreInstantiation::Type(ty) => self.check_source_type(ty),
                CoreInstantiation::Row(row) => self.check_row(row),
            }
        }
    }

    pub(super) fn check_fn_sig(&mut self, signature: &CoreFnSig) {
        for parameter in signature.params() {
            self.check_core_type(parameter);
        }
        self.check_sig(signature.body());
    }

    pub(super) fn check_sig(&mut self, signature: &CompSig) {
        self.check_core_type(signature.result());
        self.check_row(signature.effects());
    }

    pub(super) fn check_core_type(&mut self, ty: &CoreType) {
        enum Check<'a> {
            Type(&'a CoreType),
            Sig(&'a CompSig),
            Row(&'a EffRow),
            Restore(BTreeSet<Sym>, BTreeSet<Sym>),
        }
        let mut pending: Work<Check<'_>> = smallvec![Check::Type(ty)];
        while let Some(check) = pending.pop() {
            let ty = match check {
                Check::Type(t) => t,
                Check::Sig(sig) => {
                    pending.push(Check::Row(sig.effects()));
                    pending.push(Check::Type(sig.result()));
                    continue;
                }
                Check::Row(row) => {
                    self.check_row(row);
                    continue;
                }
                Check::Restore(types, rows) => {
                    self.allowed_types = types;
                    self.allowed_rows = rows;
                    continue;
                }
            };
            match ty {
                CoreType::Source(ty) => self.check_source_type(ty),
                CoreType::Thunk(signature) => pending.push(Check::Sig(signature)),
                CoreType::Function(signature) => {
                    let old_types = self.allowed_types.clone();
                    let old_rows = self.allowed_rows.clone();
                    let mut local_types = BTreeSet::new();
                    let mut local_rows = BTreeSet::new();
                    for quantifier in signature.quantifiers() {
                        match quantifier {
                            CoreQuantifier::Type(name) => {
                                if local_rows.contains(name) || !local_types.insert(*name) {
                                    self.fail(Violation::DuplicateQuantifier {
                                        kind: QuantifierKind::Type,
                                        nested: true,
                                        name: *name,
                                    });
                                }
                                self.allowed_types.insert(*name);
                            }
                            CoreQuantifier::Row(name) => {
                                if local_types.contains(name) || !local_rows.insert(*name) {
                                    self.fail(Violation::DuplicateQuantifier {
                                        kind: QuantifierKind::Row,
                                        nested: true,
                                        name: *name,
                                    });
                                }
                                self.allowed_rows.insert(*name);
                            }
                        }
                    }
                    pending.push(Check::Restore(old_types, old_rows));
                    pending.push(Check::Sig(signature.body()));
                    pending.extend(signature.params().iter().rev().map(Check::Type));
                }
                CoreType::Ref(inner) | CoreType::ReuseToken(inner) => {
                    pending.push(Check::Type(inner));
                }
                CoreType::Lowered(kind) => {
                    if !P::ALLOW_LOWERED_ABI {
                        self.fail(Violation::LoweredAbiIllegal {
                            phase: P::NAME,
                            found: kind.clone(),
                        });
                    }
                    match kind {
                        LoweredType::Word => {}
                        LoweredType::Eff(row)
                        | LoweredType::Queue(row)
                        | LoweredType::QueueView(row) => self.check_row(row),
                    }
                }
            }
        }
    }

    pub(super) fn check_source_type(&mut self, ty: &Type) {
        self.source(CheckSource::Witness(ty));
    }

    /// The scoped worker behind [`Self::check_source_type`]. `bound` carries
    /// the `RowForall` binders crossed inside the type on the way to this
    /// subterm (the same scoping [`Type::free_row_vars`] applies): a row tail
    /// or label argument the type itself quantifies is legitimate even though
    /// no enclosing function quantifier admits it.
    fn source_witness(&mut self, ty: &Type, bound: &[Sym]) {
        let mut existentials = BTreeSet::new();
        ty.free_exist(&mut existentials);
        if !existentials.is_empty() {
            self.fail(Violation::UnsolvedMeta {
                kind: QuantifierKind::Type,
                ty: ty.clone(),
            });
        }
        let mut row_existentials = BTreeSet::new();
        ty.free_exist_row(&mut row_existentials);
        if !row_existentials.is_empty() {
            self.fail(Violation::UnsolvedMeta {
                kind: QuantifierKind::Row,
                ty: ty.clone(),
            });
        }
        let mut type_variables = BTreeSet::new();
        ty.free_ty_vars(&mut type_variables);
        let unbound_types: Vec<_> = type_variables
            .difference(&self.allowed_types)
            .copied()
            .collect();
        for name in unbound_types {
            self.fail(Violation::UnboundRigid {
                kind: QuantifierKind::Type,
                name,
                ty: ty.clone(),
            });
        }
        let mut row_variables = BTreeSet::new();
        ty.free_row_vars(&mut row_variables);
        let unbound_rows: Vec<_> = row_variables
            .difference(&self.allowed_rows)
            .filter(|name| !bound.contains(name))
            .copied()
            .collect();
        for name in unbound_rows {
            self.fail(Violation::UnboundRigid {
                kind: QuantifierKind::Row,
                name,
                ty: ty.clone(),
            });
        }
    }

    pub(super) fn check_row(&mut self, row: &EffRow) {
        self.source(CheckSource::Row(row));
    }

    fn row_witness(&mut self, row: &EffRow, bound: &[Sym]) {
        if !row.is_canonical() {
            self.fail(Violation::RowNotCanonical { row: row.clone() });
        }
        let mut exists = BTreeSet::new();
        row.free_exist_row(&mut exists);
        if !exists.is_empty() {
            self.fail(Violation::UnsolvedRowMeta { row: row.clone() });
        }
        if let EffRow::Var(name) = row.tail() {
            if !bound.contains(name) && !self.allowed_rows.contains(name) {
                self.fail(Violation::UnboundRigidRow { name: *name });
            }
        }
    }

    fn source(&mut self, root: CheckSource<'_>) {
        let mut pending: Work<CheckSource<'_>> = smallvec![root];
        let mut bound: Work<Sym> = Work::new();
        while let Some(task) = pending.pop() {
            let ty = match task {
                CheckSource::Witness(ty) => {
                    self.source_witness(ty, &bound);
                    ty
                }
                CheckSource::Inner(ty) => ty,
                CheckSource::Leave => {
                    bound.pop();
                    continue;
                }
                CheckSource::Row(row) => {
                    self.row_witness(row, &bound);
                    for label in row.labels().into_iter().rev() {
                        pending.extend(label.args.iter().rev().map(CheckSource::Witness));
                    }
                    continue;
                }
            };
            match ty {
                Type::RowForall(name, body) => {
                    bound.push(*name);
                    pending.push(CheckSource::Leave);
                    pending.push(CheckSource::Inner(body));
                }
                Type::Forall(_, body) | Type::OrNull(body) | Type::Coeffect(body, _) => {
                    pending.push(CheckSource::Inner(body));
                }
                Type::Fun(params, row, result) => {
                    pending.push(CheckSource::Inner(result));
                    pending.push(CheckSource::Row(row));
                    pending.extend(params.iter().rev().map(CheckSource::Inner));
                }
                Type::Con(_, args) | Type::Tuple(args) | Type::UnboxedTuple(args) => {
                    pending.extend(args.iter().rev().map(CheckSource::Inner));
                }
                Type::UnboxedRecord(fields) => {
                    pending.extend(fields.iter().rev().map(|(_, t)| CheckSource::Inner(t)));
                }
                Type::App(head, arg) => {
                    pending.push(CheckSource::Inner(arg));
                    pending.push(CheckSource::Inner(head));
                }
                Type::Row(row) => pending.push(CheckSource::Row(row)),
                Type::Unit
                | Type::Int
                | Type::I64
                | Type::U64
                | Type::Bool
                | Type::Float
                | Type::Char
                | Type::Str
                | Type::Var(_)
                | Type::Exist(_)
                | Type::Nat(_) => {}
            }
        }
    }

    pub(super) fn require_effect_node(&mut self, node: &'static str) {
        if !P::ALLOW_EFFECT_NODES {
            self.fail(Violation::PhaseIllegal {
                what: Site::At(node),
                phase: P::NAME,
            });
        }
    }

    pub(super) fn require_init_at_node(&mut self, node: &'static str) {
        if !P::ALLOW_INIT_AT_NODES {
            self.fail(Violation::PhaseIllegal {
                what: Site::At(node),
                phase: P::NAME,
            });
        }
    }

    pub(super) fn require_ref_node(&mut self, node: &'static str) {
        if !P::ALLOW_REF_NODES {
            self.fail(Violation::PhaseIllegal {
                what: Site::At(node),
                phase: P::NAME,
            });
        }
    }

    pub(super) fn require_rc_node(&mut self, node: &'static str) {
        if !P::ALLOW_RC_NODES {
            self.fail(Violation::PhaseIllegal {
                what: Site::At(node),
                phase: P::NAME,
            });
        }
    }

    pub(super) fn require_reuse_node(&mut self, node: &'static str) {
        if !P::ALLOW_REUSE_NODES {
            self.fail(Violation::PhaseIllegal {
                what: Site::At(node),
                phase: P::NAME,
            });
        }
    }
}

enum CheckSource<'a> {
    Witness(&'a Type),
    Inner(&'a Type),
    Row(&'a EffRow),
    Leave,
}
