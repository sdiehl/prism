//! Constraint solving for reconstructed typed-Core witnesses.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::ControlFlow;

use crate::core::typed::{run_native, Depth};
use crate::types::coeffect::CoeffectFact;
use crate::types::variance::{Variance, Variances};
use prism_common::sym::Sym;
use prism_common::worklist;
use std::sync::Arc;

use crate::types::ty::{EffRow, Label};
use crate::types::Type;

use super::super::verify::union_rows as canonical_union_rows;
use super::super::violation::{
    MetaKind, MetaVar, RowUnionError, SolveError, SolveRelation, Within,
};
use super::super::{
    CompSig, CoreFnSig, CoreInstantiation, CoreQuantifier, CoreType, CoreTypePart, LoweredType,
};
use super::env::lower_value_type;

#[derive(Clone, Default)]
pub(super) struct Solver {
    variances: Option<Arc<Variances>>,
    next: u32,
    pub(super) core: BTreeMap<u32, CoreType>,
    pub(super) types: BTreeMap<u32, Type>,
    rows: BTreeMap<u32, EffRow>,
    pub(super) int_defaults: BTreeSet<u32>,
    latent_defaults: BTreeSet<u32>,
    instantiation_rows: BTreeSet<u32>,
    shield_rows: BTreeSet<u32>,
    shield_alias: BTreeMap<u32, u32>,
}

impl Solver {
    pub(super) fn with_variances(variances: Option<Arc<Variances>>) -> Self {
        Self {
            variances,
            ..Self::default()
        }
    }

    pub(super) const fn fresh_core(&mut self) -> CoreType {
        let id = self.bump();
        CoreType::Source(Type::Exist(id))
    }

    pub(super) const fn fresh_type(&mut self) -> Type {
        let id = self.bump();
        Type::Exist(id)
    }

    pub(super) fn fresh_int_core(&mut self) -> CoreType {
        let id = self.bump();
        self.int_defaults.insert(id);
        CoreType::Source(Type::Exist(id))
    }

    // The row of a closure nothing has demanded yet. It is bounded below by
    // what the body performs and stays open for a consumer whose row the
    // closure helps determine; a consumer that merely admits more effects than
    // the body has must not make the closure describe itself as performing
    // them, so `subsume_row` leaves this variable at its lower bound.
    pub(super) fn fresh_latent_row(&mut self) -> EffRow {
        let id = self.bump();
        self.latent_defaults.insert(id);
        EffRow::Exist(id)
    }

    // Settle an undemanded closure's row at its lower bound. Resolution leaves
    // the variable bare only while no join from below has given it a label, so
    // the bound is the empty row; solving it keeps an unsolved variable out of
    // the structural comparisons a witness has to survive.
    fn settle_latent(&mut self, row: &EffRow) -> EffRow {
        if let EffRow::Exist(id) = self.resolve_row(row) {
            if self.latent_defaults.contains(&id) {
                self.rows.insert(id, EffRow::Empty);
                return EffRow::Empty;
            }
        }
        self.resolve_row(row)
    }

    pub(super) const fn fresh_row(&mut self) -> EffRow {
        let id = self.bump();
        EffRow::Exist(id)
    }

    const fn bump(&mut self) -> u32 {
        let id = self.next;
        self.next = self
            .next
            .checked_add(1)
            .expect("typed builder metavariable overflow");
        id
    }

    pub(super) fn fresh_instantiation(
        &mut self,
        quantifiers: &[CoreQuantifier],
    ) -> Vec<CoreInstantiation> {
        quantifiers
            .iter()
            .map(|quantifier| match quantifier {
                CoreQuantifier::Type(_) => CoreInstantiation::Type(self.fresh_type()),
                CoreQuantifier::Row(_) => {
                    let row = self.fresh_row();
                    if let EffRow::Exist(id) = row {
                        self.instantiation_rows.insert(id);
                    }
                    CoreInstantiation::Row(row)
                }
            })
            .collect()
    }

    pub(super) fn resolve_core(&self, ty: &CoreType) -> CoreType {
        // A scalar source type resolves to itself.
        if let CoreType::Source(source) = ty {
            if is_scalar(source) {
                return lower_value_type(source);
            }
        }
        run_native(self.resolve_core_step(&mut Depth::native(), ty))
    }

    async fn resolve_core_step(&self, depth: &mut Depth<'_>, ty: &CoreType) -> CoreType {
        match ty {
            CoreType::Source(Type::Exist(id)) if self.core.contains_key(id) => {
                depth
                    .descend(async |depth| self.resolve_core_step(depth, &self.core[id]).await)
                    .await
            }
            CoreType::Source(ty) => {
                let resolved = self.resolve_type_child(depth, ty).await;
                if let Type::Exist(id) = resolved {
                    if let Some(core) = self.core.get(&id) {
                        return depth
                            .descend(async |depth| self.resolve_core_step(depth, core).await)
                            .await;
                    }
                }
                lower_value_type(&resolved)
            }
            CoreType::Thunk(sig) => {
                CoreType::Thunk(Box::new(self.resolve_sig_step(depth, sig).await))
            }
            CoreType::Function(sig) => {
                CoreType::Function(Box::new(self.resolve_fn_sig_step(depth, sig).await))
            }
            CoreType::Ref(inner) => CoreType::Ref(Box::new(
                depth
                    .descend(async |depth| self.resolve_core_step(depth, inner).await)
                    .await,
            )),
            CoreType::ReuseToken(inner) => CoreType::ReuseToken(Box::new(
                depth
                    .descend(async |depth| self.resolve_core_step(depth, inner).await)
                    .await,
            )),
            CoreType::Lowered(kind) => CoreType::Lowered(match kind {
                LoweredType::Word => LoweredType::Word,
                LoweredType::Eff(row) => LoweredType::Eff(self.resolve_row(row)),
                LoweredType::Queue(row) => LoweredType::Queue(self.resolve_row(row)),
                LoweredType::QueueView(row) => LoweredType::QueueView(self.resolve_row(row)),
            }),
        }
    }

    // Reveal only enough structure to choose a Core typing rule. Keeping the
    // interior witnesses un-zonked is important for subsumption: an expected
    // function row may still carry the original flexible tail whose lower
    // bound has already accumulated labels from an earlier argument.
    pub(super) fn resolve_core_head(&self, ty: &CoreType) -> CoreType {
        // Rebinding shortens the argument's lifetime to one the solver's own
        // table entries share.
        let mut ty = ty;
        loop {
            let CoreType::Source(source @ Type::Exist(id)) = ty else {
                return ty.clone();
            };
            if let Some(core) = self.core.get(id) {
                ty = core;
                continue;
            }
            let resolved = self.resolve_type(source);
            if let Type::Exist(id) = resolved {
                if let Some(core) = self.core.get(&id) {
                    ty = core;
                    continue;
                }
            }
            return lower_value_type(&resolved);
        }
    }

    async fn resolve_sig_step(&self, depth: &mut Depth<'_>, sig: &CompSig) -> CompSig {
        CompSig::new(
            depth
                .descend(async |depth| self.resolve_core_step(depth, sig.result()).await)
                .await,
            self.resolve_row(sig.effects()),
        )
    }

    async fn resolve_fn_sig_step(&self, depth: &mut Depth<'_>, sig: &CoreFnSig) -> CoreFnSig {
        CoreFnSig::new(
            sig.quantifiers().to_vec(),
            worklist::map(sig.params(), async |ty| {
                depth
                    .descend(async |depth| self.resolve_core_step(depth, ty).await)
                    .await
            })
            .await,
            self.resolve_sig_step(depth, sig.body()).await,
        )
    }

    // Whether resolution returns the type as written: it names no solved
    // metavariable and has no component that could.
    fn is_resolved(&self, ty: &Type) -> bool {
        match ty {
            Type::Exist(id) => !self.types.contains_key(id),
            other => is_scalar(other),
        }
    }

    pub(super) fn resolve_type(&self, ty: &Type) -> Type {
        if self.is_resolved(ty) {
            return ty.clone();
        }
        run_native(self.resolve_type_step(&mut Depth::native(), ty))
    }

    async fn resolve_type_child(&self, depth: &mut Depth<'_>, ty: &Type) -> Type {
        if self.is_resolved(ty) {
            return ty.clone();
        }
        depth
            .descend(async |depth| self.resolve_type_step(depth, ty).await)
            .await
    }

    async fn resolve_types(&self, depth: &mut Depth<'_>, types: &[Type]) -> Vec<Type> {
        worklist::map(types, async |ty| self.resolve_type_child(depth, ty).await).await
    }

    async fn resolve_type_step(&self, depth: &mut Depth<'_>, ty: &Type) -> Type {
        match ty {
            Type::Exist(id) if self.types.contains_key(id) => {
                self.resolve_type_child(depth, &self.types[id]).await
            }
            Type::Forall(name, body) => {
                Type::Forall(*name, Box::new(self.resolve_type_child(depth, body).await))
            }
            Type::RowForall(name, body) => {
                Type::RowForall(*name, Box::new(self.resolve_type_child(depth, body).await))
            }
            Type::Fun(params, row, result) => Type::Fun(
                self.resolve_types(depth, params).await,
                self.resolve_row_child(depth, row).await,
                Box::new(self.resolve_type_child(depth, result).await),
            ),
            Type::Con(name, args) => Type::Con(*name, self.resolve_types(depth, args).await),
            Type::App(head, arg) => Type::app(
                self.resolve_type_child(depth, head).await,
                self.resolve_type_child(depth, arg).await,
            ),
            Type::Tuple(fields) => Type::Tuple(self.resolve_types(depth, fields).await),
            Type::UnboxedTuple(fields) => {
                Type::UnboxedTuple(self.resolve_types(depth, fields).await)
            }
            Type::UnboxedRecord(fields) => Type::UnboxedRecord(
                worklist::map(fields, async |(name, ty)| {
                    (*name, self.resolve_type_child(depth, ty).await)
                })
                .await,
            ),
            Type::OrNull(inner) => {
                Type::OrNull(Box::new(self.resolve_type_child(depth, inner).await))
            }
            Type::Row(row) => Type::Row(self.resolve_row_child(depth, row).await),
            Type::Coeffect(inner, row) => Type::Coeffect(
                Box::new(self.resolve_type_child(depth, inner).await),
                row.clone(),
            ),
            _ => ty.clone(),
        }
    }

    // Whether resolution returns the row as written: a terminal tail with
    // no solution.
    fn is_resolved_row(&self, row: &EffRow) -> bool {
        match row {
            EffRow::Extend(..) => false,
            EffRow::Exist(id) => !self.rows.contains_key(id),
            _ => true,
        }
    }

    pub(super) fn resolve_row(&self, row: &EffRow) -> EffRow {
        if self.is_resolved_row(row) {
            return row.clone();
        }
        run_native(self.resolve_row_step(&mut Depth::native(), row))
    }

    async fn resolve_row_child(&self, depth: &mut Depth<'_>, row: &EffRow) -> EffRow {
        if self.is_resolved_row(row) {
            return row.clone();
        }
        depth
            .descend(async |depth| self.resolve_row_step(depth, row).await)
            .await
    }

    async fn resolve_row_step(&self, depth: &mut Depth<'_>, row: &EffRow) -> EffRow {
        // Collect the concrete head labels as written (resolving each label's
        // args), preserving their multiplicity: a `mask<E>` puts both of its `E`
        // copies here, and both must survive. Then resolve the tail variable
        // once and merge the head into it. The merge depends on what the tail
        // variable stands for. A quantifier instantiation (minted by
        // `fresh_instantiation`) sits under a declared head, so its content is
        // by construction the demand BEYOND that head (`subsume_row` consumes
        // one-to-one and routes only the surplus there): the head concatenates
        // onto it, preserving a genuinely stacked handler level. Every other
        // tail is ambient threading, where a head label merely coincides with
        // the same label surfaced by resolving the shared variable (a handler
        // arm's `{IO | outer}` whose outer row also absorbed that IO), so the
        // head MAX-merges into it (max(1,1) = 1) exactly as `union_rows` would.
        let mut head: Vec<Label> = Vec::new();
        let mut cur = row;
        loop {
            match cur {
                EffRow::Exist(id) if self.rows.contains_key(id) => {
                    let tail = self.resolve_row_child(depth, &self.rows[id]).await;
                    // A shield alias exists precisely to keep a union-built
                    // row's surface tail ambient-kind. While its content is
                    // still an unsolved instantiation existential, resolving
                    // through it would re-expose the raw variable and let a
                    // later resolve concatenate; keep the alias as the
                    // terminal until the content is concrete.
                    if self.shield_rows.contains(id)
                        && matches!(&tail, EffRow::Exist(raw) if !self.rows.contains_key(raw))
                    {
                        return EffRow::canonical(head, EffRow::Exist(*id));
                    }
                    if self.instantiation_rows.contains(id) {
                        return EffRow::canonical(
                            head.into_iter().chain(tail.labels().into_iter().cloned()),
                            tail.tail().clone(),
                        );
                    }
                    let head_row = EffRow::canonical(head.iter().cloned(), EffRow::Empty);
                    // A shared label with clashing non-empty args falls back
                    // to concatenation, the pre-existing behavior there.
                    return canonical_union_rows(&head_row, &tail).unwrap_or_else(|_| {
                        EffRow::canonical(
                            head.into_iter().chain(tail.labels().into_iter().cloned()),
                            tail.tail().clone(),
                        )
                    });
                }
                EffRow::Extend(label, rest) => {
                    head.push(Label {
                        name: label.name,
                        args: self.resolve_types(depth, &label.args).await,
                    });
                    cur = rest;
                }
                // Terminal tail: Empty, an unbound row var, or an unbound Exist.
                _ => return EffRow::canonical(head, cur.clone()),
            }
        }
    }

    pub(super) fn unify_core(
        &mut self,
        left: &CoreType,
        right: &CoreType,
    ) -> Result<(), SolveError> {
        run_native(self.unify_core_step(&mut Depth::native(), left, right))
    }

    async fn unify_core_step(
        &mut self,
        depth: &mut Depth<'_>,
        left: &CoreType,
        right: &CoreType,
    ) -> Result<(), SolveError> {
        let left = self.resolve_core(left);
        let right = self.resolve_core(right);
        if left == right {
            return Ok(());
        }
        match (&left, &right) {
            // Keep source metavariables in the source substitution table so
            // the same solution also zonks explicit type instantiations. The
            // Core table is reserved for a placeholder that is discovered to
            // have a genuinely non-source CBPV shape (Function/Thunk/etc.).
            (CoreType::Source(a), CoreType::Source(b)) => self.unify_type_step(depth, a, b).await,
            (CoreType::Source(Type::Exist(id)), other)
            | (other, CoreType::Source(Type::Exist(id))) => {
                if core_occurs(*id, other) {
                    return Err(SolveError::Occurs {
                        meta: MetaVar {
                            kind: MetaKind::Core,
                            id: *id,
                        },
                        within: Within::Core(other.clone()),
                    });
                }
                self.core.insert(*id, other.clone());
                Ok(())
            }
            (CoreType::Thunk(a), CoreType::Thunk(b)) => self.unify_sig_step(depth, a, b).await,
            (CoreType::Function(a), CoreType::Function(b)) => {
                self.unify_fn_sig_step(depth, a, b).await
            }
            (CoreType::Ref(a), CoreType::Ref(b))
            | (CoreType::ReuseToken(a), CoreType::ReuseToken(b)) => {
                depth
                    .descend(async |depth| self.unify_core_step(depth, a, b).await)
                    .await
            }
            _ => Err(SolveError::Core {
                relation: SolveRelation::Unify,
                operands: Box::new((left.clone(), right.clone())),
            }),
        }
    }

    async fn unify_sig_step(
        &mut self,
        depth: &mut Depth<'_>,
        left: &CompSig,
        right: &CompSig,
    ) -> Result<(), SolveError> {
        depth
            .descend(async |depth| {
                self.unify_core_step(depth, left.result(), right.result())
                    .await
            })
            .await
            .map_err(|error| error.at("computation result"))?;
        depth
            .descend(async |depth| {
                self.unify_row_step(depth, left.effects(), right.effects())
                    .await
            })
            .await
            .map_err(|error| error.at("computation effects"))
    }

    async fn unify_fn_sig_step(
        &mut self,
        depth: &mut Depth<'_>,
        left: &CoreFnSig,
        right: &CoreFnSig,
    ) -> Result<(), SolveError> {
        if left.quantifiers() != right.quantifiers() || left.params().len() != right.params().len()
        {
            return Err(SolveError::Signature {
                relation: SolveRelation::Unify,
                operands: Box::new((left.clone(), right.clone())),
            });
        }
        for (a, b) in left.params().iter().zip(right.params()) {
            depth
                .descend(async |depth| self.unify_core_step(depth, a, b).await)
                .await
                .map_err(|error| error.at("function parameter"))?;
        }
        self.unify_sig_step(depth, left.body(), right.body())
            .await
            .map_err(|error| error.at("function body"))
    }

    pub(super) fn subsume_core(
        &mut self,
        actual: &CoreType,
        expected: &CoreType,
    ) -> Result<(), SolveError> {
        run_native(self.subsume_core_step(&mut Depth::native(), actual, expected))
    }

    async fn subsume_core_step(
        &mut self,
        depth: &mut Depth<'_>,
        actual: &CoreType,
        expected: &CoreType,
    ) -> Result<(), SolveError> {
        let actual = self.resolve_core_head(actual);
        let expected = self.resolve_core_head(expected);
        if actual == expected {
            return Ok(());
        }
        match (&actual, &expected) {
            (CoreType::Source(Type::Exist(_)), _) | (_, CoreType::Source(Type::Exist(_))) => {
                depth
                    .descend(async |depth| self.unify_core_step(depth, &actual, &expected).await)
                    .await
            }
            (CoreType::Source(a), CoreType::Source(b)) => {
                depth
                    .descend(async |depth| {
                        self.relate_type_step(depth, a, b, Variance::Covariant)
                            .await
                    })
                    .await
            }
            (CoreType::Thunk(a), CoreType::Thunk(b)) => self.subsume_sig_step(depth, a, b).await,
            (CoreType::Function(a), CoreType::Function(b)) => {
                self.subsume_fn_sig_step(depth, a, b).await
            }
            (CoreType::Ref(a), CoreType::Ref(b))
            | (CoreType::ReuseToken(a), CoreType::ReuseToken(b)) => {
                depth
                    .descend(async |depth| self.unify_core_step(depth, a, b).await)
                    .await
            }
            _ => Err(SolveError::Core {
                relation: SolveRelation::Subtype,
                operands: Box::new((actual.clone(), expected.clone())),
            }),
        }
    }

    pub(super) fn subsume_sig(
        &mut self,
        actual: &CompSig,
        expected: &CompSig,
    ) -> Result<(), SolveError> {
        run_native(self.subsume_sig_step(&mut Depth::native(), actual, expected))
    }

    async fn subsume_sig_step(
        &mut self,
        depth: &mut Depth<'_>,
        actual: &CompSig,
        expected: &CompSig,
    ) -> Result<(), SolveError> {
        depth
            .descend(async |depth| {
                self.subsume_core_step(depth, actual.result(), expected.result())
                    .await
            })
            .await?;
        depth
            .descend(async |depth| {
                self.subsume_row_step(depth, actual.effects(), expected.effects())
                    .await
            })
            .await
    }

    async fn subsume_fn_sig_step(
        &mut self,
        depth: &mut Depth<'_>,
        actual: &CoreFnSig,
        expected: &CoreFnSig,
    ) -> Result<(), SolveError> {
        if actual.quantifiers() != expected.quantifiers()
            || actual.params().len() != expected.params().len()
        {
            return Err(SolveError::Signature {
                relation: SolveRelation::Subtype,
                operands: Box::new((actual.clone(), expected.clone())),
            });
        }
        for (actual, expected) in actual.params().iter().zip(expected.params()) {
            depth
                .descend(async |depth| self.unify_core_step(depth, actual, expected).await)
                .await?;
        }
        self.subsume_sig_step(depth, actual.body(), expected.body())
            .await
    }

    async fn subsume_row_step(
        &mut self,
        depth: &mut Depth<'_>,
        actual: &EffRow,
        expected: &EffRow,
    ) -> Result<(), SolveError> {
        let flexible_expected = match expected.tail() {
            EffRow::Exist(id) => Some(*id),
            _ => None,
        };
        let actual = self.resolve_row(actual);
        let expected = self.resolve_row(expected);
        if actual == expected || actual == EffRow::Empty {
            return Ok(());
        }
        // An undemanded closure's latent row behaves like the empty row it is
        // about to become: resolution leaves it bare only while no join from
        // below has given it a label, and the empty row is included in every
        // upper bound, which is what the short circuit above already says about
        // a pure computation. Solving it here would instead copy the consumer's
        // row onto a closure that performs none of it, and a closure that
        // describes itself as effectful costs a slower lowering rung. The one
        // demand that constrains more than an upper bound names labels and still has an
        // open tail: a container element or a parameter row this closure helps
        // determine, where the binder that names the closure records exactly
        // that row, so the two must stay the same variable.
        if let EffRow::Exist(id) = actual {
            let demanding =
                !expected.labels().is_empty() && matches!(expected.tail(), EffRow::Exist(_));
            if self.latent_defaults.contains(&id) && !demanding {
                return Ok(());
            }
        }
        if matches!(actual, EffRow::Exist(_)) || matches!(expected, EffRow::Exist(_)) {
            return depth
                .descend(async |depth| self.unify_row_step(depth, &actual, &expected).await)
                .await;
        }
        // A row is a multiset: each expected occurrence covers exactly one
        // actual occurrence, so a demand `mask<E>` raised to two `E`s is
        // never absorbed by a single expected `E`. The first unconsumed
        // name-match wins, mirroring the source checker's `rewrite_row`. A
        // surplus occurrence is treated exactly like a label absent by name:
        // with a flexible expected tail it grows the variable through
        // `constrain_row_join` below, so a call-site row instantiation carries
        // the surplus copy (this is what lets the independent verifier enforce
        // multiplicity under rigid tails); against a closed or rigid-`Var`
        // tail it has no absorber and the subrow fails.
        let expected_labels = expected.labels();
        let mut consumed = vec![false; expected_labels.len()];
        let mut unmatched = Vec::new();
        for label in actual.labels() {
            let found = expected_labels
                .iter()
                .enumerate()
                .find(|(index, wanted)| !consumed[*index] && wanted.name == label.name);
            let Some((index, wanted)) = found else {
                if flexible_expected.is_some() {
                    unmatched.push(label.clone());
                    continue;
                }
                return Err(SolveError::Row {
                    relation: SolveRelation::Subrow,
                    left: actual.clone(),
                    right: expected.clone(),
                });
            };
            consumed[index] = true;
            if label.args.len() != wanted.args.len() {
                return Err(SolveError::LabelNotIncluded {
                    label: label.clone(),
                    row: expected.clone(),
                });
            }
            for (actual, expected) in label.args.iter().zip(&wanted.args) {
                self.unify_type_step(depth, actual, expected).await?;
            }
        }
        if let Some(id) = flexible_expected {
            let target = EffRow::Exist(id);
            let surplus = EffRow::canonical(unmatched, actual.tail().clone());
            return depth
                .descend(async |depth| self.constrain_row_join_step(depth, &target, &surplus).await)
                .await;
        }
        match actual.tail() {
            EffRow::Empty => Ok(()),
            EffRow::Var(name) if expected.tail() == &EffRow::Var(*name) => Ok(()),
            actual_tail @ (EffRow::Var(_) | EffRow::Exist(_))
                if matches!(expected.tail(), EffRow::Exist(_)) =>
            {
                depth
                    .descend(async |depth| {
                        self.unify_row_step(depth, actual_tail, expected.tail())
                            .await
                    })
                    .await
            }
            EffRow::Exist(_) => {
                depth
                    .descend(async |depth| {
                        self.unify_row_step(depth, actual.tail(), expected.tail())
                            .await
                    })
                    .await
            }
            _ => Err(SolveError::Row {
                relation: SolveRelation::Subrow,
                left: actual.clone(),
                right: expected.clone(),
            }),
        }
    }

    pub(super) fn unify_type(&mut self, left: &Type, right: &Type) -> Result<(), SolveError> {
        run_native(self.relate_type_step(&mut Depth::native(), left, right, Variance::Invariant))
    }

    async fn unify_type_step(
        &mut self,
        depth: &mut Depth<'_>,
        left: &Type,
        right: &Type,
    ) -> Result<(), SolveError> {
        depth
            .descend(async |depth| {
                self.relate_type_step(depth, left, right, Variance::Invariant)
                    .await
            })
            .await
    }

    async fn relate_type_step(
        &mut self,
        depth: &mut Depth<'_>,
        left: &Type,
        right: &Type,
        direction: Variance,
    ) -> Result<(), SolveError> {
        let left = self.resolve_type(left);
        let right = self.resolve_type(right);
        if left == right {
            return Ok(());
        }
        match (&left, &right) {
            // `Char` is represented by the integer lane and source coercions
            // such as `chr` are erased before CBPV elaboration. Keep that
            // representation equality available when a constraint arrives
            // only after an ANF producer has already fixed its witness.
            (Type::Int, Type::Char) | (Type::Char, Type::Int) => Ok(()),
            (Type::Exist(id), other) | (other, Type::Exist(id)) => {
                let mut occurs = BTreeSet::new();
                other.free_exist(&mut occurs);
                if occurs.contains(id) {
                    return Err(SolveError::Occurs {
                        meta: MetaVar {
                            kind: MetaKind::Source,
                            id: *id,
                        },
                        within: Within::Source(other.clone()),
                    });
                }
                // A source metavariable can already carry a richer CBPV shape
                // from an earlier ANF binding.  Reconcile that evidence before
                // recording its source-language view so row constraints are not
                // lost between the two solver tables.
                if let Some(actual) = self.core.get(id).cloned() {
                    let expected = lower_value_type(other);
                    depth
                        .descend(async |depth| {
                            self.subsume_core_step(depth, &actual, &expected).await
                        })
                        .await?;
                }
                if self.int_defaults.contains(id) {
                    if let Type::Exist(other_id) = other {
                        self.int_defaults.insert(*other_id);
                    }
                }
                self.types.insert(*id, other.clone());
                Ok(())
            }
            (Type::Fun(ap, ae, ar), Type::Fun(bp, be, br)) if ap.len() == bp.len() => {
                for (a, b) in ap.iter().zip(bp) {
                    depth
                        .descend(async |depth| self.relate_type_step(depth, b, a, direction).await)
                        .await?;
                }
                depth
                    .descend(async |depth| self.unify_row_step(depth, ae, be).await)
                    .await?;
                depth
                    .descend(async |depth| self.relate_type_step(depth, ar, br, direction).await)
                    .await
            }
            (Type::Con(an, aa), Type::Con(bn, ba)) if an == bn && aa.len() == ba.len() => {
                for (i, (a, b)) in aa.iter().zip(ba).enumerate() {
                    let signs = self
                        .variances
                        .as_ref()
                        .and_then(|m| m.get(an))
                        .map(Vec::as_slice);
                    match direction.compose(Variance::at(*an, signs, i)) {
                        Variance::Covariant => {
                            depth
                                .descend(async |depth| {
                                    self.relate_type_step(depth, a, b, direction).await
                                })
                                .await?;
                        }
                        Variance::Contravariant => {
                            depth
                                .descend(async |depth| {
                                    self.relate_type_step(depth, b, a, direction).await
                                })
                                .await?;
                        }
                        _ => self.unify_type_step(depth, a, b).await?,
                    }
                }
                Ok(())
            }
            (Type::App(ah, aa), Type::App(bh, ba)) => {
                self.unify_type_step(depth, ah, bh).await?;
                self.unify_type_step(depth, aa, ba).await
            }
            (Type::Tuple(a), Type::Tuple(b)) | (Type::UnboxedTuple(a), Type::UnboxedTuple(b))
                if a.len() == b.len() =>
            {
                for (a, b) in a.iter().zip(b) {
                    depth
                        .descend(async |depth| self.relate_type_step(depth, a, b, direction).await)
                        .await?;
                }
                Ok(())
            }
            (Type::UnboxedRecord(a), Type::UnboxedRecord(b)) if a.len() == b.len() => {
                for ((an, a), (bn, b)) in a.iter().zip(b) {
                    if an != bn {
                        return Err(SolveError::RecordField {
                            left: *an,
                            right: *bn,
                        });
                    }
                    depth
                        .descend(async |depth| self.relate_type_step(depth, a, b, direction).await)
                        .await?;
                }
                Ok(())
            }
            (Type::OrNull(a), Type::OrNull(b)) => {
                depth
                    .descend(async |depth| self.relate_type_step(depth, a, b, direction).await)
                    .await
            }
            (Type::Row(a), Type::Row(b)) => {
                depth
                    .descend(async |depth| self.unify_row_step(depth, a, b).await)
                    .await
            }
            (Type::Coeffect(a, ar), Type::Coeffect(b, br)) if ar == br => {
                depth
                    .descend(async |depth| self.relate_type_step(depth, a, b, direction).await)
                    .await
            }
            (_, Type::Coeffect(b, row))
                if direction == Variance::Covariant && row.is_multiplicity_only() =>
            {
                depth
                    .descend(async |depth| self.relate_type_step(depth, &left, b, direction).await)
                    .await
            }
            (Type::Coeffect(a, row), _)
                if direction == Variance::Covariant
                    && row.is_multiplicity_only()
                    && row.multiplicity() != Some(CoeffectFact::Once) =>
            {
                depth
                    .descend(async |depth| self.relate_type_step(depth, a, &right, direction).await)
                    .await
            }
            _ => Err(SolveError::Source {
                operands: Box::new((left.clone(), right.clone())),
            }),
        }
    }

    #[cfg(test)]
    pub(super) fn unify_row(&mut self, left: &EffRow, right: &EffRow) -> Result<(), SolveError> {
        run_native(self.unify_row_step(&mut Depth::native(), left, right))
    }

    async fn unify_row_step(
        &mut self,
        depth: &mut Depth<'_>,
        left: &EffRow,
        right: &EffRow,
    ) -> Result<(), SolveError> {
        let left = self.resolve_row(left);
        let right = self.resolve_row(right);
        if left == right {
            return Ok(());
        }
        match (&left, &right) {
            (EffRow::Exist(id), other) | (other, EffRow::Exist(id)) => {
                // A shield alias survives resolution while its content is an
                // unsolved instantiation existential, so a resolved row can
                // still surface a solved variable here. Unify through it: the
                // constraint must land on the underlying unsolved root, never
                // overwrite the alias link or install a two-step cycle.
                let id = self.row_root(*id);
                if let EffRow::Exist(o) = other {
                    if self.row_root(*o) == id {
                        return Ok(());
                    }
                }
                let mut occurs = BTreeSet::new();
                other.free_exist_row(&mut occurs);
                let occurs: BTreeSet<u32> = occurs.into_iter().map(|o| self.row_root(o)).collect();
                if occurs.contains(&id) {
                    // A resumed handler gives the least fixed-point equation
                    // `r = labels | r`. Effect rows are sets, so its solution is
                    // exactly `labels`; discard only the recursive tail.
                    if matches!(other.tail(), EffRow::Exist(t) if self.row_root(*t) == id) {
                        self.rows.insert(
                            id,
                            EffRow::canonical(other.labels().into_iter().cloned(), EffRow::Empty),
                        );
                        return Ok(());
                    }
                    return Err(SolveError::Occurs {
                        meta: MetaVar {
                            kind: MetaKind::Row,
                            id,
                        },
                        within: Within::Row(other.clone()),
                    });
                }
                // An undemanded closure's row keeps its mark across aliasing.
                // Solving it to a fresh variable would otherwise lose the fact
                // that nothing has demanded the closure yet, and the next
                // consumer to state a fixed row would have that row copied onto
                // a closure that performs none of it.
                if self.latent_defaults.contains(&id) {
                    if let EffRow::Exist(target) = other {
                        self.latent_defaults.insert(self.row_root(*target));
                    }
                }
                self.rows.insert(id, other.clone());
                Ok(())
            }
            _ => {
                if !matches!(left, EffRow::Extend(..)) && !matches!(right, EffRow::Extend(..)) {
                    return Err(SolveError::RowTails {
                        left: left.clone(),
                        right: right.clone(),
                    });
                }
                let left_labels = left.labels();
                let right_labels = right.labels();
                // Row arguments can quantify over the remaining axes. Match
                // each named occurrence once, then equate the shorter row's
                // flexible tail with the exact remainder (including its tail).
                let (prefix, full, labels, longer) = if left_labels.len() <= right_labels.len() {
                    (&left, &right, left_labels, right_labels)
                } else {
                    (&right, &left, right_labels, left_labels)
                };
                let mismatch = || SolveError::Row {
                    relation: SolveRelation::Unify,
                    left: left.clone(),
                    right: right.clone(),
                };
                let mut remaining = Vec::new();
                let mut longer = longer.into_iter();
                for a in labels {
                    let b = longer
                        .find(|b| {
                            if a.name == b.name {
                                return true;
                            }
                            remaining.push(*b);
                            false
                        })
                        .ok_or_else(mismatch)?;
                    if a.args.len() != b.args.len() {
                        return Err(mismatch());
                    }
                    for (a, b) in a.args.iter().zip(&b.args) {
                        self.unify_type_step(depth, a, b).await?;
                    }
                }
                remaining.extend(longer);
                if !remaining.is_empty()
                    && (!matches!(prefix.tail(), EffRow::Exist(_)) || prefix.tail() == full.tail())
                {
                    return Err(mismatch());
                }
                let rest = EffRow::canonical(remaining.into_iter().cloned(), full.tail().clone());
                depth
                    .descend(async |depth| self.unify_row_step(depth, prefix.tail(), &rest).await)
                    .await
            }
        }
    }

    pub(super) fn union_rows(
        &mut self,
        left: &EffRow,
        right: &EffRow,
    ) -> Result<EffRow, SolveError> {
        run_native(self.union_rows_step(&mut Depth::native(), left, right))
    }

    async fn union_rows_step(
        &mut self,
        depth: &mut Depth<'_>,
        left: &EffRow,
        right: &EffRow,
    ) -> Result<EffRow, SolveError> {
        // Empty is the identity of row union. Preserve a flexible row itself,
        // rather than resolving it to a snapshot of its current lower bound:
        // later constraints must remain visible to every parent that reused
        // this union.
        if left == &EffRow::Empty {
            return Ok(right.clone());
        }
        if right == &EffRow::Empty {
            return Ok(left.clone());
        }
        let left = self.resolve_row(left);
        let right = self.resolve_row(right);
        let labelled_open_side = [&left, &right]
            .into_iter()
            .any(|row| !row.labels().is_empty() && matches!(row.tail(), EffRow::Exist(_)));
        let tail = match (left.tail(), right.tail()) {
            (a, b) if a == b => a.clone(),
            (EffRow::Empty, other) | (other, EffRow::Empty) => other.clone(),
            (EffRow::Exist(id), other) | (other, EffRow::Exist(id)) => {
                let flexible = EffRow::Exist(*id);
                depth
                    .descend(async |depth| self.unify_row_step(depth, &flexible, other).await)
                    .await?;
                self.resolve_row(&flexible)
            }
            (a, b) => {
                return Err(RowUnionError::OpenTails {
                    left: a.clone(),
                    right: b.clone(),
                }
                .into());
            }
        };
        // If either side already carries a shield alias for the reconciled
        // tail's root, keep that alias: reconciliation must not re-expose the
        // raw instantiation variable a previous union deliberately shielded.
        let tail = match tail {
            EffRow::Exist(id) if !self.shield_rows.contains(&id) => {
                let root = self.row_root(id);
                let side_alias = [left.tail(), right.tail()]
                    .into_iter()
                    .find_map(|t| match t {
                        EffRow::Exist(a)
                            if self.shield_rows.contains(a) && self.row_root(*a) == root =>
                        {
                            Some(*a)
                        }
                        _ => None,
                    });
                EffRow::Exist(side_alias.unwrap_or(id))
            }
            other => other,
        };
        // A union-built head is demand at the SAME handler level as the tail's
        // eventual content, while an instantiation existential's solved content
        // is demand BEYOND a declared head (which `resolve_row` concatenates).
        // Placing union labels directly over a bare instantiation tail would
        // therefore fabricate a stack claim and double the shared labels at
        // resolve time. Shield the tail behind a fresh ambient-kind alias so
        // the surface variable's kind matches the row's construction; a tail
        // inherited from a labelled open side is a scheme-substituted stack
        // row whose head genuinely sits above the tail, so it stays raw.
        let tail = match tail {
            EffRow::Exist(id) if self.instantiation_rows.contains(&id) && !labelled_open_side => {
                if let Some(alias_id) = self.shield_alias.get(&id) {
                    EffRow::Exist(*alias_id)
                } else {
                    let alias = self.fresh_row();
                    if let EffRow::Exist(alias_id) = alias {
                        self.rows.insert(alias_id, EffRow::Exist(id));
                        self.shield_rows.insert(alias_id);
                        self.shield_alias.insert(id, alias_id);
                    }
                    alias
                }
            }
            other => other,
        };
        // A row is a multiset: a label's multiplicity is the number of enclosing
        // handlers it demands, and `mask<E>` raises it by one. The union takes the
        // per-label MAX of the two sides rather than collapsing repeats, so a
        // masked effect's tunnelled copy survives the join. This mirrors the
        // checker-side `verify::compat::union_rows`; the two must agree, because
        // the row this constructs is later re-derived and checked by that one.
        // Per name: the reconciled label plus each side's occurrence count.
        let mut names: BTreeMap<Sym, (Label, usize, usize)> = BTreeMap::new();
        for (label, is_left) in left
            .labels()
            .into_iter()
            .map(|l| (l, true))
            .chain(right.labels().into_iter().map(|l| (l, false)))
        {
            match names.get_mut(&label.name) {
                Some((existing, cl, cr)) => {
                    if existing.args.len() == label.args.len() {
                        for (a, b) in existing.args.iter().zip(&label.args) {
                            self.unify_type_step(depth, a, b).await?;
                        }
                        existing.args = existing
                            .args
                            .iter()
                            .map(|ty| self.resolve_type(ty))
                            .collect();
                    } else {
                        // Generated local-state rows predate explicit typed-Core
                        // evidence: a checked function row names the effect while
                        // its operation node carries the recovered cell type.
                        // Preserve the richer witness when the other occurrence is
                        // precisely the legacy zero-argument spelling.
                        if existing.args.is_empty() {
                            existing.args.clone_from(&label.args);
                        } else if !label.args.is_empty() {
                            return Err(RowUnionError::Labels {
                                left: existing.clone(),
                                right: label.clone(),
                            }
                            .into());
                        }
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
        Ok(EffRow::canonical(out, tail))
    }

    pub(super) fn join_core(
        &mut self,
        left: &CoreType,
        right: &CoreType,
    ) -> Result<CoreType, SolveError> {
        run_native(self.join_core_step(&mut Depth::native(), left, right))
    }

    async fn join_core_step(
        &mut self,
        depth: &mut Depth<'_>,
        left: &CoreType,
        right: &CoreType,
    ) -> Result<CoreType, SolveError> {
        let left = self.resolve_core(left);
        let right = self.resolve_core(right);
        if left == right {
            return Ok(left);
        }
        match (&left, &right) {
            (CoreType::Source(Type::Exist(_)), _) | (_, CoreType::Source(Type::Exist(_))) => {
                self.unify_core(&left, &right)?;
                Ok(self.resolve_core(&left))
            }
            (CoreType::Source(a), CoreType::Source(b)) => {
                self.unify_type(a, b)?;
                Ok(CoreType::Source(self.resolve_type(a)))
            }
            (CoreType::Thunk(a), CoreType::Thunk(b)) => Ok(CoreType::Thunk(Box::new(
                self.join_sig_step(depth, a, b).await?,
            ))),
            (CoreType::Function(a), CoreType::Function(b)) => Ok(CoreType::Function(Box::new(
                self.join_fn_sig_step(depth, a, b).await?,
            ))),
            (CoreType::Ref(a), CoreType::Ref(b)) => Ok(CoreType::Ref(Box::new(
                depth
                    .descend(async |depth| self.join_core_step(depth, a, b).await)
                    .await?,
            ))),
            (CoreType::ReuseToken(a), CoreType::ReuseToken(b)) => {
                Ok(CoreType::ReuseToken(Box::new(
                    depth
                        .descend(async |depth| self.join_core_step(depth, a, b).await)
                        .await?,
                )))
            }
            _ => Err(SolveError::Core {
                relation: SolveRelation::Join,
                operands: Box::new((left.clone(), right.clone())),
            }),
        }
    }

    pub(super) fn constrain_join(
        &mut self,
        target: &CoreType,
        value: &CoreType,
    ) -> Result<(), SolveError> {
        if let CoreType::Source(Type::Exist(id)) = target {
            let current = self.resolve_core(target);
            let joined = if current == *target {
                self.resolve_core(value)
            } else {
                self.join_core(&current, value)?
            };
            if joined == *target {
                // A pending application can make a handler's result lower bound
                // be the same still-flexible metavariable. This is a vacuous
                // constraint, not the recursive type `?a = F(?a)`; leave it open
                // for the resumed application to solve.
                return Ok(());
            }
            if core_occurs(*id, &joined) {
                return Err(SolveError::Occurs {
                    meta: MetaVar {
                        kind: MetaKind::Core,
                        id: *id,
                    },
                    within: Within::Joined(joined),
                });
            }
            self.core.insert(*id, joined);
            Ok(())
        } else {
            let joined = self.join_core(target, value)?;
            if self.resolve_core(target) == joined {
                return Ok(());
            }
            // The expected type here is fixed, so this comparison is the last
            // word on the join: an undemanded closure's row that reached it
            // still open will never be widened, and settling it at its lower
            // bound is what keeps an unsolved variable out of the witness
            // rather than merely out of this check.
            let joined = self.settle_latents(&joined);
            if self.resolve_core(target) == joined {
                Ok(())
            } else {
                Err(SolveError::JoinExceeds {
                    operands: Box::new((joined, self.resolve_core(target))),
                })
            }
        }
    }

    // Settle every undemanded closure row inside a value type. See
    // `settle_latent`; the walk exists because such a row can sit under any
    // number of thunk and function layers.
    fn settle_latents(&mut self, ty: &CoreType) -> CoreType {
        if matches!(ty, CoreType::Source(_) | CoreType::Lowered(_)) {
            return ty.clone();
        }
        run_native(self.settle_latents_step(&mut Depth::native(), ty))
    }

    async fn settle_latents_step(&mut self, depth: &mut Depth<'_>, ty: &CoreType) -> CoreType {
        match ty {
            CoreType::Thunk(sig) => {
                CoreType::Thunk(Box::new(self.settle_latents_sig_step(depth, sig).await))
            }
            CoreType::Function(sig) => {
                let mut params = Vec::with_capacity(sig.params().len());
                for ty in sig.params() {
                    params.push(
                        depth
                            .descend(async |depth| self.settle_latents_step(depth, ty).await)
                            .await,
                    );
                }
                CoreType::Function(Box::new(CoreFnSig::new(
                    sig.quantifiers().to_vec(),
                    params,
                    self.settle_latents_sig_step(depth, sig.body()).await,
                )))
            }
            CoreType::Ref(inner) => CoreType::Ref(Box::new(
                depth
                    .descend(async |depth| self.settle_latents_step(depth, inner).await)
                    .await,
            )),
            CoreType::ReuseToken(inner) => CoreType::ReuseToken(Box::new(
                depth
                    .descend(async |depth| self.settle_latents_step(depth, inner).await)
                    .await,
            )),
            CoreType::Source(_) | CoreType::Lowered(_) => ty.clone(),
        }
    }

    async fn settle_latents_sig_step(&mut self, depth: &mut Depth<'_>, sig: &CompSig) -> CompSig {
        let result = depth
            .descend(async |depth| self.settle_latents_step(depth, sig.result()).await)
            .await;
        let effects = self.settle_latent(sig.effects());
        CompSig::new(result, effects)
    }

    pub(super) fn constrain_row_join(
        &mut self,
        target: &EffRow,
        value: &EffRow,
    ) -> Result<(), SolveError> {
        run_native(self.constrain_row_join_step(&mut Depth::native(), target, value))
    }

    async fn constrain_row_join_step(
        &mut self,
        depth: &mut Depth<'_>,
        target: &EffRow,
        value: &EffRow,
    ) -> Result<(), SolveError> {
        if let EffRow::Exist(id) = target {
            let root = self.row_root(*id);
            if root != *id {
                let target = EffRow::Exist(root);
                return depth
                    .descend(async |depth| {
                        self.constrain_row_join_step(depth, &target, value).await
                    })
                    .await;
            }
            let current = self.resolve_row(target);
            let value = self.resolve_row(value);
            if value == EffRow::Empty {
                // Subsuming a pure computation contributes no lower bound to
                // an open expected row.  Leave it flexible for later
                // arguments in the same application.
                return Ok(());
            }
            if current != *target {
                if let EffRow::Exist(tail) = current.tail() {
                    // The target's concrete head already discharges those
                    // levels: rows are multisets, so forwarding the whole
                    // value would re-demand the head from the tail and stack
                    // a duplicate copy onto it. Consume the head one-to-one
                    // and forward only the remainder.
                    let head: Vec<Label> = current.labels().into_iter().cloned().collect();
                    let mut consumed = vec![false; head.len()];
                    let mut remainder = Vec::new();
                    for label in value.labels() {
                        let found = head.iter().enumerate().find(|(index, wanted)| {
                            !consumed[*index]
                                && wanted.name == label.name
                                && wanted.args.len() == label.args.len()
                        });
                        let Some((index, wanted)) = found else {
                            remainder.push(label.clone());
                            continue;
                        };
                        consumed[index] = true;
                        let wanted = wanted.clone();
                        for (actual, expected) in label.args.iter().zip(&wanted.args) {
                            self.unify_type_step(depth, actual, expected).await?;
                        }
                    }
                    let remainder = EffRow::canonical(remainder, value.tail().clone());
                    let target = EffRow::Exist(*tail);
                    return depth
                        .descend(async |depth| {
                            self.constrain_row_join_step(depth, &target, &remainder)
                                .await
                        })
                        .await;
                }
            }
            let value = if matches!(value.tail(), EffRow::Exist(t) if self.row_root(*t) == *id) {
                // Rows denote sets, so `?r = {labels | ?r}` has the least
                // solution `{labels}`.  Closing only the recursive tail keeps
                // the concrete lower bound without installing a cyclic
                // substitution.
                EffRow::canonical(value.labels().into_iter().cloned(), EffRow::Empty)
            } else {
                value
            };
            let joined = if current == *target {
                value
            } else {
                depth
                    .descend(async |depth| self.union_rows_step(depth, &current, &value).await)
                    .await?
            };
            self.rows.insert(*id, joined);
            Ok(())
        } else {
            depth
                .descend(async |depth| self.subsume_row_step(depth, value, target).await)
                .await
        }
    }

    fn row_root(&self, mut id: u32) -> u32 {
        let mut seen = BTreeSet::new();
        while seen.insert(id) {
            let Some(EffRow::Exist(next)) = self.rows.get(&id) else {
                break;
            };
            id = *next;
        }
        id
    }

    async fn join_sig_step(
        &mut self,
        depth: &mut Depth<'_>,
        left: &CompSig,
        right: &CompSig,
    ) -> Result<CompSig, SolveError> {
        Ok(CompSig::new(
            depth
                .descend(async |depth| {
                    self.join_core_step(depth, left.result(), right.result())
                        .await
                })
                .await?,
            self.union_rows(left.effects(), right.effects())?,
        ))
    }

    async fn join_fn_sig_step(
        &mut self,
        depth: &mut Depth<'_>,
        left: &CoreFnSig,
        right: &CoreFnSig,
    ) -> Result<CoreFnSig, SolveError> {
        if left.quantifiers() != right.quantifiers() || left.params().len() != right.params().len()
        {
            return Err(SolveError::Signature {
                relation: SolveRelation::Join,
                operands: Box::new((left.clone(), right.clone())),
            });
        }
        for (a, b) in left.params().iter().zip(right.params()) {
            self.unify_core(a, b)?;
        }
        Ok(CoreFnSig::new(
            left.quantifiers().to_vec(),
            left.params()
                .iter()
                .map(|ty| self.resolve_core(ty))
                .collect(),
            self.join_sig_step(depth, left.body(), right.body()).await?,
        ))
    }

    pub(super) fn zonk_instantiation(
        &self,
        instantiation: Vec<CoreInstantiation>,
    ) -> Vec<CoreInstantiation> {
        instantiation
            .into_iter()
            .map(|argument| match argument {
                CoreInstantiation::Type(ty) => CoreInstantiation::Type(self.resolve_type(&ty)),
                CoreInstantiation::Row(row) => CoreInstantiation::Row(self.resolve_row(&row)),
            })
            .collect()
    }
}

/// A type no substitution can change: it has no component and is not a
/// metavariable.
pub(super) const fn is_scalar(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Unit
            | Type::Int
            | Type::I64
            | Type::U64
            | Type::Float
            | Type::Char
            | Type::Bool
            | Type::Str
            | Type::Var(_)
            | Type::Nat(_)
    )
}

fn core_occurs(id: u32, ty: &CoreType) -> bool {
    let source_occurs = |ty: &Type| {
        let mut types = BTreeSet::new();
        ty.free_exist(&mut types);
        types.contains(&id)
    };
    ty.find_part(|part| {
        let found = match part {
            CoreTypePart::Source(ty) => source_occurs(ty),
            CoreTypePart::Row(row) => row
                .labels()
                .iter()
                .any(|label| label.args.iter().any(source_occurs)),
            CoreTypePart::Bind | CoreTypePart::Unbind(_) => false,
        };
        if found {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_some()
}

pub(super) fn free_row_vars(
    row: &EffRow,
    type_vars: &mut BTreeSet<Sym>,
    row_vars: &mut BTreeSet<Sym>,
) {
    if let EffRow::Var(name) = row.tail() {
        row_vars.insert(*name);
    }
    for label in row.labels() {
        for argument in &label.args {
            argument.free_ty_vars(type_vars);
            argument.free_row_vars(row_vars);
        }
    }
}

pub(super) fn free_core_vars(
    ty: &CoreType,
    type_vars: &mut BTreeSet<Sym>,
    row_vars: &mut BTreeSet<Sym>,
) {
    // One pair of sets per open function signature: its quantifiers bind only
    // the variables found inside it.
    let mut scopes: Vec<(BTreeSet<Sym>, BTreeSet<Sym>)> = Vec::new();
    ty.each_part(|part| {
        let (types, rows) = match scopes.last_mut() {
            Some((types, rows)) => (types, rows),
            None => (&mut *type_vars, &mut *row_vars),
        };
        match part {
            CoreTypePart::Source(ty) => {
                ty.free_ty_vars(types);
                ty.free_row_vars(rows);
            }
            CoreTypePart::Row(row) => free_row_vars(row, types, rows),
            CoreTypePart::Bind => scopes.push((BTreeSet::new(), BTreeSet::new())),
            CoreTypePart::Unbind(quantifiers) => {
                for quantifier in quantifiers {
                    match quantifier {
                        CoreQuantifier::Type(name) => {
                            types.remove(name);
                        }
                        CoreQuantifier::Row(name) => {
                            rows.remove(name);
                        }
                    }
                }
                let (nested_types, nested_rows) = scopes
                    .pop()
                    .expect("a signature closes the scope it opened");
                let (types, rows) = match scopes.last_mut() {
                    Some((types, rows)) => (types, rows),
                    None => (&mut *type_vars, &mut *row_vars),
                };
                types.extend(nested_types);
                rows.extend(nested_rows);
            }
        }
    });
}
