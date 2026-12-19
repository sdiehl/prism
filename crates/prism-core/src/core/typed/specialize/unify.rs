//! First-order type/effect-row unification used by dictionary planning.

use crate::core::typed::{run_native, Depth};

use super::planning::{AlphaVariable, PlanParameter, QuantifierKind};
use super::{
    BTreeMap, BTreeSet, CoreInstantiation, CoreQuantifier, CoreType, EffRow, Label, Sym, Type,
};

#[derive(Default)]
pub(super) struct Unifier {
    type_variables: BTreeMap<Sym, AlphaVariable>,
    row_variables: BTreeMap<Sym, AlphaVariable>,
    types: BTreeMap<Sym, Type>,
    rows: BTreeMap<Sym, EffRow>,
}

impl Unifier {
    pub(super) fn insert(&mut self, variable: AlphaVariable) {
        match variable.kind {
            QuantifierKind::Type => {
                self.type_variables.insert(variable.internal, variable);
            }
            QuantifierKind::Row => {
                self.row_variables.insert(variable.internal, variable);
            }
        }
    }

    fn preferred(&self, left: Sym, right: Sym, kind: QuantifierKind) -> (Sym, Sym) {
        let variables = match kind {
            QuantifierKind::Type => &self.type_variables,
            QuantifierKind::Row => &self.row_variables,
        };
        let rank = |name: Sym| match variables[&name].origin {
            PlanParameter::Builder {
                dictionary,
                quantifier,
            } => (0, dictionary, quantifier),
            PlanParameter::Source(index) => (1, index, 0),
        };
        if rank(left) <= rank(right) {
            (left, right)
        } else {
            (right, left)
        }
    }

    pub(super) fn is_root(&mut self, variable: AlphaVariable) -> bool {
        match variable.kind {
            QuantifierKind::Type => {
                self.resolve_type(&Type::Var(variable.internal)) == Type::Var(variable.internal)
            }
            QuantifierKind::Row => {
                self.resolve_row(&EffRow::Var(variable.internal)) == EffRow::Var(variable.internal)
            }
        }
    }

    pub(super) fn finish_argument(
        &mut self,
        argument: &CoreInstantiation,
        roots: &[CoreQuantifier],
        replacements: &[CoreInstantiation],
    ) -> CoreInstantiation {
        match argument {
            CoreInstantiation::Type(ty) => {
                CoreInstantiation::Type(crate::core::typed::verify::substitute_type(
                    &self.resolve_type(ty),
                    roots,
                    replacements,
                ))
            }
            CoreInstantiation::Row(row) => {
                CoreInstantiation::Row(crate::core::typed::verify::substitute_row(
                    &self.resolve_row(row),
                    roots,
                    replacements,
                ))
            }
        }
    }

    pub(super) fn unify_core(&mut self, left: &CoreType, right: &CoreType) -> bool {
        match (&left, &right) {
            (CoreType::Source(left), CoreType::Source(right)) => self.unify_type(left, right),
            _ => left == right,
        }
    }

    fn unify_type(&mut self, left: &Type, right: &Type) -> bool {
        run_native(self.unify_type_step(&mut Depth::native(), left, right))
    }

    async fn unify_types(&mut self, depth: &mut Depth<'_>, left: &[Type], right: &[Type]) -> bool {
        if left.len() != right.len() {
            return false;
        }
        for (left, right) in left.iter().zip(right) {
            if !depth
                .descend(async |depth| self.unify_type_step(depth, left, right).await)
                .await
            {
                return false;
            }
        }
        true
    }

    async fn unify_type_step(&mut self, depth: &mut Depth<'_>, left: &Type, right: &Type) -> bool {
        let left = self.resolve_type(left);
        let right = self.resolve_type(right);
        if left == right {
            return true;
        }
        if let Type::Var(name) = left {
            if self.type_variables.contains_key(&name) {
                return self.bind_type(name, right);
            }
            return false;
        }
        if let Type::Var(name) = right {
            if self.type_variables.contains_key(&name) {
                return self.bind_type(name, left);
            }
            return false;
        }
        match (&left, &right) {
            (Type::Fun(lp, le, lr), Type::Fun(rp, re, rr)) => {
                self.unify_types(depth, lp, rp).await
                    && depth
                        .descend(async |depth| self.unify_row_step(depth, le, re).await)
                        .await
                    && depth
                        .descend(async |depth| self.unify_type_step(depth, lr, rr).await)
                        .await
            }
            (Type::Con(ln, la), Type::Con(rn, ra)) => {
                ln == rn && self.unify_types(depth, la, ra).await
            }
            (Type::App(lh, la), Type::App(rh, ra)) => {
                depth
                    .descend(async |depth| self.unify_type_step(depth, lh, rh).await)
                    .await
                    && depth
                        .descend(async |depth| self.unify_type_step(depth, la, ra).await)
                        .await
            }
            (Type::Tuple(left), Type::Tuple(right))
            | (Type::UnboxedTuple(left), Type::UnboxedTuple(right)) => {
                self.unify_types(depth, left, right).await
            }
            (Type::UnboxedRecord(left), Type::UnboxedRecord(right)) => {
                if left.len() != right.len() {
                    return false;
                }
                for ((ln, lt), (rn, rt)) in left.iter().zip(right) {
                    if ln != rn
                        || !depth
                            .descend(async |depth| self.unify_type_step(depth, lt, rt).await)
                            .await
                    {
                        return false;
                    }
                }
                true
            }
            (Type::OrNull(left), Type::OrNull(right)) => {
                depth
                    .descend(async |depth| self.unify_type_step(depth, left, right).await)
                    .await
            }
            (Type::Row(left), Type::Row(right)) => {
                depth
                    .descend(async |depth| self.unify_row_step(depth, left, right).await)
                    .await
            }
            (Type::Coeffect(left, lc), Type::Coeffect(right, rc)) => {
                lc == rc
                    && depth
                        .descend(async |depth| self.unify_type_step(depth, left, right).await)
                        .await
            }
            (left, right) => left == right,
        }
    }

    fn bind_type(&mut self, name: Sym, value: Type) -> bool {
        if let Type::Var(other) = value {
            if self.type_variables.contains_key(&other) {
                let (keep, bind) = self.preferred(name, other, QuantifierKind::Type);
                self.types.insert(bind, Type::Var(keep));
                return true;
            }
            self.types.insert(name, Type::Var(other));
            return true;
        }
        if occurs_type(name, &value) {
            return false;
        }
        self.types.insert(name, value);
        true
    }

    async fn unify_row_step(
        &mut self,
        depth: &mut Depth<'_>,
        left: &EffRow,
        right: &EffRow,
    ) -> bool {
        let left = self.resolve_row(left);
        let right = self.resolve_row(right);
        if left == right {
            return true;
        }
        if let EffRow::Var(name) = left {
            if self.row_variables.contains_key(&name) {
                return self.bind_row(name, right);
            }
            return false;
        }
        if let EffRow::Var(name) = right {
            if self.row_variables.contains_key(&name) {
                return self.bind_row(name, left);
            }
            return false;
        }
        match (&left, &right) {
            (EffRow::Extend(ll, lr), EffRow::Extend(rl, rr)) => {
                ll.name == rl.name
                    && self.unify_types(depth, &ll.args, &rl.args).await
                    && depth
                        .descend(async |depth| self.unify_row_step(depth, lr, rr).await)
                        .await
            }
            (left, right) => left == right,
        }
    }

    fn bind_row(&mut self, name: Sym, value: EffRow) -> bool {
        if let EffRow::Var(other) = value {
            if self.row_variables.contains_key(&other) {
                let (keep, bind) = self.preferred(name, other, QuantifierKind::Row);
                self.rows.insert(bind, EffRow::Var(keep));
                return true;
            }
            self.rows.insert(name, EffRow::Var(other));
            return true;
        }
        if occurs_row(name, &value) {
            return false;
        }
        self.rows.insert(name, value);
        true
    }

    fn resolve_type(&mut self, ty: &Type) -> Type {
        run_native(self.resolve_type_step(&mut Depth::native(), ty))
    }

    async fn resolve_type_child(&mut self, depth: &mut Depth<'_>, ty: &Type) -> Type {
        depth
            .descend(async |depth| self.resolve_type_step(depth, ty).await)
            .await
    }

    async fn resolve_types(&mut self, depth: &mut Depth<'_>, types: &[Type]) -> Vec<Type> {
        let mut resolved = Vec::with_capacity(types.len());
        for ty in types {
            resolved.push(self.resolve_type_child(depth, ty).await);
        }
        resolved
    }

    async fn resolve_type_step(&mut self, depth: &mut Depth<'_>, ty: &Type) -> Type {
        match ty {
            Type::Var(name) => {
                if let Some(value) = self.types.get(name).cloned() {
                    let value = self.resolve_type_child(depth, &value).await;
                    self.types.insert(*name, value.clone());
                    value
                } else {
                    ty.clone()
                }
            }
            Type::Forall(name, body) => {
                Type::Forall(*name, Box::new(self.resolve_type_child(depth, body).await))
            }
            Type::RowForall(name, body) => {
                Type::RowForall(*name, Box::new(self.resolve_type_child(depth, body).await))
            }
            Type::Fun(params, effects, result) => Type::Fun(
                self.resolve_types(depth, params).await,
                self.resolve_row_child(depth, effects).await,
                Box::new(self.resolve_type_child(depth, result).await),
            ),
            Type::Con(name, args) => Type::Con(*name, self.resolve_types(depth, args).await),
            Type::App(head, argument) => Type::App(
                Box::new(self.resolve_type_child(depth, head).await),
                Box::new(self.resolve_type_child(depth, argument).await),
            ),
            Type::Tuple(fields) => Type::Tuple(self.resolve_types(depth, fields).await),
            Type::UnboxedTuple(fields) => {
                Type::UnboxedTuple(self.resolve_types(depth, fields).await)
            }
            Type::UnboxedRecord(fields) => {
                let mut resolved = Vec::with_capacity(fields.len());
                for (name, ty) in fields {
                    resolved.push((*name, self.resolve_type_child(depth, ty).await));
                }
                Type::UnboxedRecord(resolved)
            }
            Type::OrNull(inner) => {
                Type::OrNull(Box::new(self.resolve_type_child(depth, inner).await))
            }
            Type::Row(row) => Type::Row(self.resolve_row_child(depth, row).await),
            Type::Coeffect(inner, row) => Type::Coeffect(
                Box::new(self.resolve_type_child(depth, inner).await),
                row.clone(),
            ),
            other => other.clone(),
        }
    }

    fn resolve_row(&mut self, row: &EffRow) -> EffRow {
        run_native(self.resolve_row_step(&mut Depth::native(), row))
    }

    async fn resolve_row_child(&mut self, depth: &mut Depth<'_>, row: &EffRow) -> EffRow {
        depth
            .descend(async |depth| self.resolve_row_step(depth, row).await)
            .await
    }

    async fn resolve_row_step(&mut self, depth: &mut Depth<'_>, row: &EffRow) -> EffRow {
        match row {
            EffRow::Var(name) => {
                if let Some(value) = self.rows.get(name).cloned() {
                    let value = self.resolve_row_child(depth, &value).await;
                    self.rows.insert(*name, value.clone());
                    value
                } else {
                    row.clone()
                }
            }
            EffRow::Extend(label, rest) => EffRow::Extend(
                Label {
                    name: label.name,
                    args: self.resolve_types(depth, &label.args).await,
                },
                Box::new(self.resolve_row_child(depth, rest).await),
            ),
            other => other.clone(),
        }
    }
}

fn occurs_type(name: Sym, ty: &Type) -> bool {
    let mut variables = BTreeSet::new();
    ty.free_ty_vars(&mut variables);
    variables.contains(&name)
}

fn occurs_row(name: Sym, row: &EffRow) -> bool {
    let mut variables = BTreeSet::new();
    eff_row_vars(row, &mut variables);
    variables.contains(&name)
}

pub(super) fn eff_row_vars(row: &EffRow, acc: &mut BTreeSet<Sym>) {
    if let EffRow::Var(tail) = row.tail() {
        acc.insert(*tail);
    }
    for label in row.labels() {
        for argument in &label.args {
            argument.free_row_vars(acc);
        }
    }
}
