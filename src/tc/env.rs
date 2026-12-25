use crate::types::properties::{
    declaration_groups, requests_portability, Evidence, Properties, PORTABLE_DERIVE,
};
pub(super) use crate::types::sig::{convert_data, convert_data_rp, parse_sig, wrap_forall};
use crate::types::variance::{occurrences, Variance, Variances};
pub(super) use crate::types::{collect_row_vars, for_each_row_tail};
use crate::wired::{Indexable, WiredType};
use prism_common::fixpoint::stabilize;
use prism_common::worklist::{self, Descend, Stack, Stk};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Deref;

use imbl::{OrdMap, OrdSet};
use marginalia::Span;

use super::{CtorInfo, DataInfo, EffOpInfo, NominalRepr, Tc, TypeParameter};
use crate::core::builtins::{Builtin, FloatOp, OUTPUT_BUILTINS};
use crate::error::suggest;
use crate::error::{ErrKind, TypeError};
use crate::kw;
use crate::names;
use crate::sym::Sym;
use crate::syntax::ast::{self, Core, Decl, Program};
use crate::types::is_or_null_element_in;
use crate::types::ty::{EffRow, Kind, Label, Type, ARRAY, BUF, CANONICAL, FLOAT_BUF, INT_BUF};

// Effects the compiler knows without an `effect` declaration: the IO/Exn
// builtins, the indexing/`??` `Fail`, and the internal loop/return control
// effects desugaring injects. Anything else named in a row must be declared.
pub(crate) fn is_builtin_effect(name: &str) -> bool {
    name == names::IO_EFFECT
        || name == names::EXN_EFFECT
        || name == names::FAIL_EFFECT
        || name == names::BREAK_EFFECT
        || name == names::CONTINUE_EFFECT
        || name == names::RETURN_EFFECT
}

const EMPTY_SUMMARY_COUNT: usize = 0;
const SUMMARY_COUNT_INCREMENT: usize = 1;

/// Persistent type environment with free-variable side indexes.
///
/// Cloning shares the ordered map, while the indexes let generalization inspect
/// only bindings that can constrain quantification instead of re-walking every
/// closed prelude scheme.
#[derive(Clone, Debug, Default)]
pub struct Env {
    types: OrdMap<Sym, Type>,
    // Names bound by a binder inside the declaration currently being checked
    // (parameters, `let` binders, pattern and handler binders), as opposed to
    // top-level definitions. The env is cloned per descent, so this is exactly
    // the set of binders enclosing the current path. `generalize_let` consults
    // it: a local value referencing one of these names must not generalize,
    // because elaboration expands a generalized value at each use site and a
    // re-emitted local reference would resolve in the use site's scope.
    local_binders: OrdSet<Sym>,
    free_exists: BTreeMap<u32, usize>,
    free_row_exists: BTreeMap<u32, usize>,
    free_type_vars: BTreeMap<Sym, usize>,
    // Pinned `var`-cell existentials, contributed only by the desugared
    // `get@x@n`/`set@x@n` operation schemes. They are indexed apart from
    // `free_exists` because their anchoring is scoped: while the owning body is
    // still being checked they must hold the cell monomorphic against local
    // `let` generalization, but once a top-level declaration is finished the
    // cell is discharged (the desugar's escape check guarantees it), and a
    // solved cell type must not leak the owner's rigid variables into every
    // later declaration's quantification.
    var_op_exists: BTreeMap<u32, usize>,
}

impl Env {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    // Bind a name introduced by a binder during checking, as opposed to a
    // top-level definition. Every parameter, `let`, lambda, pattern, and
    // handler binder must come through here rather than `insert`, or
    // `generalize_let` misreads a local reference as a top-level one and
    // admits a value expansion that a use-site binder could capture.
    pub(crate) fn insert_local(&mut self, name: Sym, ty: Type) -> Option<Type> {
        self.local_binders.insert(name);
        self.insert(name, ty)
    }

    pub(crate) fn binds_locally(&self, name: &Sym) -> bool {
        self.local_binders.contains(name)
    }

    pub fn insert(&mut self, name: Sym, ty: Type) -> Option<Type> {
        let summary = type_summary(&ty);
        let var_op = is_var_op_binding(&name);
        let old = self.types.insert(name, ty);
        if let Some(previous) = &old {
            self.adjust_summary(&type_summary(previous), var_op, false);
        }
        self.adjust_summary(&summary, var_op, true);
        old
    }

    pub(crate) fn remove(&mut self, name: &Sym) -> Option<Type> {
        let old = self.types.remove(name);
        if let Some(previous) = &old {
            self.adjust_summary(&type_summary(previous), is_var_op_binding(name), false);
        }
        old
    }

    fn adjust_summary(&mut self, summary: &TypeSummary, var_op: bool, add: bool) {
        let exists = if var_op {
            &mut self.var_op_exists
        } else {
            &mut self.free_exists
        };
        adjust_counts(exists, summary.exists.iter().copied(), add);
        adjust_counts(
            &mut self.free_row_exists,
            summary.row_exists.iter().copied(),
            add,
        );
        adjust_counts(
            &mut self.free_type_vars,
            summary.type_vars.iter().copied(),
            add,
        );
    }

    pub(super) fn free_exists(&self) -> impl Iterator<Item = u32> + '_ {
        self.free_exists.keys().copied()
    }

    pub(super) fn var_op_exists(&self) -> impl Iterator<Item = u32> + '_ {
        self.var_op_exists.keys().copied()
    }

    pub(super) fn free_row_exists(&self) -> impl Iterator<Item = u32> + '_ {
        self.free_row_exists.keys().copied()
    }

    pub(super) fn free_type_vars(&self) -> impl Iterator<Item = Sym> + '_ {
        self.free_type_vars.keys().copied()
    }
}

impl Deref for Env {
    type Target = OrdMap<Sym, Type>;

    fn deref(&self) -> &Self::Target {
        &self.types
    }
}

impl Extend<(Sym, Type)> for Env {
    fn extend<T: IntoIterator<Item = (Sym, Type)>>(&mut self, iter: T) {
        for (name, ty) in iter {
            self.insert(name, ty);
        }
    }
}

impl FromIterator<(Sym, Type)> for Env {
    fn from_iter<T: IntoIterator<Item = (Sym, Type)>>(iter: T) -> Self {
        let mut env = Self::new();
        env.extend(iter);
        env
    }
}

struct TypeSummary {
    exists: BTreeSet<u32>,
    row_exists: BTreeSet<u32>,
    type_vars: BTreeSet<Sym>,
}

// Whether an environment binding is a desugared `var`-cell operation
// (`get@x@n`/`set@x@n`), whose pinned existential anchors generalization only
// while the owning declaration is still being checked.
fn is_var_op_binding(name: &Sym) -> bool {
    names::is_var_op(name.as_str())
}

fn type_summary(ty: &Type) -> TypeSummary {
    let mut exists = BTreeSet::new();
    ty.free_exist(&mut exists);
    let mut row_exists = BTreeSet::new();
    ty.free_exist_row(&mut row_exists);
    let mut type_vars = BTreeSet::new();
    collect_type_vars(ty, &mut type_vars);
    TypeSummary {
        exists,
        row_exists,
        type_vars,
    }
}

fn adjust_counts<K: Ord>(
    counts: &mut BTreeMap<K, usize>,
    keys: impl IntoIterator<Item = K>,
    add: bool,
) {
    for key in keys {
        if add {
            *counts.entry(key).or_default() += SUMMARY_COUNT_INCREMENT;
        } else if let Some(count) = counts.get_mut(&key) {
            *count -= SUMMARY_COUNT_INCREMENT;
            if *count == EMPTY_SUMMARY_COUNT {
                counts.remove(&key);
            }
        }
    }
}

#[cfg(test)]
mod env_summary_tests {
    use super::{Env, Type};
    use crate::sym::Sym;

    const EXISTENTIAL: u32 = 17;

    #[test]
    fn replacing_shadowed_bindings_updates_free_variable_counts() {
        let mut env = Env::new();
        let first = Sym::from("first");
        let second = Sym::from("second");
        env.insert(first, Type::Exist(EXISTENTIAL));
        env.insert(second, Type::Exist(EXISTENTIAL));
        assert_eq!(env.free_exists().collect::<Vec<_>>(), [EXISTENTIAL]);

        env.insert(first, Type::Int);
        assert_eq!(env.free_exists().collect::<Vec<_>>(), [EXISTENTIAL]);
        env.insert(second, Type::Int);
        assert!(env.free_exists().next().is_none());
    }
}

// Constructor field types are converted before a `Tc` exists. Check their
// nominal heads once the complete local-plus-imported datatype table is
// available, so an unopened imported type cannot survive as an arbitrary
// `Type::Con` and fail in a later compiler phase.
pub(super) fn check_known_types(
    t: &ast::Ty,
    data: &BTreeMap<String, super::DataInfo>,
    span: Span,
) -> Result<(), TypeError> {
    for t in t.walk() {
        if let ast::Ty::Con(name, _) = t {
            if name != kw::TY_OR_NULL && !data.contains_key(name) {
                return Err(ErrKind::UnknownType { name: name.clone() }
                    .at(span)
                    .maybe_help(suggest::suggestion(
                        name,
                        data.keys().map(|known| names::bare_name(known)),
                    )));
            }
        }
    }
    Ok(())
}

pub(super) struct Annot<'a> {
    ty_ex: &'a mut BTreeMap<String, u32>,
    row_ex: &'a mut BTreeMap<String, u32>,
    rigid_ty: &'a BTreeSet<String>,
    rigid_row: &'a BTreeSet<String>,
}

impl<'a> Annot<'a> {
    pub(super) const fn new(
        ty_ex: &'a mut BTreeMap<String, u32>,
        row_ex: &'a mut BTreeMap<String, u32>,
        empty: &'a BTreeSet<String>,
    ) -> Self {
        // No rigid variables: both rigid sets are the shared empty set.
        Self::with_rigid(ty_ex, row_ex, empty, empty)
    }

    // Convert against a supplied rigid type-variable set (and a separate, usually
    // empty, rigid row set). Used to seed a top-level function body where the bare
    // signature type variables are rigid (an implicit `forall`), so the body
    // cannot silently narrow one to a concrete type.
    pub(super) const fn with_rigid(
        ty_ex: &'a mut BTreeMap<String, u32>,
        row_ex: &'a mut BTreeMap<String, u32>,
        rigid_ty: &'a BTreeSet<String>,
        rigid_row: &'a BTreeSet<String>,
    ) -> Self {
        Self {
            ty_ex,
            row_ex,
            rigid_ty,
            rigid_row,
        }
    }
}

// One pending item of an annotation check.
enum Written<'a> {
    Ty(&'a ast::Ty),
    Labels(&'a [ast::EffLabel]),
}

impl Tc<'_> {
    // A label written with arguments must match the effect's declared parameter
    // count; a bare mention stays legal as an unapplied row label.
    pub(super) fn check_annot_rows(&self, t: &ast::Ty, span: Span) -> Result<(), TypeError> {
        self.check_annot(Written::Ty(t), span)
    }

    pub(super) fn check_labels(
        &self,
        labels: &[ast::EffLabel],
        span: Span,
    ) -> Result<(), TypeError> {
        self.check_annot(Written::Labels(labels), span)
    }

    // Preorder over the written type on an explicit stack, so the first error
    // reported is the leftmost one whatever the nesting depth.
    fn check_annot(&self, first: Written<'_>, span: Span) -> Result<(), TypeError> {
        let mut work = vec![first];
        while let Some(item) = work.pop() {
            match item {
                Written::Ty(t) => self.check_annot_node(t, span, &mut work)?,
                Written::Labels(ls) => self.check_label(ls, span, &mut work)?,
            }
        }
        Ok(())
    }

    fn check_annot_node<'a>(
        &self,
        t: &'a ast::Ty,
        span: Span,
        work: &mut Vec<Written<'a>>,
    ) -> Result<(), TypeError> {
        match t {
            ast::Ty::Forall(_, b) | ast::Ty::Coeffect(b, _) => work.push(Written::Ty(b)),
            ast::Ty::Fun(ps, row, r) => {
                work.push(Written::Ty(r));
                if let ast::Row::Cons(ls, _) = row {
                    work.push(Written::Labels(ls));
                }
                work.extend(ps.iter().rev().map(Written::Ty));
            }
            // `OrNull(a)` is a wired-in unary type head, not a datatype. Enforce
            // its arity and that the element has a non-null, single-word runtime
            // representation (so the null word can never collide with a `This(v)`).
            ast::Ty::Con(n, ts) if n == kw::TY_OR_NULL => {
                no_polytype_args(ts, n, span)?;
                let [elem] = ts.as_slice() else {
                    return Err(ErrKind::TooManyTypeArgs {
                        name: n.clone(),
                        takes: 1,
                        given: ts.len(),
                    }
                    .at(span));
                };
                if !self.or_null_ast_element_ok(elem) {
                    return Err(ErrKind::OrNullBadElement {
                        found: or_null_element_desc(elem),
                    }
                    .at(span));
                }
                work.push(Written::Ty(elem));
            }
            ast::Ty::Con(n, ts) => {
                // Impredicativity is a structural property of the written type,
                // independent of whether the head constructor is declared, so it
                // is reported before the existence check.
                no_polytype_args(ts, n, span)?;
                let Some(info) = self.session.data.get(n) else {
                    return Err(ErrKind::UnknownType { name: n.clone() }
                        .at(span)
                        .maybe_help(suggest::suggestion(
                            n,
                            self.session.data.keys().map(|k| names::bare_name(k)),
                        )));
                };
                // Kind-check the application against the constructor's kind. The
                // constructor's kind is the arrow `Kind::arrow(param_kinds)` (for
                // `Vec(a, n : Nat)`, `Type -> Nat -> Type`); each argument peels one
                // domain off, so a mis-kinded or over-supplied argument is a clear
                // message here rather than a downstream unification failure. A
                // syntactically-unknown argument (a bare variable or application) is
                // accepted at any domain: its kind is pinned by inference.
                let arrow = Kind::arrow(&info.param_kinds());
                let mut con_kind = &arrow;
                for (i, arg) in ts.iter().enumerate() {
                    let Kind::Fun(dom, rest) = con_kind else {
                        return Err(ErrKind::TooManyTypeArgs {
                            name: n.clone(),
                            takes: info.params.len(),
                            given: ts.len(),
                        }
                        .at(span));
                    };
                    // Row positions accept only row literals or variables. `Nat`
                    // positions accept only dimension literals or variables.
                    // Anything else (an application, constructor, tuple, ...) has no
                    // representation there and was silently erased to the empty row
                    // or a fresh dimension before. A bare variable stays legal (its
                    // kind is pinned by inference), so genuinely row/nat-polymorphic
                    // uses still check.
                    let mis = |actual: &str| {
                        Err(ErrKind::KindMismatch {
                            index: i + 1,
                            name: n.clone(),
                            expected: dom.show(),
                            actual: actual.to_string(),
                        }
                        .at(span))
                    };
                    match &**dom {
                        Kind::Shape if !matches!(arg, ast::Ty::Shape(_) | ast::Ty::Var(_)) => {
                            return mis(&syntactic_kind(arg).unwrap_or_default().show());
                        }
                        Kind::Row if !matches!(arg, ast::Ty::RowLit(_) | ast::Ty::Var(_)) => {
                            return mis(&syntactic_kind(arg)
                                .map_or_else(|| Kind::Type.show(), |k| k.show()));
                        }
                        Kind::Nat if !matches!(arg, ast::Ty::Nat(_) | ast::Ty::Var(_)) => {
                            return mis(&syntactic_kind(arg)
                                .map_or_else(|| Kind::Type.show(), |k| k.show()));
                        }
                        _ => {
                            if let Some(actual) = syntactic_kind(arg) {
                                if actual != **dom {
                                    return mis(&actual.show());
                                }
                            }
                        }
                    }
                    con_kind = rest;
                }
                work.extend(ts.iter().rev().map(Written::Ty));
            }
            ast::Ty::App(v, ts) => {
                no_polytype_args(ts, v, span)?;
                work.extend(ts.iter().rev().map(Written::Ty));
            }
            ast::Ty::Tuple(ts) | ast::Ty::UnboxedTuple(ts) => {
                work.extend(ts.iter().rev().map(Written::Ty));
            }
            ast::Ty::UnboxedRecord(fields) => {
                work.extend(fields.iter().rev().map(|(_, t)| Written::Ty(t)));
            }
            // A `{..}` row literal in argument position: its labels are validated
            // like any other effect row.
            ast::Ty::RowLit(ast::Row::Cons(ls, _)) => work.push(Written::Labels(ls)),
            ast::Ty::Int
            | ast::Ty::I64
            | ast::Ty::U64
            | ast::Ty::Bool
            | ast::Ty::Unit
            | ast::Ty::Float
            | ast::Ty::Char
            | ast::Ty::Str
            | ast::Ty::Var(_)
            | ast::Ty::State(_)
            | ast::Ty::Nat(_)
            | ast::Ty::Shape(_)
            | ast::Ty::RowLit(ast::Row::Empty) => {}
        }
        Ok(())
    }

    // Checks the first label and queues its arguments ahead of the rest.
    fn check_label<'a>(
        &self,
        labels: &'a [ast::EffLabel],
        span: Span,
        work: &mut Vec<Written<'a>>,
    ) -> Result<(), TypeError> {
        let Some((l, rest)) = labels.split_first() else {
            return Ok(());
        };
        let known = self
            .session
            .eff_ops
            .values()
            .find(|i| i.effect_name.as_str() == l.name)
            .map(|i| i.eff_params.len());
        match known {
            Some(want) => {
                if !l.args.is_empty() && l.args.len() != want {
                    return Err(ErrKind::EffectArity {
                        name: l.name.clone(),
                        want,
                        got: l.args.len(),
                    }
                    .at(span));
                }
            }
            None if !is_builtin_effect(&l.name) => {
                return Err(ErrKind::UnknownEffect {
                    name: l.name.clone(),
                }
                .at(span)
                .maybe_help(suggest::suggestion(
                    &l.name,
                    self.session
                        .eff_ops
                        .values()
                        .map(|i| names::bare_name(i.effect_name.as_str())),
                )));
            }
            None => {}
        }
        work.push(Written::Labels(rest));
        work.extend(l.args.iter().rev().map(Written::Ty));
        Ok(())
    }

    // Convert one annotation against fresh (per-annotation) tyvar/row maps. Use
    // when an annotation stands alone; sites that share named tyvars across
    // several annotations build the maps once and reuse `convert_annot`.
    pub(super) fn convert_annot_fresh(&mut self, t: &ast::Ty) -> Type {
        let mut ty_ex = BTreeMap::new();
        let mut row_ex = BTreeMap::new();
        let no_rigid = BTreeSet::new();
        let mut a = Annot::new(&mut ty_ex, &mut row_ex, &no_rigid);
        self.convert_annot(t, &mut a)
    }

    pub(super) fn convert_annot(&mut self, t: &ast::Ty, a: &mut Annot<'_>) -> Type {
        self.annot_leaf(t, a).unwrap_or_else(|| {
            Stack::new()
                .enter(|stk| self.annot_node(stk, t, a))
                .finish()
        })
    }

    // A written type with no nested type, answered without a heap frame.
    fn annot_leaf(&mut self, t: &ast::Ty, a: &mut Annot<'_>) -> Option<Type> {
        Some(match t {
            ast::Ty::Int => Type::Int,
            ast::Ty::I64 => Type::I64,
            ast::Ty::U64 => Type::U64,
            ast::Ty::Bool => Type::Bool,
            ast::Ty::Unit => Type::Unit,
            ast::Ty::Float => Type::Float,
            ast::Ty::Char => Type::Char,
            ast::Ty::Str => Type::Str,
            ast::Ty::Var(n) => self.annot_var(n, a),
            // A `var` state cell reuses the pinned existential id it was desugared to;
            // see the canonical note on `ast::Ty::State`.
            ast::Ty::State(n) => Type::Exist(*n),
            ast::Ty::Nat(n) => Type::Nat(*n),
            ast::Ty::Coeffect(..)
            | ast::Ty::Forall(..)
            | ast::Ty::Fun(..)
            | ast::Ty::Con(..)
            | ast::Ty::App(..)
            | ast::Ty::Tuple(_)
            | ast::Ty::UnboxedTuple(_)
            | ast::Ty::UnboxedRecord(_)
            | ast::Ty::Shape(_)
            | ast::Ty::RowLit(_) => return None,
        })
    }

    fn annot_var(&mut self, n: &str, a: &mut Annot<'_>) -> Type {
        if a.rigid_ty.contains(n) {
            Type::Var(Sym::from(n))
        } else if let Some(e) = a.ty_ex.get(n) {
            Type::Exist(*e)
        } else {
            let e = self.push_ex();
            a.ty_ex.insert(n.to_string(), e);
            Type::Exist(e)
        }
    }

    #[allow(clippy::future_not_send)] // borrows the current worker\'s heap stack
    async fn annot_in(&mut self, stk: &mut Stk, t: &ast::Ty, a: &mut Annot<'_>) -> Type {
        match self.annot_leaf(t, a) {
            Some(leaf) => leaf,
            None => stk.descend(|stk| self.annot_node(stk, t, a)).await,
        }
    }

    #[allow(clippy::future_not_send)] // borrows the current worker\'s heap stack
    async fn annot_all(&mut self, stk: &mut Stk, ts: &[ast::Ty], a: &mut Annot<'_>) -> Vec<Type> {
        let mut out = Vec::with_capacity(ts.len());
        for t in ts {
            out.push(self.annot_in(stk, t, a).await);
        }
        out
    }

    // One nested written type per heap frame, children in source order: the
    // existentials a signature introduces are numbered in that order.
    #[allow(clippy::future_not_send)] // borrows the current worker\'s heap stack
    async fn annot_node(&mut self, stk: &mut Stk, t: &ast::Ty, a: &mut Annot<'_>) -> Type {
        match t {
            // A usage row that survives desugar is a wired closure-usage contract
            // (`@ once` on a function type); carry it on the semantic type so
            // subsumption can check it contravariantly. `@ noalloc` was already
            // lifted to the fn certificate, and every other position was rejected.
            ast::Ty::Coeffect(inner, row) => {
                Type::Coeffect(Box::new(self.annot_in(stk, inner, a).await), row.clone())
            }
            ast::Ty::Forall(names, body) => {
                let mut rows = BTreeSet::new();
                ty_row_vars(body, &mut rows);
                let (row_names, ty_names): (Vec<_>, Vec<_>) =
                    names.iter().cloned().partition(|n| rows.contains(n));
                let mut rigid_ty = a.rigid_ty.clone();
                rigid_ty.extend(ty_names.iter().cloned());
                let mut rigid_row = a.rigid_row.clone();
                rigid_row.extend(row_names.iter().cloned());
                let mut a2 = Annot {
                    ty_ex: a.ty_ex,
                    row_ex: a.row_ex,
                    rigid_ty: &rigid_ty,
                    rigid_row: &rigid_row,
                };
                let mut out = self.annot_in(stk, body, &mut a2).await;
                for n in row_names.iter().rev() {
                    out = Type::RowForall(Sym::from(n), Box::new(out));
                }
                for n in ty_names.iter().rev() {
                    out = Type::Forall(Sym::from(n), Box::new(out));
                }
                out
            }
            ast::Ty::Fun(ps, row, r) => {
                let params = self.annot_all(stk, ps, a).await;
                let row = self.annot_row(stk, row, a).await;
                Type::fun_eff(params, row, self.annot_in(stk, r, a).await)
            }
            // `OrNull(a)` is a wired-in type head, not a datatype: one argument,
            // lowered to the dedicated `OrNull` node. A non-unary spelling falls
            // through to the ordinary constructor path so it fails as a bad
            // application; the element-soundness check runs in the annotation pass.
            ast::Ty::Con(n, args) if n == kw::TY_OR_NULL && args.len() == 1 => {
                Type::OrNull(Box::new(self.annot_in(stk, &args[0], a).await))
            }
            ast::Ty::Con(n, args) => {
                // A `Row`-kinded parameter position takes an effect row, not a
                // type, so its argument is lowered as a row (`Cmd(a, e)`).
                let kinds = self.session.data.get(n).map(DataInfo::param_kinds);
                let mut conv = Vec::with_capacity(args.len());
                for (i, x) in args.iter().enumerate() {
                    let is_row = kinds
                        .as_ref()
                        .and_then(|ks| ks.get(i))
                        .is_some_and(Kind::is_row);
                    conv.push(if is_row {
                        Type::Row(self.row_annot_arg(stk, x, a).await)
                    } else {
                        self.annot_in(stk, x, a).await
                    });
                }
                // Trailing phantom parameters may be left off: `Map(k, v)` names
                // the arity-3 `Map(k, v, ord)` with a fresh brand for the omitted
                // `ord` (so pre-brand source keeps checking). Only a partial (not
                // empty: a bare `Map` is a higher-kinded head) application fills,
                // each missing position a fresh existential of its declared kind.
                if let Some(ks) = &kinds {
                    if !conv.is_empty() && conv.len() < ks.len() {
                        for k in &ks[conv.len()..] {
                            conv.push(match k {
                                Kind::Row | Kind::Shape => {
                                    Type::Row(EffRow::Exist(self.push_ex_row()))
                                }
                                _ => Type::Exist(self.push_ex()),
                            });
                        }
                    }
                }
                Type::Con(Sym::from(n), conv)
            }
            ast::Ty::App(v, args) => {
                // The head is a type variable (rigid or to-be-unified), applied.
                let head = self.annot_var(v, a);
                Type::apps(head, self.annot_all(stk, args, a).await)
            }
            ast::Ty::Tuple(ts) => Type::Tuple(self.annot_all(stk, ts, a).await),
            ast::Ty::UnboxedTuple(ts) => Type::UnboxedTuple(self.annot_all(stk, ts, a).await),
            ast::Ty::UnboxedRecord(fs) => {
                let mut fields = Vec::with_capacity(fs.len());
                for (n, x) in fs {
                    fields.push((Sym::from(n.as_str()), self.annot_in(stk, x, a).await));
                }
                Type::UnboxedRecord(fields)
            }
            ast::Ty::Shape(row) | ast::Ty::RowLit(row) => {
                Type::Row(self.annot_row(stk, row, a).await)
            }
            // Leaves are answered by `annot_leaf` before a frame is scheduled.
            leaf => self.annot_leaf(leaf, a).unwrap_or(Type::Unit),
        }
    }

    // Lower a type argument sitting at a `Row`-kinded position of a constructor
    // (`Cmd(a, e)`): only a row variable can be written there, rigid under an
    // enclosing `forall`, otherwise a fresh row existential shared by name with
    // any other mention (so `Cmd(a, e)` and a `! {e}` tail unify).
    #[allow(clippy::future_not_send)] // borrows the current worker\'s heap stack
    async fn row_annot_arg(&mut self, stk: &mut Stk, x: &ast::Ty, a: &mut Annot<'_>) -> EffRow {
        match x {
            ast::Ty::Shape(row) | ast::Ty::RowLit(row) => self.annot_row(stk, row, a).await,
            ast::Ty::Var(m) => self.annot_row_var(m, a),
            _ => EffRow::Empty,
        }
    }

    fn annot_row_var(&mut self, v: &str, a: &mut Annot<'_>) -> EffRow {
        if v == names::WILD {
            EffRow::Exist(self.push_ex_row())
        } else if a.rigid_row.contains(v) {
            EffRow::Var(Sym::from(v))
        } else if let Some(e) = a.row_ex.get(v) {
            EffRow::Exist(*e)
        } else {
            let e = self.push_ex_row();
            a.row_ex.insert(v.to_string(), e);
            EffRow::Exist(e)
        }
    }

    #[allow(clippy::future_not_send)] // borrows the current worker\'s heap stack
    async fn annot_row(&mut self, stk: &mut Stk, row: &ast::Row, a: &mut Annot<'_>) -> EffRow {
        let (labels, tail) = match row {
            ast::Row::Empty => return EffRow::Empty,
            ast::Row::Cons(ls, tl) => (ls, tl),
        };
        let base = tail
            .as_ref()
            .map_or(EffRow::Empty, |v| self.annot_row_var(v, a));
        let mut converted = Vec::with_capacity(labels.len());
        for l in labels {
            converted.push(Label {
                name: Sym::from(&l.name),
                args: self.annot_all(stk, &l.args, a).await,
            });
        }
        EffRow::canonical(converted, base)
    }

    // Map the representation-relevant written forms into semantic types and
    // ask the shared policy/physical authority. A newtype-shaped or opaque
    // nominal is not assumed to keep a wrapper after representation lowering.
    fn or_null_ast_element_ok(&self, t: &ast::Ty) -> bool {
        let semantic = match t {
            ast::Ty::Int => Type::Int,
            ast::Ty::I64 => Type::I64,
            ast::Ty::U64 => Type::U64,
            ast::Ty::Bool => Type::Bool,
            ast::Ty::Str => Type::Str,
            ast::Ty::Tuple(_) => Type::Tuple(Vec::new()),
            ast::Ty::Con(n, _) if n != kw::TY_OR_NULL => Type::Con(Sym::from(n), Vec::new()),
            _ => return false,
        };
        self.or_null_element_ok(&semantic)
    }

    /// Whether a semantic type has source permission and a proof that its
    /// runtime element is one non-zero word.
    pub(super) fn or_null_element_ok(&self, ty: &Type) -> bool {
        is_or_null_element_in(ty, |name| self.nominal_is_boxed(name))
    }

    // Constructor shape is not representation evidence: ordinary one-field
    // datatypes allocate, while source newtypes with that shape are erased.
    // Imported opaque declarations keep this explicit fact even when their
    // constructors are hidden.
    fn nominal_is_boxed(&self, name: Sym) -> bool {
        self.session
            .data
            .get(name.as_str())
            .is_some_and(|data| data.repr == NominalRepr::BoxedCell)
    }
}

// Predicativity at the source: a type-constructor argument ranges over
// monotypes, so a polytype written directly as one (`List(forall a. ...)`) is
// impredicative. Foralls nested under a function arrow (a rank-N argument or
// result) or declared as a data field stay legal, since those are not a type
// argument. The check is syntactic, so it fires before inference and points at
// the annotation rather than surfacing later as a leaked rigid variable.
fn no_polytype_args(args: &[ast::Ty], head: &str, span: Span) -> Result<(), TypeError> {
    if args.iter().any(|a| matches!(a, ast::Ty::Forall(..))) {
        return Err(ErrKind::ImpredicativeTypeArg {
            head: head.to_string(),
        }
        .at(span));
    }
    Ok(())
}

// A short description of a rejected `OrNull` element, for the diagnostic.
fn or_null_element_desc(t: &ast::Ty) -> String {
    match t {
        ast::Ty::Unit => "`Unit`".into(),
        ast::Ty::Float => "`Float`".into(),
        ast::Ty::Char => "`Char`".into(),
        ast::Ty::Con(n, _) => format!("`{n}`"),
        ast::Ty::Var(v) => format!("the type variable `{v}`"),
        ast::Ty::UnboxedTuple(_) | ast::Ty::UnboxedRecord(_) => "an unboxed product".into(),
        ast::Ty::Fun(..) => "a function type".into(),
        _ => "that type".into(),
    }
}

// The kind a written type argument commits to by its syntax alone: a `{..}` row
// literal is `Row`, a natural literal is `Nat`, and any concrete type
// constructor or scalar is `Type`. A bare variable or higher-kinded application
// returns `None` (its kind is not fixed by syntax, so the kind checker defers to
// inference and accepts it at any domain).
const fn syntactic_kind(t: &ast::Ty) -> Option<Kind> {
    match t {
        ast::Ty::Shape(_) => Some(Kind::Shape),
        ast::Ty::RowLit(_) => Some(Kind::Row),
        ast::Ty::Nat(_) => Some(Kind::Nat),
        ast::Ty::Var(_) | ast::Ty::App(..) | ast::Ty::State(_) => None,
        _ => Some(Kind::Type),
    }
}

fn ty_row_vars(t: &ast::Ty, out: &mut BTreeSet<String>) {
    // A row's tail variable, wherever a row occurs (a function arrow or a
    // `Row`-kinded `{.. | r}` literal). The tail var is row-position data the
    // child spine does not yield, so match it explicitly; the spine then recurses
    // every nested type (App args and label-argument types the old match skipped).
    for t in t.walk() {
        if let ast::Ty::Fun(_, ast::Row::Cons(_, Some(v)), _)
        | ast::Ty::Shape(ast::Row::Cons(_, Some(v)))
        | ast::Ty::RowLit(ast::Row::Cons(_, Some(v))) = t
        {
            out.insert(v.clone());
        }
    }
}

// Repeated under-applied constructor spellings in one signature share their
// fills. Otherwise `Map(k, v) -> Map(k, v)` could acquire distinct phantom
// brands in its parameter and result.
type SaturateMemo = BTreeMap<(Sym, Vec<Type>), Vec<Type>>;

// Saturate an under-applied constructor spine: `Map(k, v)` names the arity-3
// `Map(k, v, ord)`, filling each omitted trailing parameter of its declared
// kind. `fill` supplies each omitted parameter by kind, constructor
// occurrence and slot. Only a partial
// application fills: a bare `Map` head is a higher-kinded operand and is left
// untouched, and a fully applied spine is unchanged. `memo` scopes fill
// sharing (see `SaturateMemo`).
fn saturate_fill(
    mut t: Type,
    data: &BTreeMap<String, super::DataInfo>,
    fill: &dyn Fn(&Kind, usize, usize) -> Type,
    memo: &mut SaturateMemo,
) -> Type {
    // Each reduction sees the fully saturated arguments, in source order.
    enum Task {
        Visit(Type),
        Finish(Type, usize),
    }
    fn fields(t: &mut Type, mut visit: impl FnMut(&mut Type)) {
        match t {
            Type::Con(_, args) | Type::Tuple(args) | Type::UnboxedTuple(args) => {
                args.iter_mut().for_each(visit);
            }
            Type::UnboxedRecord(fields) => fields.iter_mut().for_each(|(_, ty)| visit(ty)),
            Type::Fun(args, _, result) => {
                args.iter_mut().for_each(&mut visit);
                visit(result);
            }
            Type::App(head, arg) => {
                visit(head);
                visit(arg);
            }
            Type::Forall(_, body) | Type::RowForall(_, body) | Type::OrNull(body) => visit(body),
            _ => {}
        }
    }
    let mut results = worklist::run(
        Task::Visit(t.take()),
        |task, tasks, results: &mut Vec<Type>| match task {
            Task::Visit(mut ty) => {
                let mark = tasks.len();
                fields(&mut ty, |child| tasks.push(Task::Visit(child.take())));
                if tasks.len() == mark {
                    results.push(ty);
                } else {
                    tasks.push(Task::Finish(ty, results.len()));
                    tasks[mark..].reverse();
                }
            }
            Task::Finish(mut ty, mark) => {
                let mut children = results.drain(mark..);
                fields(&mut ty, |child| {
                    *child = children.next().expect("one result per field");
                });
                drop(children);
                if let Type::Con(n, conv) = &mut ty {
                    if let Some(info) = data.get(n.as_str()) {
                        if !conv.is_empty() && conv.len() < info.params.len() {
                            let kinds = &info.param_kinds()[conv.len()..];
                            let occurrence = memo.len();
                            let suffix = memo
                                .entry((*n, conv.clone()))
                                .or_insert_with(|| {
                                    kinds
                                        .iter()
                                        .enumerate()
                                        .map(|(slot, kind)| fill(kind, occurrence, slot))
                                        .collect()
                                })
                                .clone();
                            conv.extend(suffix);
                        }
                    }
                }
                results.push(ty);
            }
        },
    );
    results.pop().expect("saturated root")
}

// The exported-scheme twin of the fill in `convert_annot` (which mints
// existentials for the body check): each omitted brand is a fresh variable,
// quantified into the scheme by the caller's `collect_*_vars`, so a function
// signature over `Map(k, v)` stays brand-polymorphic. `memo` must span every
// annotation of one declaration (params and result together), so a spelling
// repeated across them shares its fill.
fn saturate_cons(
    owner: &str,
    t: Type,
    data: &BTreeMap<String, super::DataInfo>,
    memo: &mut SaturateMemo,
) -> Type {
    saturate_fill(
        t,
        data,
        &|kind, occurrence, slot| {
            let var = Sym::from(names::implicit_parameter(owner, occurrence, slot));
            match kind {
                Kind::Row | Kind::Shape => Type::Row(EffRow::Var(var)),
                _ => Type::Var(var),
            }
        },
        memo,
    )
}

// Datatype-field saturation: an omitted brand is pinned to the concrete
// `Canonical` default rather than left polymorphic, since a field's brand is not
// a parameter of the enclosing type and cannot be quantified over. This lets a
// `Map`-backed newtype field (`type Graph(k) = Graph(Map(k, List(k)))`) agree
// with a `Map` value, which a fresh per-field variable could not.
fn saturate_field(t: Type, data: &BTreeMap<String, super::DataInfo>) -> Type {
    // The constant fill makes sharing a no-op; the memo is per-field scratch.
    saturate_fill(
        t,
        data,
        &|kind, _, _| match kind {
            Kind::Row | Kind::Shape => Type::Row(EffRow::Var(Sym::fresh())),
            _ => Type::Con(Sym::from(CANONICAL), vec![]),
        },
        &mut SaturateMemo::new(),
    )
}

// Normalize a declaration's parallel `param_kinds` to a full-length vector: an
// empty annotation means every parameter has kind `Type` (the common case).
fn normalize_kinds(params: &[String], kinds: &[Kind]) -> Vec<Kind> {
    if kinds.len() == params.len() {
        kinds.to_vec()
    } else {
        vec![Kind::Type; params.len()]
    }
}

// Quantify a constructor scheme over its parameters, each with the right binder
// for its kind: a `Row`-kinded parameter becomes a `RowForall` (opened to a
// fresh row existential at each use), every other a `Forall`.
fn wrap_scheme(params: &[String], kinds: &[Kind], body: Type) -> Type {
    let mut out = body;
    for (p, k) in params.iter().zip(kinds).rev() {
        let s = Sym::from(p);
        out = match k {
            Kind::Row | Kind::Shape => Type::RowForall(s, Box::new(out)),
            _ => Type::Forall(s, Box::new(out)),
        };
    }
    out
}

// Type variables outside every quantifier and coeffect wrapper. The effect
// row's label arguments carry type variables too (`{Log(w) | e}`): missing
// them made an enclosing signature's row-only variable look free at a local
// `let`, so generalization wrongly quantified it.
pub(super) fn collect_type_vars(t: &Type, out: &mut BTreeSet<Sym>) {
    let mut subterms = t.subterms();
    while let Some(t) = subterms.next() {
        match t {
            Type::Var(n) => _ = out.insert(*n),
            Type::Forall(..) | Type::RowForall(..) | Type::Coeffect(..) => subterms.skip_children(),
            _ => {}
        }
    }
}

// Per-variable kinds across one declaration's annotations. Every occurrence of
// a type variable demands one kind from its position (a constructor's declared
// parameter kind, a row tail, a dimension slot, an applied head, plain type
// everywhere else); the first occurrence records the demand and a conflicting
// later occurrence is an error naming both kinds. The syntactic gate in
// `check_annot_rows` accepts a bare variable at any Row/Nat position without
// ever reconciling two occurrences, so `Cmd(e, e)` (the same variable at kind
// Type and kind Row) used to pass; this pass closes that hole. Deliberately no
// kind metavariables: a variable's kind is whatever its positions demand, and
// disagreement is an error rather than an inference problem.
pub(super) fn demand_var_kinds(
    t: &ast::Ty,
    data: &BTreeMap<String, super::DataInfo>,
    vars: &mut BTreeMap<String, Kind>,
    span: Span,
) -> Result<(), TypeError> {
    let mut work = vec![Demand::Ty(t)];
    let mut result = Ok(());
    while let Some(task) = work.pop() {
        match task {
            // A failure stops new demands but still unwinds the binder scopes
            // it was found under.
            Demand::Restore(stash) => {
                for (v, prev) in stash {
                    match prev {
                        Some(k) => {
                            vars.insert(v.clone(), k);
                        }
                        None => {
                            vars.remove(v);
                        }
                    }
                }
            }
            _ if result.is_err() => {}
            Demand::Var(v, k) => match vars.get(v) {
                None => {
                    vars.insert(v.to_string(), k);
                }
                Some(prev) if *prev == k => {}
                Some(prev) => {
                    result = Err(ErrKind::KindVarConflict {
                        var: v.to_string(),
                        first: prev.show(),
                        second: k.show(),
                    }
                    .at(span));
                }
            },
            Demand::Row(ast::Row::Empty) => {}
            Demand::Row(ast::Row::Cons(labels, tail)) => {
                work.extend(tail.iter().map(|v| Demand::Var(v, Kind::Row)));
                work.extend(
                    labels
                        .iter()
                        .rev()
                        .flat_map(|l| l.args.iter().rev().map(Demand::Ty)),
                );
            }
            Demand::Ty(t) => match t {
                ast::Ty::Var(v) => work.push(Demand::Var(v, Kind::Type)),
                ast::Ty::App(head, args) => {
                    // An applied variable head is higher-kinded: as many plain-type
                    // domains as it was given arguments, yielding a plain type.
                    let doms = vec![Kind::Type; args.len()];
                    work.extend(args.iter().rev().map(Demand::Ty));
                    work.push(Demand::Var(head, Kind::arrow(&doms)));
                }
                ast::Ty::Con(n, args) => {
                    let kinds = data.get(n).map_or_default(DataInfo::param_kinds);
                    for (i, arg) in args.iter().enumerate().rev() {
                        work.push(match (kinds.get(i), arg) {
                            (Some(Kind::Shape), ast::Ty::Var(v)) => Demand::Var(v, Kind::Shape),
                            (Some(Kind::Row), ast::Ty::Var(v)) => Demand::Var(v, Kind::Row),
                            (Some(Kind::Nat), ast::Ty::Var(v)) => Demand::Var(v, Kind::Nat),
                            (Some(Kind::Row), ast::Ty::RowLit(r)) => Demand::Row(r),
                            _ => Demand::Ty(arg),
                        });
                    }
                }
                ast::Ty::Fun(ps, row, ret) => {
                    work.push(Demand::Ty(ret));
                    work.push(Demand::Row(row));
                    work.extend(ps.iter().rev().map(Demand::Ty));
                }
                ast::Ty::Forall(vs, b) => {
                    // Bound variables scope to the body: stash any outer records for
                    // the bound names, check the body against fresh entries, then
                    // restore the outer scope's records.
                    work.push(Demand::Restore(
                        vs.iter().map(|v| (v, vars.remove(v))).collect(),
                    ));
                    work.push(Demand::Ty(b));
                }
                ast::Ty::Tuple(ts) | ast::Ty::UnboxedTuple(ts) => {
                    work.extend(ts.iter().rev().map(Demand::Ty));
                }
                ast::Ty::UnboxedRecord(fs) => {
                    work.extend(fs.iter().rev().map(|(_, x)| Demand::Ty(x)));
                }
                ast::Ty::Coeffect(b, _) => work.push(Demand::Ty(b)),
                ast::Ty::Shape(ast::Row::Cons(axes, tail)) => {
                    work.extend(tail.iter().map(|v| Demand::Var(v, Kind::Shape)));
                    for axis in axes {
                        if let [ast::Ty::Var(v)] = axis.args.as_slice() {
                            work.push(Demand::Var(v, Kind::Nat));
                        }
                    }
                }
                ast::Ty::RowLit(r) => work.push(Demand::Row(r)),
                _ => {}
            },
        }
    }
    result
}

// One pending step of `demand_var_kinds`: a written type or row still to scan,
// one variable occurrence with the kind its position demands, or the outer
// records a `forall` shadowed, put back once its body is done.
enum Demand<'a> {
    Ty(&'a ast::Ty),
    Row(&'a ast::Row),
    Var(&'a str, Kind),
    Restore(Vec<(&'a String, Option<Kind>)>),
}

// True when a declaration carries a full type signature (every parameter and
// the return type annotated, not a constant): the condition under which
// `annotation_scheme` yields a scheme, which is what keeps annotated polymorphic
// recursion decidable.
pub(super) fn fully_annotated(d: &Decl<Core>) -> bool {
    !d.konst && d.params.iter().all(|p| p.ty.is_some()) && d.ret.is_some()
}

// The names an annotation uses at a *row* position: an arrow tail `{.. | e}` or
// a `Row`-kinded constructor slot (`Cmd(a, e)`). Those are effect-row variables;
// every other name in the annotation is a type variable. Needs the data map to
// know which constructor slots are `Row`-kinded.
fn ann_row_var_names(
    t: &ast::Ty,
    data: &BTreeMap<String, super::DataInfo>,
    out: &mut BTreeSet<Sym>,
) {
    // Node-specific: a `Con`'s `Row`-kinded slots naming a bare variable, and a
    // row tail variable on an arrow or a `{.. | r}` row literal. Everything else
    // recurses through the spine, which reaches App args, label-argument types,
    // and the row-literal labels the old match skipped.
    for t in t.walk() {
        match t {
            ast::Ty::Con(n, args) => {
                if let Some(info) = data.get(n) {
                    for (i, arg) in args.iter().enumerate() {
                        if matches!(
                            info.params.get(i).map(|p| &p.kind),
                            Some(Kind::Row | Kind::Shape)
                        ) {
                            if let ast::Ty::Var(m) = arg {
                                out.insert(Sym::from(m));
                            }
                        }
                    }
                }
            }
            ast::Ty::Fun(_, ast::Row::Cons(_, Some(v)), _)
            | ast::Ty::Shape(ast::Row::Cons(_, Some(v)))
            | ast::Ty::RowLit(ast::Row::Cons(_, Some(v))) => {
                out.insert(Sym::from(v));
            }
            _ => {}
        }
    }
}

// Type-variable names appearing free (not bound by a nested `forall`) in an
// annotation. A name at a `Row`-kinded position is an effect-row variable, not a
// type variable, so `signature_ty_vars` subtracts those; this walk alone does
// not distinguish them.
fn ann_free_ty_vars(t: &ast::Ty, bound: &mut Vec<String>, out: &mut BTreeSet<String>) {
    // `Err(k)` drops the `k` binders of a `forall` whose body is finished.
    let mut work = vec![Ok(t)];
    while let Some(task) = work.pop() {
        let t = match task {
            Ok(t) => t,
            Err(k) => {
                bound.truncate(bound.len() - k);
                continue;
            }
        };
        match t {
            ast::Ty::Var(n) | ast::Ty::App(n, _) if !bound.iter().any(|b| b == n) => {
                out.insert(n.clone());
            }
            ast::Ty::Forall(names, _) => {
                bound.extend(names.iter().cloned());
                work.push(Err(names.len()));
            }
            _ => {}
        }
        t.each_child(&mut |c| work.push(Ok(c)));
    }
}

// The bare type variables of a top-level function's signature (parameters,
// return, `given` constraints, and parametric-effect arguments), excluding any
// bound by a nested `forall` and any that sit at a row position. Each is an
// implicit `forall a`: it enters the body check rigid so the body cannot narrow
// it, and generalization re-quantifies it into the exported scheme. A constant
// has no signature arrow to quantify, so it yields nothing.
pub(super) fn signature_ty_vars(
    d: &Decl<Core>,
    data: &BTreeMap<String, super::DataInfo>,
) -> BTreeSet<String> {
    if d.konst {
        return BTreeSet::new();
    }
    let mut out = BTreeSet::new();
    let mut bound = Vec::new();
    for p in &d.params {
        if let Some(t) = &p.ty {
            ann_free_ty_vars(t, &mut bound, &mut out);
        }
    }
    if let Some(t) = &d.ret {
        ann_free_ty_vars(t, &mut bound, &mut out);
    }
    for c in &d.constraints {
        ann_free_ty_vars(&c.ty, &mut bound, &mut out);
    }
    if let Some(ls) = &d.eff {
        for al in ls {
            for a in &al.args {
                ann_free_ty_vars(a, &mut bound, &mut out);
            }
        }
    }
    let mut rows = BTreeSet::new();
    for p in &d.params {
        if let Some(t) = &p.ty {
            ann_row_var_names(t, data, &mut rows);
        }
    }
    if let Some(t) = &d.ret {
        ann_row_var_names(t, data, &mut rows);
    }
    for c in &d.constraints {
        ann_row_var_names(&c.ty, data, &mut rows);
    }
    for r in &rows {
        out.remove(r.as_str());
    }
    out
}

pub(super) fn annotation_scheme(
    d: &Decl<Core>,
    data: &BTreeMap<String, super::DataInfo>,
) -> Option<Type> {
    if d.konst {
        return None;
    }
    let annots: Vec<&ast::Ty> = d
        .params
        .iter()
        .map(|p| p.ty.as_ref())
        .collect::<Option<_>>()?;
    let ret = d.ret.as_ref()?;
    // Classify the annotation's free names into row variables and type variables
    // by where they appear, then convert with that row-variable set so a name at
    // a row position lowers to a row uniformly (an arrow tail and a `Cmd(a, e)`
    // slot agree). Quantify each with the binder for its sort.
    let mut row_names = BTreeSet::new();
    for t in &annots {
        ann_row_var_names(t, data, &mut row_names);
    }
    ann_row_var_names(ret, data, &mut row_names);
    // One fill scope for the whole signature: a spelling repeated between a
    // parameter and the result shares its minted brand (see `SaturateMemo`).
    let mut memo = SaturateMemo::new();
    let pt: Vec<Type> = annots
        .into_iter()
        .map(|t| saturate_cons(&d.name, convert_data_rp(t, &row_names), data, &mut memo))
        .collect();
    let rt = saturate_cons(&d.name, convert_data_rp(ret, &row_names), data, &mut memo);
    let mut tvars = BTreeSet::new();
    let mut rvars = BTreeSet::new();
    for t in &pt {
        collect_type_vars(t, &mut tvars);
        collect_row_vars(t, &mut rvars);
    }
    collect_type_vars(&rt, &mut tvars);
    collect_row_vars(&rt, &mut rvars);
    let mut out = wrap_forall(&tvars.into_iter().collect::<Vec<_>>(), Type::fun(pt, rt));
    for v in rvars.into_iter().rev() {
        out = Type::RowForall(v, Box::new(out));
    }
    Some(out)
}

pub(super) fn fn_stub(d: &Decl<Core>, data: &BTreeMap<String, super::DataInfo>) -> Type {
    // A constant's stub is its value type: the annotation if given, else a
    // fresh monovar refined when the body is inferred.
    if d.konst {
        return d.ret.as_ref().map_or_else(
            || Type::Var(Sym::fresh()),
            |ann| {
                let t = saturate_cons(&d.name, convert_data(ann), data, &mut SaturateMemo::new());
                let mut vars = BTreeSet::new();
                collect_type_vars(&t, &mut vars);
                wrap_forall(&vars.into_iter().collect::<Vec<_>>(), t)
            },
        );
    }
    if let Some(scheme) = annotation_scheme(d, data) {
        return scheme;
    }
    // Fresh, unforgeable placeholder type vars for the stub scheme, minted from
    // the interner rather than manufactured as `s@{i}` text.
    let n = d.params.len();
    let vars: Vec<Sym> = (0..=n).map(|_| Sym::fresh()).collect();
    let pt: Vec<Type> = vars[..n].iter().map(|v| Type::Var(*v)).collect();
    let rt = Type::Var(vars[n]);
    wrap_forall(&vars, Type::fun(pt, rt))
}

// Type signatures for the surface builtins that carry neither a `Builtin` nor a
// `FloatOp` registry row: output, the interpolation display printer, and the
// coercions. The enum builtins carry their own signature on their registry row
// (`Builtin::signature`, `FloatOp::signature`); `base_env` seeds all three.
const NON_ENUM_SIGS: &[(&str, &str)] = &[
    ("print", "forall a. (a) -> Unit ! {IO}"),
    ("println", "forall a. (a) -> Unit ! {IO}"),
    ("prim_print", "forall a. (a) -> Unit ! {IO}"),
    ("prim_println", "forall a. (a) -> Unit ! {IO}"),
    ("prim_read_int", "() -> Int ! {IO}"),
    ("prim_read_line", "() -> String ! {IO}"),
    ("prim_rand", "() -> Int ! {IO}"),
    ("prim_entropy", "() -> Int ! {IO}"),
    ("srand", "(Int) -> Unit ! {IO}"),
    ("error", "forall a. (Int) -> a ! {Exn}"),
    ("fatal", "forall a. (String) -> a ! {Exn}"),
    // The interpolation display printer (`names::DISPLAY_FN`); total and
    // type-directed, elaborated by the display intercept rather than dispatched.
    ("__display", "forall a. (a) -> String"),
    ("ord", "(Char) -> Int"),
    ("chr", "(Int) -> Char"),
];

/// Declared names and signatures for the compiler's primitive environment.
///
/// Includes surface builtins, runtime calls and inline floating-point operations.
pub fn builtin_sigs() -> impl Iterator<Item = (&'static str, &'static str)> {
    NON_ENUM_SIGS
        .iter()
        .map(|&(n, s)| (n, s))
        .chain(
            Builtin::ALL
                .iter()
                .filter_map(|b| Some((b.name(), b.signature()?))),
        )
        .chain(FloatOp::ALL.iter().map(|f| (f.name(), f.signature())))
}

fn base_env() -> Result<Env, TypeError> {
    builtin_sigs()
        .map(|(n, s)| Ok((Sym::from(n), parse_sig(n, s)?.0)))
        .collect()
}

type BuildDataResult = (
    BTreeMap<String, DataInfo>,
    BTreeMap<String, CtorInfo>,
    BTreeMap<String, EffOpInfo>,
    Env,
);

pub(super) fn build_data(
    prog: &Program<Core>,
    ambient: &BTreeMap<String, DataInfo>,
) -> Result<BuildDataResult, TypeError> {
    let mut data = BTreeMap::new();
    let mut ctors = BTreeMap::new();
    let mut env = base_env()?;
    // When the record/replay/durable machinery is imported, `print`/`println`
    // route through the interceptable `Output` capability instead of the ambient
    // `IO`, so the replay handlers can drop output during a replayed prefix (and
    // the incremental trace engine can capture a memo's output onto its trace).
    // Without it they keep their `{IO}` row, so the rest of the corpus (and any
    // `!{IO}` annotation) is untouched and a reified-handler body is never wrapped
    // in a world handler it cannot fuse through. This gate must stay in lockstep
    // with the desugarer and elaborator, which key output routing on the same two
    // driver families.
    if prog.fns.iter().any(|f| {
        names::REPLAY_DRIVERS.contains(&f.name.as_str())
            || names::INCR_REPLAY_DRIVERS.contains(&f.name.as_str())
    }) {
        for &n in OUTPUT_BUILTINS {
            env.insert(
                Sym::from(n),
                parse_sig(n, "forall a. (a) -> Unit ! {Output}")?.0,
            );
        }
    }
    // `Array(a)` is a built-in 1-parameter type: a heap cell with no surface
    // constructors, manipulated only through the `array_*` builtins.
    data.insert(
        ARRAY.to_string(),
        DataInfo {
            wired: Some(WiredType::Indexed(Indexable::Array)),
            evidence: Evidence::conservative(1),
            params: vec![TypeParameter {
                name: "a".to_string(),
                kind: Kind::Type,
            }],
            ctors: vec![],
            repr: NominalRepr::BoxedCell,
        },
    );
    // `Buf` is a built-in 0-parameter type: an unboxed byte buffer (a heap cell
    // with a raw-u8 payload, `runtime/prism_buffer.c`) with no surface
    // constructors, manipulated only through the `buf_*` builtins. It is the
    // storage under the stdlib `Bytes` type.
    data.insert(
        BUF.to_string(),
        DataInfo {
            wired: None,
            evidence: Evidence::conservative(0),
            params: vec![],
            ctors: vec![],
            repr: NominalRepr::BoxedCell,
        },
    );
    // `FloatBuf` is a built-in 0-parameter type: an unboxed buffer of raw f64
    // words (`runtime/prism_tbuf.c`) with no surface constructors, manipulated
    // only through the `tbuf_*` builtins. It is the flat storage under the stdlib
    // tensor library.
    data.insert(
        FLOAT_BUF.to_string(),
        DataInfo {
            wired: Some(WiredType::Indexed(Indexable::FloatBuf)),
            evidence: Evidence::conservative(0),
            params: vec![],
            ctors: vec![],
            repr: NominalRepr::BoxedCell,
        },
    );
    // `IntBuf` is its i64-element sibling: the same raw-word storage cell,
    // manipulated through the `ibuf_*` builtins with `I64` elements.
    data.insert(
        INT_BUF.to_string(),
        DataInfo {
            wired: Some(WiredType::Indexed(Indexable::IntBuf)),
            evidence: Evidence::conservative(0),
            params: vec![],
            ctors: vec![],
            repr: NominalRepr::BoxedCell,
        },
    );
    // The 128-bit SIMD vector types (two 64-bit or four 32-bit lanes): opaque
    // 0-parameter built-ins with no surface constructors, produced and consumed
    // only through the `simd_*` builtins.
    for name in [
        crate::types::F64X2,
        crate::types::I64X2,
        crate::types::F32X4,
        crate::types::I32X4,
    ] {
        data.insert(
            name.to_string(),
            DataInfo {
                wired: None,
                evidence: Evidence::conservative(0),
                params: vec![],
                ctors: vec![],
                repr: NominalRepr::Vec128,
            },
        );
    }
    // The ambient datatypes (the prelude and imported interfaces of a modular
    // check) take part in field saturation too: a field spelled `Map(k, v)`
    // must find `Map`'s arity here, or it keeps arity 2 while every `Map` value
    // carries 3 and the two never unify. A built-in or local name keeps its own.
    for (name, info) in ambient {
        data.entry(name.clone()).or_insert_with(|| info.clone());
    }
    // Register every declared type's header (params and kinds) before any field
    // is converted, so the field-type saturation below sees the full arity of
    // every constructor it references, including forward and mutual references.
    for dd in &prog.types {
        let kinds = normalize_kinds(&dd.params, &dd.param_kinds);
        data.insert(
            dd.name.clone(),
            DataInfo {
                wired: prog
                    .standard_types
                    .contains(&dd.name)
                    .then(|| WiredType::standard(&dd.name))
                    .flatten(),
                evidence: Evidence::conservative(dd.params.len()),
                params: dd
                    .params
                    .iter()
                    .cloned()
                    .zip(kinds)
                    .map(|(name, kind)| TypeParameter { name, kind })
                    .collect(),
                ctors: dd.ctors.iter().map(|c| c.name.clone()).collect(),
                repr: if dd.newtype {
                    NominalRepr::Transparent
                } else {
                    NominalRepr::BoxedCell
                },
            },
        );
    }
    // Build each constructor's scheme against the now-complete `data`.
    for dd in &prog.types {
        let kinds = normalize_kinds(&dd.params, &dd.param_kinds);
        // The `Row`-kinded parameters of this declaration; a field row that
        // names one of them refers to that row variable rather than an effect.
        let row_params: BTreeSet<Sym> = dd
            .params
            .iter()
            .zip(&kinds)
            .filter(|(_, k)| k.is_row())
            .map(|(p, _)| Sym::from(p))
            .collect();
        // The applied head `Cmd(a, e)`: a `Row`-kinded parameter rides in the
        // spine as `Type::Row(Var(..))`, matching how fields refer to it.
        let head_args: Vec<Type> = dd
            .params
            .iter()
            .zip(&kinds)
            .map(|(p, k)| match k {
                Kind::Row | Kind::Shape => Type::Row(EffRow::Var(Sym::from(p))),
                _ => Type::Var(Sym::from(p)),
            })
            .collect();
        for (tag, c) in dd.ctors.iter().enumerate() {
            // Saturate an under-applied phantom parameter: writing `Map(k, v)`
            // for the arity-3 `Map(k, v, ord)` pins the omitted brand to the
            // concrete `Canonical` default (a field's brand cannot be a parameter
            // of the enclosing type). Without it a `Map`-backed field carried
            // arity 2 while every `Map` value carried arity 3, and the two never
            // unified.
            let args: Vec<Type> = c
                .args
                .iter()
                .map(|t| saturate_field(convert_data_rp(t, &row_params), &data))
                .collect();
            let mut field_rows = BTreeSet::new();
            for arg in &args {
                arg.free_row_vars(&mut field_rows);
            }
            if let Some(row) = field_rows.difference(&row_params).next() {
                return Err(ErrKind::UnknownEffect {
                    name: row.to_string(),
                }
                .at(dd.span)
                .with_help(format!(
                    "declare `{row} : Row` as a parameter of `{}`",
                    dd.name
                )));
            }
            let fields: Vec<Sym> = c
                .fields
                .as_ref()
                .map_or_default(|fs| fs.iter().map(|(n, _)| Sym::from(n)).collect());
            ctors.insert(
                c.name.clone(),
                CtorInfo {
                    type_name: Sym::from(&dd.name),
                    params: dd.params.iter().map(Sym::from).collect(),
                    param_kinds: kinds.clone(),
                    args: args.clone(),
                    tag,
                    fields,
                },
            );
            let result = Type::Con(Sym::from(&dd.name), head_args.clone());
            let body = if args.is_empty() {
                result
            } else {
                Type::fun(args, result)
            };
            env.insert(Sym::from(&c.name), wrap_scheme(&dd.params, &kinds, body));
        }
    }
    let (decls, groups) = declaration_groups(prog);
    let props = Properties::solve(
        &prog.opaques,
        &decls,
        &groups,
        ambient
            .iter()
            .map(|(n, d)| (n.as_str(), d.param_names(), &d.evidence)),
    );
    let mut signs: Variances = ambient
        .iter()
        .map(|(n, d)| (Sym::from(n), d.evidence.variance.clone()))
        .collect();
    for d in &decls {
        if requests_portability(d) && !props.certifies(&d.name) {
            return Err(ErrKind::NotDerivable {
                class: PORTABLE_DERIVE.to_string(),
                ty: d.name.clone(),
            }
            .at(d.span)
            .with_help(
                "all stored fields must support portable capture and suspension encoding"
                    .to_owned(),
            ));
        }
        signs.insert(Sym::from(&d.name), vec![Variance::Unused; d.params.len()]);
    }
    for group in groups {
        stabilize((), |()| {
            let mut changed = false;
            for &i in &group {
                let d = decls[i];
                let name = Sym::from(&d.name);
                for (j, p) in data[&d.name].params.iter().enumerate() {
                    let fields = d.ctors.iter().flat_map(|c| &ctors[&c.name].args);
                    let v = occurrences(fields, Sym::from(&p.name), &p.kind, &signs);
                    let slot = &mut signs.get_mut(&name).expect("declared type")[j];
                    let next = slot.join(v);
                    changed |= *slot != next;
                    *slot = next;
                }
            }
            changed
        });
        for i in group {
            let name = &decls[i].name;
            let vs = signs.get_mut(&Sym::from(name)).expect("declared type");
            for v in &mut *vs {
                if *v == Variance::Unused {
                    *v = Variance::Invariant;
                }
            }
            data.get_mut(name).expect("declared type").evidence = props.evidence(name, vs.clone());
        }
    }
    let mut eff_ops: BTreeMap<String, EffOpInfo> = BTreeMap::new();
    for eff_decl in &prog.effects {
        for op in &eff_decl.ops {
            // Two effects reaching one operation name are rejected by the surface
            // pass that runs before any of this, on every entry path. Repeating
            // the verdict here means the table can never be built by silently
            // dropping one of the two signatures: an inserted duplicate would
            // decide which effect a perform means by declaration order.
            if let Some(prev) = eff_ops.get(&op.name) {
                return Err(ErrKind::DuplicateEffectOp {
                    op: names::bare_name(&op.name).to_string(),
                    first: prev.effect_name.to_string(),
                    second: eff_decl.name.clone(),
                }
                .at(eff_decl.span));
            }
            let params: Vec<Type> = op.params.iter().map(convert_data).collect();
            let ret = convert_data(&op.ret);
            eff_ops.insert(
                op.name.clone(),
                EffOpInfo {
                    effect_name: Sym::from(&eff_decl.name),
                    eff_params: eff_decl.params.iter().map(Sym::from).collect(),
                    params: params.clone(),
                    ret: ret.clone(),
                    grade: op.grade,
                },
            );
            // Every variable the operation's signature mentions is the
            // operation's own, and the scheme has to bind it: a variable in a
            // parameter is chosen by the caller at each perform site, and one in
            // the return type but in no parameter is instantiated fresh there
            // (desugar restricts such ops to never arms). A variable left free here
            // joins the *environment's* free variables, which generalization
            // anchors on, so an unrelated declaration that happens to spell a
            // signature variable the same way is refused as an ambiguous
            // constraint.
            let mut pv = BTreeSet::new();
            for p in &params {
                collect_type_vars(p, &mut pv);
            }
            let mut rv = BTreeSet::new();
            collect_type_vars(&ret, &mut rv);
            let mut poly: Vec<Sym> = eff_decl.params.iter().map(Sym::from).collect();
            let mut bound: BTreeSet<Sym> = poly.iter().copied().collect();
            for v in pv.iter().chain(rv.iter()).copied() {
                if bound.insert(v) {
                    poly.push(v);
                }
            }
            env.insert(
                Sym::from(&op.name),
                wrap_forall(&poly, Type::fun(params, ret)),
            );
        }
    }
    Ok((data, ctors, eff_ops, env))
}

// `var` state markers were lowered straight to existentials `Exist(0..)` by
// `convert_data`, so every read, write, handler, and initial value of one var
// already shares its existential. Return the high-water mark to reserve a pinned
// context slot for each; unused slots in any gap are harmless.
pub(super) fn seed_var_states(eff_ops: &BTreeMap<String, EffOpInfo>) -> u32 {
    let mut hi = None;
    for info in eff_ops.values() {
        for t in info.params.iter().chain(std::iter::once(&info.ret)) {
            max_state_ex(t, &mut hi);
        }
    }
    hi.map_or(0, |m| m + 1)
}

// Raise `hi` to the largest existential id reachable in `t`. This rides the
// canonical `Type::free_exist` traversal rather than re-walking the structure,
// so the descended variant set (App, Row, Coeffect, and function effect rows
// included) can never drift from the collector every other pass shares. State
// markers currently sit at leaf positions both walks reach, so the folded
// high-water mark is unchanged; the shared descent only removes the latent gap.
fn max_state_ex(t: &Type, hi: &mut Option<u32>) {
    let mut exists = BTreeSet::new();
    t.free_exist(&mut exists);
    if let Some(&top) = exists.iter().next_back() {
        *hi = Some(hi.map_or(top, |m: u32| m.max(top)));
    }
}

#[cfg(test)]
mod tests {
    #[cfg(feature = "native")]
    use crate::core::builtins::{AbiArg, AbiResult, Builtin};
    use crate::sym::Sym;
    use crate::types::ty::{EffRow, Label, Type};
    #[cfg(feature = "native")]
    use crate::types::{layout_of_type, RcBehavior, Repr, ZeroPossibility};

    // The tagged-word protocol behind `AbiArg::Immediate` and
    // `AbiResult::RetagImmediate`: the layout authority plans a non-pointer
    // word whose payload lives above the tag bit, so the emitter may untag an
    // argument with a shift and retag a bare-integer result. Bool and Char are
    // immediate outright; Int qualifies through its tagged-word plan.
    #[cfg(feature = "native")]
    fn tagged_word_protocol(ty: &Type) -> bool {
        let layout = layout_of_type(ty);
        matches!(
            (layout.local(), layout.zero(), layout.rc()),
            (Repr::Immediate, ZeroPossibility::Never, RcBehavior::Trivial)
                | (
                    Repr::NonNullValue,
                    ZeroPossibility::Never,
                    RcBehavior::RuntimeWord
                )
        )
    }

    // A convention table row and a signature table row describe the same call,
    // so the two must agree: an argument the ABI untags must be declared with
    // a tagged-word type, an argument it unboxes must be declared as one of
    // the one-word payload cells (`AbiArg::BoxedFloat` is named for its first
    // user but unboxes any such cell), and a retagged result must be declared
    // tagged-word. A red run here is representation drift between the tables;
    // fixing it changes emitted calls, so it belongs under the full gate,
    // never behind a loosened assertion.
    #[cfg(feature = "native")]
    #[test]
    fn builtin_abi_agrees_with_declared_signatures() {
        for builtin in Builtin::ALL {
            let Some(sig) = builtin.signature() else {
                continue;
            };
            let name = builtin.name();
            let (ty, _) = super::parse_sig(name, sig).expect("builtin signature parses");
            let mut ty = &ty;
            while let Type::Forall(_, inner) | Type::RowForall(_, inner) = ty {
                ty = inner;
            }
            let Type::Fun(params, _, result) = ty else {
                panic!("builtin {name} signature is not a function type");
            };
            let abi = builtin.abi();
            assert!(
                abi.args_within(params.len()),
                "builtin {name} tags an argument its signature does not declare"
            );
            for (index, param) in params.iter().enumerate() {
                match abi.arg(index) {
                    AbiArg::Immediate => assert!(
                        tagged_word_protocol(param),
                        "builtin {name} untags argument {index}, but its declared type \
                         {} is not a tagged word",
                        param.show()
                    ),
                    AbiArg::BoxedFloat => {
                        assert!(
                            matches!(param, Type::Float | Type::I64 | Type::U64),
                            "builtin {name} unboxes argument {index}, but its declared \
                             type {} is not a one-word payload cell",
                            param.show()
                        );
                        let layout = layout_of_type(param);
                        assert_eq!(layout.local(), &Repr::NonNullValue);
                        assert_eq!(layout.rc(), RcBehavior::Managed);
                    }
                    AbiArg::Raw => {}
                }
            }
            if abi.result() == AbiResult::RetagImmediate {
                assert!(
                    tagged_word_protocol(result),
                    "builtin {name} retags its result, but its declared result type \
                     {} is not a tagged word",
                    result.show()
                );
            }
        }
    }

    #[test]
    fn builtin_signatures_parse() {
        for (name, sig) in super::builtin_sigs() {
            let (_, effs) = super::parse_sig(name, sig).expect("builtin signature parses");
            // Each effecting builtin's row is written twice, in the registry and
            // here, so a silent change to either side is caught. The socket and
            // mobility boundaries (`prim_net_*`, `prim_kont_*`) reach the host
            // OS, so they carry the same row as the file and process prims.
            let want: &[&str] = match name {
                "print"
                | "println"
                | "prim_print"
                | "prim_println"
                | "prim_read_int"
                | "prim_read_line"
                | "prim_rand"
                | "srand"
                | "system"
                | "eprint"
                | "prim_getenv"
                | "prim_read_file"
                | "prim_read_bytes"
                | "prim_write_bytes"
                | "write_file"
                | "prim_file_exists"
                | "append_file"
                | "remove_file"
                | "prim_store_get"
                | "prim_store_put"
                | "prim_store_has"
                | "prim_args_count"
                | "prim_arg"
                | "prim_wall_now"
                | "prim_mono_now"
                | "prim_entropy"
                | "probe_enabled"
                | "prim_net_listen"
                | "prim_net_accept"
                | "prim_net_connect"
                | "prim_net_recv"
                | "prim_net_send"
                | "prim_net_close"
                | "prim_net_local_addr"
                | "prim_net_poll"
                | "prim_net_peer_addr"
                | "prim_kont_encode"
                | "prim_kont_resume"
                | "prim_proc_collect"
                | "prim_proc_pipeline"
                | "prim_fs_call" => &["IO"],
                "error" | "fatal" => &["Exn"],
                _ => &[],
            };
            assert_eq!(effs, want, "builtin {name} effect row drifted");
        }
    }

    #[test]
    fn checked_signatures_parse_qualified_effect_labels() {
        let (ty, effects) =
            super::parse_sig("package-effect", "(String) -> Unit ! {Spectra.DeckBuilder}")
                .expect("qualified package effect parses");
        assert_eq!(effects, ["Spectra.DeckBuilder"]);
        assert!(matches!(ty, crate::types::Type::Fun(_, _, _)));
    }

    #[test]
    fn forall_prefix_squashes() {
        let multi = super::parse_sig("t", "forall a b c. (a, b) -> c")
            .expect("signature parses")
            .0;
        assert_eq!(multi.show(), "forall a b c. (a, b) -> c");
        let nested = super::parse_sig("t", "forall a. forall b. (a, b) -> a")
            .expect("signature parses")
            .0;
        assert_eq!(nested.show(), "forall a b. (a, b) -> a");
    }

    #[test]
    fn max_state_existential_descends_apps_and_effect_arguments() {
        let nested = Type::Fun(
            vec![Type::Exist(3)],
            EffRow::Extend(
                Label {
                    name: Sym::new("State"),
                    args: vec![Type::App(
                        Box::new(Type::Exist(7)),
                        Box::new(Type::Exist(13)),
                    )],
                },
                Box::new(EffRow::Empty),
            ),
            Box::new(Type::Exist(5)),
        );
        let mut hi = None;

        super::max_state_ex(&nested, &mut hi);

        assert_eq!(hi, Some(13));
    }
}
