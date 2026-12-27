// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

use prism_common::worklist::{Descend, Stack, Stk};
use std::collections::{BTreeMap, BTreeSet};
use std::{mem, slice};

use marginalia::Span;

use super::env::{collect_type_vars, demand_var_kinds};
use super::DataInfo;
use super::{
    ConstrainedScheme, EffectOperationUses, Entry, Env, FieldRef, HandlerFrame, HoleSite, IndexOp,
    OperationUses, RowScope, Tc, Wanted,
};
use crate::core::builtins::OUTPUT_BUILTINS;
use crate::error::{suggest, ErrKind, TypeError};
use crate::hir::HandlerResidual;
use crate::kw;
use crate::names;
use crate::sym::Sym;
use crate::syntax::ast::{self, Core, Expr, Grade, HandlerArm, HandlerMode, NodeId, S};
use crate::syntax::desugar::referenced_names;
use crate::types::ty::{EffRow, Kind, Label, Type, LIST, NUM_CLASS, SHOW_CLASS};
use crate::types::EffOpInfo;
use crate::wired::{Indexable, WiredType, MAX_GRID_AXIS};

mod branches;
mod checking;
mod decl;
mod defaulting;
mod diagnostics;
mod numeric;
mod paths;
mod records;
mod rule;
mod synthesis;

use rule::{Mode, Rule, RuleIn};

// Whether two schemes are the same reference up to the outermost function type's
// latent effect row. A constrained sibling in a recursion group is exposed with
// the group's shared row existential on its arrow (so its effects propagate to a
// caller, the SCC effect-witness fix), while its registered `constrained` scheme
// carries the pre-group row; they are still the same polymorphic reference. The
// dictionary-instantiation trigger must see through that one row difference, or
// a mutually-recursive constrained call records no dictionary evidence and
// elaboration hits `no dict record`. Only the top arrow's row is neutralised; a
// monomorphic or instantiated use still differs structurally and is unaffected.
fn same_modulo_latent_row(a: &Type, b: &Type) -> bool {
    let (mut a, mut b) = (a, b);
    loop {
        match (a, b) {
            (Type::Forall(x, p), Type::Forall(y, q))
            | (Type::RowForall(x, p), Type::RowForall(y, q))
                if x == y =>
            {
                a = p;
                b = q;
            }
            (Type::Fun(ps, _, r), Type::Fun(qs, _, s)) => return ps == qs && r == s,
            _ => return a == b,
        }
    }
}

// Whether an expression is a syntactic value: a form whose elaboration can be
// duplicated at each use site without duplicating an effect, a computation, or
// an observable identity. Lambdas, literals, and variables qualify, an
// annotation is transparent, and an aggregate qualifies when every element
// does. This is the admission rule for both halves of local generalization:
// only a value generalizes over types, and only a value may be expanded per use
// by elaboration.
fn is_syntactic_value(e: &Expr<Core>) -> bool {
    let mut pending = vec![e];
    while let Some(e) = pending.pop() {
        match e {
            Expr::Int(_)
            | Expr::Float(_)
            | Expr::Char(_)
            | Expr::Bool(_)
            | Expr::Unit
            | Expr::Str(_)
            | Expr::Var(_)
            | Expr::Lam(_, _) => {}
            Expr::Ann(inner, _) => pending.push(&inner.node),
            Expr::Tuple(elems) | Expr::UnboxedTuple(elems) | Expr::List(elems) => {
                pending.extend(elems.iter().map(|elem| &elem.node));
            }
            _ => return false,
        }
    }
    true
}

// The number of type quantifiers in a scheme's prenex prefix. Row quantifiers
// are peeled through but not counted: every local lambda is row-generalized, so
// a row binder says nothing about whether use sites can disagree on a type.
fn type_quantifiers(ty: &Type) -> usize {
    let mut ty = ty;
    let mut n = 0;
    loop {
        match ty {
            Type::Forall(_, body) => {
                n += 1;
                ty = body;
            }
            Type::RowForall(_, body) => ty = body,
            _ => return n,
        }
    }
}

// Push every name `p` binds, in support of `open_vars`' scope tracking. The
// traversal is `Pattern::each_child`, so a new pattern variant cannot silently
// hide a binder.
fn pattern_binders(p: &S<ast::Pattern>, bound: &mut Vec<String>) {
    for node in ast::Pattern::walk(p) {
        if let ast::Pattern::Var(x) = &node.node {
            bound.push(x.clone());
        }
    }
}

// Collect the free term variables of `e`: every `Var` not bound by a binder
// within `e` itself. Binder forms are handled here; every other form recurses
// through `Expr::each_child`, so a future variant is walked with no binders
// tracked, which can only over-report a variable as free (the safe direction
// for `generalize_let`'s admission decision).
fn open_vars(e: &S<Expr<Core>>, bound: &mut Vec<String>, out: &mut BTreeSet<String>) {
    Stack::new()
        .enter(|stk| open_vars_step(stk, e, bound, out))
        .finish();
}
async fn open_vars_step(
    stk: &mut Stk,
    e: &S<Expr<Core>>,
    bound: &mut Vec<String>,
    out: &mut BTreeSet<String>,
) {
    match &e.node {
        Expr::Var(x) => {
            if !bound.iter().any(|b| b == x) {
                out.insert(x.clone());
            }
        }
        Expr::Let(x, v, b) => {
            stk.descend(|stk| open_vars_step(stk, v, bound, out)).await;
            bound.push(x.clone());
            stk.descend(|stk| open_vars_step(stk, b, bound, out)).await;
            bound.pop();
        }
        Expr::Lam(ps, body) => {
            let depth = bound.len();
            bound.extend(ps.iter().map(|p| p.name.clone()));
            stk.descend(|stk| open_vars_step(stk, body, bound, out))
                .await;
            bound.truncate(depth);
        }
        Expr::Match(scrut, arms) => {
            stk.descend(|stk| open_vars_step(stk, scrut, bound, out))
                .await;
            for arm in arms {
                let depth = bound.len();
                pattern_binders(&arm.pat, bound);
                if let Some(g) = &arm.guard {
                    stk.descend(|stk| open_vars_step(stk, g, bound, out)).await;
                }
                stk.descend(|stk| open_vars_step(stk, &arm.body, bound, out))
                    .await;
                bound.truncate(depth);
            }
        }
        Expr::Handle(body, arms, _) => {
            stk.descend(|stk| open_vars_step(stk, body, bound, out))
                .await;
            for arm in arms {
                match arm {
                    HandlerArm::Return(x, arm_body) => {
                        bound.push(x.clone());
                        stk.descend(|stk| open_vars_step(stk, arm_body, bound, out))
                            .await;
                        bound.pop();
                    }
                    HandlerArm::Op(_, params, resume, arm_body) => {
                        let depth = bound.len();
                        bound.extend(params.iter().cloned());
                        bound.push(resume.clone());
                        stk.descend(|stk| open_vars_step(stk, arm_body, bound, out))
                            .await;
                        bound.truncate(depth);
                    }
                    HandlerArm::Finally(arm_body) => {
                        stk.descend(|stk| open_vars_step(stk, arm_body, bound, out))
                            .await;
                    }
                    #[expect(
                        clippy::uninhabited_references,
                        reason = "Never is uninhabited in Core; arm is unreachable"
                    )]
                    HandlerArm::Sugar(never) => match *never {},
                }
            }
        }
        other => {
            let mut children = Vec::new();
            other.each_child(&mut |child| children.push(child));
            for child in children {
                stk.descend(|stk| open_vars_step(stk, child, bound, out))
                    .await;
            }
        }
    }
}

// A value generalizes only when every free variable resolves to a top-level
// definition. Elaboration expands a generalized value at each use site, and a
// free reference to an enclosing local would be re-read in the use site's
// scope, where a legal (if warned) same-named binder between the `let` and the
// use would capture it; a top-level reference is immune because elaboration
// resolves it to the definition, never to a name in local scope.
fn locally_closed(value: &S<Expr<Core>>, env: &Env) -> bool {
    let mut free = BTreeSet::new();
    open_vars(value, &mut Vec::new(), &mut free);
    free.iter().all(|name| !env.binds_locally(&Sym::from(name)))
}

fn handler_label(name: Sym, scope: &[(Sym, Vec<Type>)]) -> Label {
    let args = scope
        .iter()
        .find(|(n, _)| *n == name)
        .map_or_else(Vec::new, |(_, args)| args.clone());
    Label { name, args }
}

impl Tc<'_> {
    // Generalize a local `let`'s bound type, and record whether elaboration must
    // expand the binding at each use rather than bind it once.
    //
    // Core's `Bind` carries no scheme, so a binder that reaches typed Core is
    // re-inferred there as a single monotype: a value used at two types would
    // make the two uses contradict each other. A type-polymorphic value is
    // marked here by the id of the bound expression, and elaboration
    // re-elaborates it at each use instead. Duplicating a value is
    // observationally free, which is why only a locally-closed value takes this
    // path; a computation, or a value referencing an enclosing local, stays
    // monomorphic in its type existentials.
    fn generalize_let(&mut self, env: &Env, value: &S<Expr<Core>>, ty: &Type) -> Type {
        if !is_syntactic_value(&value.node) || !locally_closed(value, env) {
            return self.generalize_local_mono(env, ty);
        }
        let scheme = self.generalize_local(env, ty);
        if type_quantifiers(&scheme) > 0 {
            self.module.generalized_lets.insert(value.id);
        }
        scheme
    }

    /// Check initializers in order, generalizing before extending the scope.
    /// Tooltip inference delimits an effect row at each node, so it must
    /// re-enter the regular judgment for each nested binding.
    async fn bind_lets<'e>(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        mut expr: &'e S<Expr<Core>>,
        mut nested: impl FnMut(NodeId),
    ) -> Result<(Env, &'e S<Expr<Core>>), TypeError> {
        let mut scope = env.clone();
        while let Expr::Let(name, value, rest) = &expr.node {
            let ty = self.synth_child(stk, &scope, value).await?;
            let scheme = self.generalize_let(&scope, value, &ty);
            scope.insert_local(Sym::from(name), scheme);
            expr = rest;
            if self.session.track_tooltips || !matches!(expr.node, Expr::Let(..)) {
                break;
            }
            nested(expr.id);
        }
        Ok((scope, expr))
    }

    // Record a syntactically direct operation. This is the only source of a
    // singleton operation summary; all calls through a type/signature row are
    // expanded conservatively by `note_opaque_row` below.
    fn note_operation(&mut self, effect: Sym, operation: Sym) {
        self.expr.operation_uses.insert(effect, operation);
    }

    // A public effect row carries labels, not operation subsets. Treat each
    // concrete label as every operation declared by that effect, and preserve
    // any open tail as an explicit precision barrier.
    fn note_opaque_row(&mut self, row: &EffRow) {
        let row = self.apply_row(row);
        for label in row.labels() {
            self.expr.operation_uses.insert_all(label.name);
        }
        if !matches!(row.tail(), EffRow::Empty) {
            self.expr.operation_uses.open_row = true;
        }
    }

    // The exact summary recorded for a call to `name`, if `name` still denotes
    // the continuation binder that recorded one. The lookup goes through `Env`
    // because `Env` is what scopes a binding: the summary is keyed on the row
    // existential that only the continuation's own entry carries, so any inner
    // binding of the same name resolves to a different type, finds no summary,
    // and leaves the call on the conservative opaque-row path.
    fn precise_call(&self, env: &Env, name: &str) -> Option<OperationUses> {
        let Some(Type::Fun(_, EffRow::Exist(row), _)) = env.get(&Sym::from(name)) else {
            return None;
        };
        self.decl.precise_calls.get(row).cloned()
    }

    // After checking a direct thunk-taking operation, its free row has unified
    // with the ambient accumulator. Preserve every now-visible label except the
    // operation's own effect as opaque interface provenance; the own operation
    // keeps the singleton recorded at the call site.
    fn note_ambient_residual(&mut self, own_effect: Sym) {
        let Some(tail) = self.expr.cur_row.as_ref().map(|scope| scope.tail) else {
            self.expr.operation_uses.open_row = true;
            return;
        };
        let row = self.apply_row(&EffRow::Exist(tail));
        for label in row.labels() {
            if label.name != own_effect {
                self.expr.operation_uses.insert_all(label.name);
            }
        }
        self.expr.operation_uses.open_row = true;
    }

    fn handled_operations(&self, arms: &[HandlerArm<Core>]) -> BTreeMap<Sym, BTreeSet<Sym>> {
        let mut handled = BTreeMap::<Sym, BTreeSet<Sym>>::new();
        for arm in arms {
            if let HandlerArm::Op(operation, ..) = arm {
                if let Some(info) = self.session.eff_ops.get(operation) {
                    handled
                        .entry(info.effect_name)
                        .or_default()
                        .insert(Sym::from(operation));
                }
            }
        }
        handled
    }

    /// The constructor a list literal builds when the expected type is the standard
    /// library's vector, as `(element position, dimension position, constructor)`, or
    /// `None` for any other type: naming `Data.Vec.Vec` here is a stepping stone.
    fn shape_indexed_ctor(&self, ty: &Type) -> Option<(usize, usize, Sym)> {
        let Type::Con(head, args) = ty else {
            return None;
        };
        if args.len() != 2 {
            return None;
        }
        // The declaration is known, so this is a sanity check rather than a way of
        // recognising `Vec`: one constructor, and the positions read from the kinds
        // rather than assumed, so a re-declaration retires the form rather than
        // misreading it.
        let info = self.session.data.get(head.as_str())?;
        if info.wired != Some(WiredType::Vector) || info.ctors.len() != 1 {
            return None;
        }
        let kinds = info.param_kinds();
        let elem_i = kinds.iter().position(|k| *k == Kind::Type)?;
        let nat_i = kinds.iter().position(|k| *k == Kind::Nat)?;
        Some((elem_i, nat_i, Sym::from(info.ctors[0].as_str())))
    }

    async fn check_in_row(
        &mut self,
        stk: &mut Stk,
        scope: RowScope,
        env: &Env,
        body: &S<Expr<Core>>,
        ty: &Type,
    ) -> Result<(), TypeError> {
        let saved = self.expr.cur_row.replace(scope);
        let result = self.check_child(stk, env, body, ty).await;
        self.expr.cur_row = saved;
        result
    }

    fn check(&mut self, env: &Env, e: &S<Expr<Core>>, ty: &Type) -> Result<(), TypeError> {
        Stack::new()
            .enter(|stk| self.check_child(stk, env, e, ty))
            .finish()
    }

    async fn check_child(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        ty: &Type,
    ) -> Result<(), TypeError> {
        let mode = Mode::Check(ty);
        let at = RuleIn { env, expr: e, mode };
        stk.descend(|stk| self.apply_rule(stk, at))
            .await
            .map(|_| ())
    }

    // The type an explicit annotation on a lambda parameter denotes, if it has
    // one. A written annotation is the author's word about the binding and is
    // honoured in both directions: inferring, it replaces the fresh existential
    // the parameter would otherwise get; checking, it is what the body sees,
    // with the expected domain held to it. The conversion is exactly the one a
    // mid-body ascription uses, so a type variable named here is local to the
    // annotation and does not capture an enclosing signature's rigid variable,
    // matching what `(e : T)` already does.
    fn param_annot(&mut self, p: &ast::Param<Core>, span: Span) -> Result<Option<Type>, TypeError> {
        p.ty.as_ref().map(|ann| self.annot(ann, span)).transpose()
    }

    // The type one standalone annotation denotes, once its rows and the kinds
    // of its variables are known to be well formed.
    pub(super) fn annot(&mut self, ann: &ast::Ty, span: Span) -> Result<Type, TypeError> {
        self.check_annot_rows(ann, span)?;
        let mut var_kinds = BTreeMap::new();
        demand_var_kinds(ann, self.session.data, &mut var_kinds, span)?;
        Ok(self.convert_annot_fresh(ann))
    }

    // `got <: want`, where a failure that names no types of its own is
    // reported as a mismatch between the two at `span`.
    fn subtype_at(&mut self, got: &Type, want: &Type, span: Span) -> Result<(), TypeError> {
        self.subtype(got, want).map_err(|e| {
            e.or(TypeError::TypeMismatch {
                span,
                expected: want.show(),
                found: got.show(),
            })
        })
    }

    async fn check_node(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        ty: &Type,
    ) -> Result<Rule, TypeError> {
        let span = e.span;
        if let (Expr::Int(lit), Type::Con(head, args)) = (&e.node, ty) {
            if let (ast::Suffix::None, [dim], Some(info)) = (
                lit.suffix,
                args.as_slice(),
                self.session.data.get(head.as_str()),
            ) {
                if info.wired == Some(WiredType::Dimension) {
                    if let ([ctor], Some(n)) = (
                        info.ctors.as_slice(),
                        u64::try_from(lit.value.clone())
                            .ok()
                            .filter(|n| *n <= MAX_GRID_AXIS),
                    ) {
                        let ctor = Sym::from(ctor.as_str());
                        self.subtype_at(&Type::Nat(n), dim, span)?;
                        self.module.shape_indexed.insert(e.id, ctor);
                        return Ok(Rule::Int);
                    }
                }
            }
        }
        if let (Expr::List(elems), Type::Con(_, args), Some(shape)) =
            (&e.node, ty, self.shape_indexed_ctor(ty))
        {
            return self
                .check_indexed_list(stk, env, e, elems, args, shape)
                .await;
        }
        // A bare integer literal or the negation of one: the forms that take
        // their numeric lane from the expected type.
        let operand = if let Expr::Neg(inner) = &e.node {
            inner
        } else {
            e
        };
        let bare = Self::bare_int_lit(operand).is_some();
        match (&e.node, ty) {
            (Expr::Hole(name), _) => {
                self.check_hole(env, e, name, ty);
                Ok(Rule::Hole)
            }
            (_, Type::Forall(n, b)) => self.check_forall(stk, env, e, n, b).await,
            (_, Type::RowForall(n, b)) => self.check_row_forall(stk, env, e, n, b).await,
            (Expr::Lam(ps, body), Type::Fun(doms, eff, ret)) if ps.len() == doms.len() => {
                self.check_lam(stk, env, ps, body, doms, eff, ret, span)
                    .await
            }
            (Expr::If(c, t, e2), _) => self
                .branches(stk, env, c, t, e2, Some(ty))
                .await
                .map(|_| Rule::If),
            (Expr::Let(..), _) => self.check_let(stk, env, e, ty).await,
            (Expr::Match(s, arms), _) => self.check_match(stk, env, s, arms, ty, span).await,
            (Expr::Tuple(elems), Type::Tuple(tys)) if elems.len() == tys.len() => {
                self.check_tuple(stk, env, elems, tys).await
            }
            (Expr::List(elems), Type::Con(head, args))
                if head.as_str() == LIST && args.len() == 1 =>
            {
                self.check_list(stk, env, elems, args).await
            }
            (Expr::Int(lit), Type::I64 | Type::U64) if lit.suffix == ast::Suffix::None => {
                self.check_int(e, lit, ty)
            }
            (Expr::Int(_) | Expr::Neg(_), Type::Float) if bare => {
                self.check_float_lit(e, ty);
                Ok(Rule::synth(&e.node))
            }
            (Expr::Int(_) | Expr::Neg(_), Type::Var(v)) if bare && self.num_var_in_scope(*v) => {
                self.check_num_lit(e, ty);
                Ok(Rule::synth(&e.node))
            }
            (Expr::Neg(inner), Type::I64 | Type::U64) if Self::bare_int_lit(inner).is_some() => {
                self.check_neg_lit(e, inner, ty)
            }
            _ => self.check_sub(stk, env, e, ty).await,
        }
    }

    pub(super) fn synth(&mut self, env: &Env, e: &S<Expr<Core>>) -> Result<Type, TypeError> {
        Stack::new()
            .enter(|stk| self.synth_child(stk, env, e))
            .finish()
    }

    async fn synth_child(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
    ) -> Result<Type, TypeError> {
        let mode = Mode::Synth(None);
        let at = RuleIn { env, expr: e, mode };
        Ok(stk
            .descend(|stk| self.apply_rule(stk, at))
            .await?
            .ty
            .into_owned())
    }

    // Delimit one node's evaluation effects into a fresh row, then fold that
    // exact row back into its parent. Lambdas and handlers already delimit rows
    // inside inference, so this observes their real semantics instead of trying
    // to reconstruct effects from syntax after checking. The path is enabled
    // only for `dump typespans`/docs analysis.
    async fn with_tooltip_row<T>(
        &mut self,
        id: NodeId,
        span: Span,
        f: impl AsyncFnOnce(&mut Self) -> Result<T, TypeError>,
    ) -> Result<T, TypeError> {
        if !self.session.track_tooltips {
            return f(self).await;
        }
        let (row, saved) = self.start_tooltip();
        match f(self).await {
            Ok(value) => {
                self.end_tooltip(id, span, row, saved)?;
                Ok(value)
            }
            Err(error) => {
                self.expr.cur_row = saved;
                Err(error)
            }
        }
    }

    fn start_tooltip(&mut self) -> (u32, Option<RowScope>) {
        let row = self.push_ex_row();
        let expected = self
            .expr
            .cur_row
            .as_ref()
            .map_or(EffRow::Empty, |scope| scope.expected.clone());
        // A tooltip gathers public effects independently, but shares the
        // lexical handler scope. Dropping that scope would make collecting
        // diagnostics change the inferred rows of incoming callbacks.
        let prefix = self
            .expr
            .cur_row
            .iter()
            .flat_map(|s| &s.prefix)
            .filter(|label| names::parse_scoped_escape(label.name.as_str()).is_some())
            .cloned()
            .collect();
        let saved = self.expr.cur_row.replace(RowScope {
            tail: row,
            prefix,
            expected,
            outer: self.enclosing_tails(),
        });
        (row, saved)
    }

    fn end_tooltip(
        &mut self,
        id: NodeId,
        span: Span,
        row: u32,
        saved: Option<RowScope>,
    ) -> Result<(), TypeError> {
        let (reported, propagated) = self.tooltip_effect_rows(row);
        self.expr.cur_row = saved;
        self.decl.pending_tooltip_rows.push((id, reported));
        if !matches!(propagated, EffRow::Empty) {
            self.absorb_row(&propagated)
                .map_err(|error| error.at(span))?;
        }
        Ok(())
    }

    // Remove accumulator-only open tails while preserving a genuinely open
    // callee row as the canonical tooltip variable `e0`. This detaches the
    // child's report from its parent before sibling effects are accumulated.
    fn tooltip_effect_rows(&self, row: u32) -> (EffRow, EffRow) {
        if !self.decl.touched_tooltip_rows.contains(&row) {
            return (EffRow::Empty, EffRow::Empty);
        }
        let applied = self.apply_row(&EffRow::Exist(row));
        let labels = applied.labels().into_iter().cloned();
        let tail = match applied.tail() {
            EffRow::Empty => EffRow::Empty,
            EffRow::Exist(id) if self.decl.tooltip_row_scaffolds.contains(id) => EffRow::Empty,
            EffRow::Exist(_) | EffRow::Var(_) => EffRow::Var(Sym::from("e0")),
            EffRow::Extend(..) => unreachable!(),
        };
        (EffRow::canonical(labels, tail), applied)
    }

    // Run `f` under a delimited ambient effect row, restoring the previous row
    // afterwards (mirrors `with_self`). Any reading of the scoped row (e.g. to
    // collect inferred effects) must happen inside `f`, before the restore.
    fn with_row_scope<R>(&mut self, scope: RowScope, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.expr.cur_row.replace(scope);
        let r = f(self);
        self.expr.cur_row = saved;
        r
    }

    fn record_hole(&mut self, env: &Env, name: &str, span: Span, expected: Type) {
        let effects = self
            .expr
            .cur_row
            .as_ref()
            .map_or(EffRow::Empty, |scope| scope.expected.clone());
        self.decl.hole_sites.push(HoleSite {
            name: name.to_string(),
            span,
            expected,
            effects,
            env: env.clone(),
        });
    }

    // After inference has solved every existential, hold each `This(e)` to the
    // `OrNull` element rule on its now-zonked element type. A residual existential
    // means the element was never pinned to a concrete type, which is unsound (it
    // could later be `Unit`, the null word), so it is rejected with the same E-code
    // as a bad written annotation.
    pub(super) fn check_or_null_sites(&self) -> Result<(), TypeError> {
        for (span, elem) in &self.module.or_null_sites {
            let elem = self.apply(elem);
            let found = if matches!(elem, Type::Exist(_) | Type::Var(_)) {
                "an un-inferred element type (add an `OrNull(T)` annotation)".to_string()
            } else if self.or_null_element_ok(&elem) {
                continue;
            } else {
                format!("`{}`", elem.show())
            };
            return Err(ErrKind::OrNullBadElement { found }.at(*span));
        }
        Ok(())
    }

    // Apply a synthesized callee to its arguments, with the callee's own
    // operation uses when it is a name that has them.
    async fn synth_app(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        f: &S<Expr<Core>>,
        args: &[S<Expr<Core>>],
        span: Span,
        expected: Option<&Type>,
    ) -> Result<Type, TypeError> {
        let tf = self.synth_child(stk, env, f).await?;
        let tf = self.apply(&tf);
        let precise = match &f.node {
            Expr::Var(name) => self.precise_call(env, name),
            _ => None,
        };
        self.app_synth_with_uses(stk, env, &tf, args, span, precise.as_ref(), expected)
            .await
    }

    async fn synth_node(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        expected: Option<&Type>,
    ) -> Result<Type, TypeError> {
        let span = e.span;
        let id = e.id;
        match &e.node {
            Expr::Int(lit) => self.synth_int(e, lit),
            Expr::Float(_) => Ok(Type::Float),
            Expr::Char(_) => Ok(Type::Char),
            Expr::Str(_) => Ok(Type::Str),
            Expr::Bool(_) => Ok(Type::Bool),
            Expr::Unit => Ok(Type::Unit),
            Expr::Hole(name) => Ok(self.synth_hole(env, name, span)),
            Expr::Var(x) if x == kw::CTOR_NULL => Ok(self.synth_null(id)),
            // Bare `This` is only meaningful applied to its argument (handled in
            // the call path); a first-class use has no place to check the element.
            Expr::Var(x) if x == kw::CTOR_THIS => Err(ErrKind::UnboundVar {
                name: format!("{x} (write `This(e)`, applied to its argument)"),
            }
            .at(span)),
            Expr::Var(x) => self.synth_var(env, e, x),
            Expr::Inst(f, names) => self.synth_inst(env, f, names, id, span),
            Expr::Index(recv, key) => self.synth_index(stk, env, recv, key, span).await,
            Expr::IndexSet(recv, key, val) => {
                self.synth_index_set(stk, env, recv, key, val, span).await
            }
            Expr::Bin(op, a, b) => self.synth_bin(stk, env, *op, a, b, id, span).await,
            Expr::Neg(e2) => self.synth_neg(stk, env, e2, id, span).await,
            Expr::If(c, t, e2) => Ok(self
                .branches(stk, env, c, t, e2, None)
                .await?
                .expect("synthesized branch")),
            Expr::Let(..) => self.synth_let(stk, env, e).await,
            Expr::Lam(ps, body) => self.synth_lam(stk, env, ps, body, span).await,
            Expr::Call(f, args) => self.synth_call(stk, env, e, f, args, expected).await,
            Expr::Pipe(x, f) => {
                let args: &[S<Expr<Core>>] = slice::from_ref(x);
                self.synth_app(stk, env, f, args, span, expected).await
            }
            Expr::Match(s, arms) => self.synth_match(stk, env, s, arms, span).await,
            Expr::Tuple(elems) | Expr::UnboxedTuple(elems) => {
                self.synth_tuple(stk, env, e, elems).await
            }
            Expr::UnboxedRecord(fields) => self.synth_unboxed_record(stk, env, fields).await,
            Expr::UnboxedField(record, field) => {
                self.synth_unboxed_field(stk, env, record, field, id, span)
                    .await
            }
            Expr::List(elems) => self.synth_list(stk, env, elems).await,
            Expr::FieldAccess(record, field) => {
                self.synth_field_access(stk, env, record, field, id, span)
                    .await
            }
            Expr::RecordCreate(ctor_name, field_exprs) => {
                self.synth_record_create(stk, env, ctor_name, field_exprs, span)
                    .await
            }
            Expr::RecordUpdate(base_expr, ctor_name, field_exprs) => {
                self.synth_record_update(stk, env, base_expr, ctor_name, field_exprs, span)
                    .await
            }
            Expr::RecordUpdatePath(base, ups) => {
                self.update_path(stk, env, base, ups, id, span).await
            }
            Expr::Handle(body, arms, mode) => {
                self.synth_handle(stk, env, body, arms, *mode, id, span)
                    .await
            }
            Expr::Mask(eff, body) => self.synth_mask(stk, env, eff, body, span).await,
            Expr::Ann(inner, ann) => self.synth_ann(stk, env, inner, ann, span).await,
            // Sugar is unrepresentable in `Expr<Core>`; the empty match is
            // exhaustive without an ICE or error arm.
            #[expect(
                clippy::uninhabited_references,
                reason = "Never is uninhabited in Core; arm is unreachable"
            )]
            Expr::Sugar(never) | Expr::Marker(never) => match *never {},
        }
    }

    // Explicit instance selection `f(using d)`: `f` must be a constrained name and
    // the instance arguments must match its constraint count one-to-one.
    fn synth_inst(
        &mut self,
        env: &Env,
        f: &S<Expr<Core>>,
        names: &[String],
        id: NodeId,
        span: Span,
    ) -> Result<Type, TypeError> {
        let Expr::Var(x) = &f.node else {
            return Err(ErrKind::InstSelectNeedsName.at(span));
        };
        let t = env.get(&Sym::from(x)).cloned().ok_or_else(|| {
            ErrKind::UnboundVar { name: x.clone() }
                .at(f.span)
                .maybe_help(suggest::suggestion(
                    x,
                    env.keys().map(|k| names::bare_name(k.as_str())),
                ))
        })?;
        match self.module.constrained.get(&Sym::from(x)).cloned() {
            Some(ConstrainedScheme {
                scheme,
                constraints: cs,
            }) if t == scheme && !cs.is_empty() => {
                if names.len() != cs.len() {
                    return Err(ErrKind::ConstraintArgCountMismatch {
                        name: x.clone(),
                        expected: cs.len(),
                        got: names.len(),
                    }
                    .at(span));
                }
                Ok(self.instantiate_constrained(&scheme, &cs, id, span, Some(names)))
            }
            _ => Err(ErrKind::NoClassConstraints { name: x.clone() }.at(span)),
        }
    }

    // `{ base | field = v, .. }` over a known record constructor: the base checks
    // at the record type and each named field at its declared type.

    // A `handle e { .. }`: pick one instantiation per parametric effect handled,
    // check the body under that scope, then check each return/op clause against a
    // shared result existential.
    #[allow(clippy::too_many_arguments)] // The stack is an explicit continuation parameter.
    async fn synth_handle(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        body: &S<Expr<Core>>,
        arms: &[HandlerArm<Core>],
        mode: HandlerMode,
        id: NodeId,
        span: Span,
    ) -> Result<Type, TypeError> {
        // A handler binds each operation at most once, carries at most one
        // return clause, and each clause binds exactly the operation's declared
        // arity. Reject duplicates before the interpreter and compiler can
        // resolve the same operation to different arms.
        self.validate_handler_arms(arms, mode, span)?;
        if !self.module.handler_nodes.insert(id) {
            return Err(TypeError::InternalInvariant {
                msg: format!("handler node {} checked more than once", id.0),
            });
        }
        let outer_uses = mem::take(&mut self.expr.operation_uses);
        let mut scope = Vec::new();
        let mut seen = BTreeSet::new();
        for arm in arms {
            if let HandlerArm::Op(op_name, ..) = arm {
                if let Some(info) = self.session.eff_ops.get(op_name).cloned() {
                    if !info.eff_params.is_empty() && seen.insert(info.effect_name) {
                        let args: Vec<Type> = info
                            .eff_params
                            .iter()
                            .map(|_| Type::Exist(self.push_ex()))
                            .collect();
                        scope.push((info.effect_name, args));
                    }
                }
            }
        }
        let (body_ty, body_residual, body_row, held) = self
            .synth_handle_body(stk, env, body, &scope, arms, mode, span)
            .await?;
        let ret_ex = self.push_ex();
        // With no return clause the implicit arm is the identity, so the
        // handler's answer type is the handled body's type. Elaboration and
        // both runtimes already pass the body's value through unchanged
        // (`Comp::Handle` with no return body), so leaving the answer
        // existential unconstrained here would report a polymorphic scheme for
        // a value that is always the body's, and any concrete use of that
        // scheme fails at the elaboration boundary instead of here. Applied
        // before the clauses so each one checks against the settled answer.
        if !arms.iter().any(|arm| matches!(arm, HandlerArm::Return(..))) {
            let a = self.apply(&body_ty);
            let b = self.apply(&Type::Exist(ret_ex));
            self.subtype_at(&a, &b, span)?;
        }
        for arm in arms {
            match arm {
                HandlerArm::Return(x, arm_body) => {
                    let mut env2 = env.clone();
                    env2.insert_local(Sym::from(x), body_ty.clone());
                    self.check_child(stk, &env2, arm_body, &Type::Exist(ret_ex))
                        .await?;
                }
                // The cleanup clause runs after the handler has been left: it
                // sees no clause binder, answers unit, and whatever it performs
                // joins the handler's residual like any other clause. It may
                // not perform an operation that never resumes, since that
                // would abandon the cleanups still pending behind it.
                HandlerArm::Finally(arm_body) => {
                    let clause_uses = mem::take(&mut self.expr.operation_uses);
                    self.check_child(stk, env, arm_body, &Type::Unit).await?;
                    let cleanup_uses = mem::replace(&mut self.expr.operation_uses, clause_uses);
                    if let Some((op, effect)) = self.aborting_operation(&cleanup_uses) {
                        return Err(ErrKind::CleanupClauseAborts { op, effect }.at(arm_body.span));
                    }
                    self.expr.operation_uses.merge(cleanup_uses);
                }
                HandlerArm::Op(op_name, params, k_var, arm_body) => {
                    if let Some(info) = self.session.eff_ops.get(op_name).cloned() {
                        let eff_sym = info.effect_name;
                        let (mut op_params, mut op_ret) =
                            match scope.iter().find(|(n, _)| *n == eff_sym) {
                                Some((_, args)) => info.instantiate(args),
                                None => (info.params.clone(), info.ret),
                            };
                        // The operation's own signature variables are the
                        // *operation's*, not this clause's. Copied raw, the op's `a`
                        // is the same variable an enclosing function may happen to
                        // name `a`, so a clause can pass its own `y : a` where the
                        // operation's `a` is expected: it typechecks, and the value
                        // is then reified at the wrong type. Fresh rigid identities
                        // per clause make the clause treat them generically, which is
                        // what the fresh *existentials* below do for the op's row
                        // variables.
                        let mut skolems = Vec::new();
                        let mut types = Vec::new();
                        for v in Self::op_signature_vars(&op_params, &op_ret) {
                            let sk = Sym::fresh_named(v);
                            types.push((v, Type::Var(sk)));
                            self.decl.ctx.push(Entry::Uni(sk));
                            skolems.push(sk);
                        }
                        // Open the op's free row variables per handler clause, so a
                        // row-polymorphic argument (`fork`'s fiber thunk) does not
                        // pin the handler's answer row to a rigid variable.
                        self.open_op_rows(&mut op_params, &mut op_ret, &types);
                        let mut env2 = env.clone();
                        for (pname, pty) in params.iter().zip(op_params.iter()) {
                            env2.insert_local(Sym::from(pname), pty.clone());
                        }
                        // The continuation performs the handler body's residual
                        // effects when resumed. That residual is an open row
                        // variable (a fiber row `e` threaded into a `Cmd(a, e)`),
                        // so the continuation's own row must be a fresh existential
                        // that unifies with it: a hardcoded empty row would
                        // `unify_row(Empty, {e})` and solve the residual `e` to
                        // empty, severing the row variable the reified data type
                        // carries.
                        let k_row = self.push_ex_row();
                        // A held residual is what resuming performs, before
                        // whatever this handler's clauses add to it on the way.
                        if let Some(held) = &held {
                            self.unify_row(&EffRow::Exist(k_row), held)
                                .map_err(|e| e.at(span))?;
                        }
                        let k_ty =
                            Type::fun_eff(vec![op_ret], EffRow::Exist(k_row), Type::Exist(ret_ex));
                        env2.insert_local(Sym::from(k_var), k_ty);
                        // The summary is keyed on the freshly minted row, which
                        // is the binder's identity; the spelling is not, and a
                        // nested clause that reuses the name gets its own key.
                        self.decl.precise_calls.insert(k_row, body_residual.clone());
                        let checked = self
                            .check_child(stk, &env2, arm_body, &Type::Exist(ret_ex))
                            .await;
                        self.decl.precise_calls.remove(&k_row);
                        self.retire_unis(&skolems);
                        checked?;
                    } else {
                        return Err(ErrKind::UnknownEffectOp {
                            op: op_name.clone(),
                        }
                        .at(span)
                        .maybe_help(suggest::suggestion(
                            op_name,
                            self.session.eff_ops.keys().map(|k| names::bare_name(k)),
                        )));
                    }
                }
                #[expect(
                    clippy::uninhabited_references,
                    reason = "Never is uninhabited in Core; arm is unreachable"
                )]
                HandlerArm::Sugar(never) => match *never {},
            }
        }
        // The instantiation a clause binds is the one the handled action
        // performs. An action whose row was still open when the handler
        // discharged it has that row unified with the enclosing ambient, so the
        // label reads back only here, once everything this handler's scope
        // performs has landed in it. Unequated, a clause binds an element type
        // the action never sends it: `smap`'s clause took its mapping
        // function's argument type while its stream emitted another, and the
        // mismatch reached the runtime as a builtin arity fault.
        let performed = self.apply_row(&EffRow::Exist(body_row));
        for (effect, args) in &scope {
            let labels = performed.labels();
            let Some(label) = labels.iter().find(|l| l.name == *effect).copied() else {
                continue;
            };
            for (x, y) in label.args.iter().zip(args) {
                self.equate(x, y).map_err(|e| {
                    e.or(ErrKind::EffectInstMismatch {
                        actual: self.show_label(label),
                        expected: self.show_label(&Label {
                            name: *effect,
                            args: args.clone(),
                        }),
                    }
                    .at(span))
                })?;
            }
        }
        let residual = mem::take(&mut self.expr.operation_uses);
        let handled = self.handled_operations(arms);
        let forwarded_operations = body_residual
            .by_effect
            .iter()
            .filter(|(effect, _)| handled.contains_key(effect))
            .filter_map(|(_, uses)| match uses {
                EffectOperationUses::Known(operations) => Some(operations.iter()),
                EffectOperationUses::All => None,
            })
            .flatten()
            .copied()
            .collect();
        let forwarded_effects = body_residual
            .by_effect
            .iter()
            .filter_map(|(effect, uses)| {
                (handled.contains_key(effect) && matches!(uses, EffectOperationUses::All))
                    .then_some(*effect)
            })
            .collect();
        let fact = HandlerResidual::new(
            forwarded_operations,
            forwarded_effects,
            residual.operations(),
            residual.opaque_effects(),
            residual.open_row,
        );
        if self.module.handler_residuals.insert(id, fact).is_some() {
            return Err(TypeError::InternalInvariant {
                msg: format!("handler node {} produced duplicate residual facts", id.0),
            });
        }
        self.expr.operation_uses = outer_uses;
        self.expr.operation_uses.merge(residual);
        Ok(self.apply(&Type::Exist(ret_ex)))
    }

    // The first operation in `uses` that is declared to never resume, with
    // its effect. An effect recorded without an operation set stands for
    // every operation it declares.
    fn aborting_operation(&self, uses: &OperationUses) -> Option<(String, String)> {
        uses.by_effect.iter().find_map(|(effect, operations)| {
            let never = |(name, info): (&String, &EffOpInfo)| {
                (info.effect_name == *effect && info.grade == Grade::Never)
                    .then(|| (name.clone(), effect.to_string()))
            };
            match operations {
                EffectOperationUses::Known(operations) => operations.iter().find_map(|op| {
                    self.session
                        .eff_ops
                        .get_key_value(&op.to_string())
                        .and_then(never)
                }),
                EffectOperationUses::All => self.session.eff_ops.iter().find_map(never),
            }
        })
    }

    // Structural validity of a handler's clause list: operation uniqueness, at
    // most one `return` and one `finally` clause, and exact op arity. Unknown
    // operations are left for the main loop's pointed `UnknownEffectOp` error.
    fn validate_handler_arms(
        &self,
        arms: &[HandlerArm<Core>],
        mode: HandlerMode,
        handler_span: Span,
    ) -> Result<(), TypeError> {
        let mut seen_ops: BTreeMap<&str, Span> = BTreeMap::new();
        let mut return_span: Option<Span> = None;
        let mut finally_span: Option<Span> = None;
        for arm in arms {
            match arm {
                HandlerArm::Return(_, arm_body) => {
                    if let Some(first) = return_span {
                        return Err(ErrKind::DuplicateReturnArm
                            .at(arm_body.span)
                            .label(first, "first `return` clause here"));
                    }
                    return_span = Some(arm_body.span);
                }
                HandlerArm::Op(op_name, params, _, arm_body) => {
                    if let Some(first) = seen_ops.get(op_name.as_str()) {
                        return Err(ErrKind::DuplicateHandlerArm {
                            op: op_name.clone(),
                        }
                        .at(arm_body.span)
                        .label(*first, format!("first clause for `{op_name}` here")));
                    }
                    seen_ops.insert(op_name.as_str(), arm_body.span);
                    if let Some(info) = self.session.eff_ops.get(op_name) {
                        if params.len() != info.params.len() {
                            return Err(ErrKind::HandlerArmArity {
                                op: op_name.clone(),
                                declared: info.params.len(),
                                provided: params.len(),
                            }
                            .at(arm_body.span));
                        }
                    }
                }
                HandlerArm::Finally(arm_body) => {
                    if let Some(first) = finally_span {
                        return Err(ErrKind::DuplicateFinallyArm
                            .at(arm_body.span)
                            .label(first, "first `finally` clause here"));
                    }
                    finally_span = Some(arm_body.span);
                }
                #[expect(
                    clippy::uninhabited_references,
                    reason = "Never is uninhabited in Core; arm is unreachable"
                )]
                HandlerArm::Sugar(never) => match *never {},
            }
        }
        if mode == HandlerMode::Partial {
            return Ok(());
        }

        // An ordinary handler promises exhaustive coverage and may therefore
        // discharge every effect it names. The explicit `partial` form makes no
        // such promise; its omitted operations remain in the residual row and
        // are forwarded by the typed lowering.
        let mut by_effect: BTreeMap<Sym, BTreeSet<&str>> = BTreeMap::new();
        for arm in arms {
            if let HandlerArm::Op(op_name, _, _, _) = arm {
                if let Some(info) = self.session.eff_ops.get(op_name) {
                    by_effect
                        .entry(info.effect_name)
                        .or_default()
                        .insert(op_name.as_str());
                }
            }
        }
        for (effect, handled) in &by_effect {
            let missing: Vec<&str> = self
                .session
                .eff_ops
                .iter()
                .filter(|(name, info)| {
                    info.effect_name == *effect && !handled.contains(name.as_str())
                })
                .map(|(name, _)| name.as_str())
                .collect();
            if !missing.is_empty() {
                let missing = missing
                    .iter()
                    .map(|m| format!("`{m}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(ErrKind::IncompleteHandler {
                    effect: effect.to_string(),
                    missing,
                }
                .at(handler_span));
            }
        }
        Ok(())
    }

    // `{ base | a.b.c = v, .. }`: each segment must land on a single-constructor
    // record so the rebuild is unconditional. The resolved chains drive
    // elaboration via `path_res`.

    // `recv[key]`: a failable read dispatched on `recv`'s head. Dispatch eagerly
    // when the receiver type is already a concrete container; defer it (to
    // `resolve_all`) when the receiver is still an unsolved existential, since a
    // `var`'s state type is only fixed once its initializer is checked.
    async fn synth_index(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        recv: &S<Expr<Core>>,
        key: &S<Expr<Core>>,
        span: Span,
    ) -> Result<Type, TypeError> {
        let recv_ty = self.synth_child(stk, env, recv).await?;
        let recv_ty = self.apply(&recv_ty);
        let fail = EffRow::singleton(Sym::from(names::FAIL_EFFECT));
        self.note_opaque_row(&fail);
        self.absorb_row(&fail).map_err(|e| e.at(span))?;
        if let Some((kty, elem, _)) = index_container(&recv_ty, self.session.data) {
            self.check_child(stk, env, key, &kty).await?;
            Ok(self.apply(&elem))
        } else if matches!(recv_ty, Type::Exist(_)) {
            let key_ty = self.synth_child(stk, env, key).await?;
            let result = self.push_ex();
            self.decl.index_ops.push(IndexOp {
                span,
                recv_span: recv.span,
                recv: recv_ty,
                key: key_ty,
                result,
                val: None,
            });
            Ok(Type::Exist(result))
        } else {
            Err(ErrKind::NotIndexable { ty: recv_ty.show() }.at(recv.span))
        }
    }

    // `recv[key] := val`: a total write returning the updated container. Same
    // eager/deferred split as `synth_index`. The receiver determines writability.
    async fn synth_index_set(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        recv: &S<Expr<Core>>,
        key: &S<Expr<Core>>,
        val: &S<Expr<Core>>,
        span: Span,
    ) -> Result<Type, TypeError> {
        let recv_ty = self.synth_child(stk, env, recv).await?;
        let recv_ty = self.apply(&recv_ty);
        match index_container(&recv_ty, self.session.data) {
            Some((kty, elem, true)) => {
                self.check_child(stk, env, key, &kty).await?;
                let elem = self.apply(&elem);
                self.check_child(stk, env, val, &elem).await?;
                Ok(recv_ty)
            }
            None if matches!(recv_ty, Type::Exist(_)) => {
                let key_ty = self.synth_child(stk, env, key).await?;
                let val_ty = self.synth_child(stk, env, val).await?;
                let result = self.push_ex();
                self.decl.index_ops.push(IndexOp {
                    span,
                    recv_span: recv.span,
                    recv: recv_ty.clone(),
                    key: key_ty,
                    result,
                    val: Some(val_ty),
                });
                Ok(recv_ty)
            }
            _ => Err(ErrKind::NotIndexAssignable { ty: recv_ty.show() }.at(recv.span)),
        }
    }

    async fn app_synth(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        fty: &Type,
        args: &[S<Expr<Core>>],
        span: Span,
    ) -> Result<Type, TypeError> {
        self.app_synth_with_uses(stk, env, fty, args, span, None, None)
            .await
    }

    #[allow(clippy::too_many_arguments)] // The stack is an explicit continuation parameter.
    async fn app_synth_with_uses(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        fty: &Type,
        args: &[S<Expr<Core>>],
        span: Span,
        precise: Option<&OperationUses>,
        expected: Option<&Type>,
    ) -> Result<Type, TypeError> {
        match fty {
            Type::Forall(n, b) => {
                let ex = self.push_ex();
                let b2 = b.subst_var(*n, &Type::Exist(ex));
                stk.descend(|stk| {
                    self.app_synth_with_uses(stk, env, &b2, args, span, precise, expected)
                })
                .await
            }
            Type::RowForall(n, b) => {
                let r = self.push_ex_row();
                let b2 = b.subst_row_var(*n, &EffRow::Exist(r));
                stk.descend(|stk| {
                    self.app_synth_with_uses(stk, env, &b2, args, span, precise, expected)
                })
                .await
            }
            // Applying a usage-annotated closure strips the multiplicity and
            // applies its inner function. The call rule intentionally defers the
            // `@ once` contract ("at most one use") to the linear-use pass: this
            // rule sees a single application in isolation and structurally cannot
            // count how many times a binding is used across the whole body, which
            // is the property the contract constrains. The type layer guards only
            // the delegation direction (a `@ once` value handed to a `@ many`
            // slot), via the contravariant `check_mult` in `subtype`; direct reuse
            // is left entirely to the linear-use pass, its sole authority.
            Type::Coeffect(inner, _) => {
                stk.descend(|stk| {
                    self.app_synth_with_uses(stk, env, inner, args, span, precise, expected)
                })
                .await
            }
            Type::Exist(a) => {
                let ret = self.fresh_id();
                let row = self.fresh_id();
                let arg_exs: Vec<u32> = args.iter().map(|_| self.fresh_id()).collect();
                self.articulate(*a, &arg_exs, row, ret)
                    .map_err(|e| e.at(span))?;
                for (ex, arg) in arg_exs.iter().zip(args) {
                    self.check_child(stk, env, arg, &Type::Exist(*ex)).await?;
                }
                // Applying a function value performs its effects: fold the
                // still-unknown callee row into the ambient obligation.
                if let Some(uses) = precise {
                    self.expr.operation_uses.merge(uses.clone());
                } else {
                    self.note_opaque_row(&EffRow::Exist(row));
                }
                self.absorb_call(&EffRow::Exist(row), span)?;
                Ok(self.apply(&Type::Exist(ret)))
            }
            Type::Fun(doms, eff, r) => {
                if args.len() > doms.len() {
                    return Err(ErrKind::ArgCountMismatch {
                        expected: doms.len(),
                        got: args.len(),
                    }
                    .at(span));
                }
                // Solve the result against the context before checking any
                // argument. The callee's own type arguments appear in its result
                // as well as its domains, so a signature like
                // `((s) -> a, (s, a) -> s) -> Lens(s, a)` has `s` and `a` fixed
                // by the expected type, and an annotation-free lambda argument
                // then checks against a known domain instead of an existential
                // nothing later can solve. This only ever adds information, and
                // adds it earlier: the arguments are still checked afterwards, in
                // the same order, against the same subsumption.
                //
                // Only a saturated call qualifies. A partial application's result
                // is the residual arrow, not the callee's return type, so
                // equating it with the context would constrain the wrong thing.
                if let Some(want) = expected {
                    if args.len() == doms.len() {
                        let got = self.apply(r);
                        let want = self.apply(want);
                        self.subtype_at(&got, &want, span)?;
                    }
                }
                // Check non-lambda arguments before lambda ones: a concrete
                // argument can solve type variables a sibling lambda's body
                // depends on. `map(\e -> e.f, xs)` solves the element type from
                // `xs` first, so the annotation-free lambda checks against it.
                for lam_pass in [false, true] {
                    for (d, arg) in doms.iter().zip(args) {
                        if matches!(arg.node, Expr::Lam(..)) != lam_pass {
                            continue;
                        }
                        let d = self.apply(d);
                        self.check_child(stk, env, arg, &d).await?;
                    }
                }
                if args.len() == doms.len() {
                    self.link_row(eff, span)?;
                    // The callee's effects become the caller's: fold its row
                    // into the ambient obligation (open-row dedups, and a
                    // flexible callee tail propagates as a row variable).
                    if let Some(uses) = precise {
                        self.expr.operation_uses.merge(uses.clone());
                    } else {
                        self.note_opaque_row(eff);
                    }
                    self.absorb_call(eff, span)?;
                    Ok(self.apply(r))
                } else {
                    let remaining: Vec<Type> =
                        doms[args.len()..].iter().map(|d| self.apply(d)).collect();
                    Ok(Type::Fun(remaining, eff.clone(), Box::new(self.apply(r))))
                }
            }
            other => Err(ErrKind::ApplyNonFunction { ty: other.show() }.at(span)),
        }
    }

    // Type a `print`/`println` call, raising the `Show(a)` obligation only for a
    // polymorphic argument. `print`'s scheme is `forall a. (a) -> Unit ! {row}`:
    // instantiate the leading `forall` locally so the argument existential is in
    // hand, type the application (which absorbs the latent row and checks the
    // argument), then read the solved argument type back. A rigid type variable
    // there is the polymorphic case the structural printer cannot see, so a
    // `Show` dictionary is wanted (satisfied by an enclosing `given Show(a)`, or
    // the call is rejected by ordinary resolution); a concrete or existential
    // argument raises nothing and lowers through the structural printer as before.
    async fn synth_print(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        f: &S<Expr<Core>>,
        arg: &S<Expr<Core>>,
        span: Span,
    ) -> Result<Type, TypeError> {
        let scheme = self.synth_child(stk, env, f).await?;
        let scheme = self.apply(&scheme);
        let Type::Forall(n, body) = &scheme else {
            return self
                .app_synth(stk, env, &scheme, slice::from_ref(arg), span)
                .await;
        };
        let ex = self.push_ex();
        let fun = body.subst_var(*n, &Type::Exist(ex));
        let res = self
            .app_synth(stk, env, &fun, slice::from_ref(arg), span)
            .await?;
        let at = self.apply(&Type::Exist(ex));
        let mut vars = BTreeSet::new();
        collect_type_vars(&at, &mut vars);
        if !vars.is_empty() {
            self.decl.wanted.push(Wanted {
                id: f.id,
                span,
                items: vec![(SHOW_CLASS.into(), at, None)],
            });
        }
        Ok(res)
    }

    // Unify each instantiated label of a callee's latent row with the
    // instantiation in force (innermost handler or the declaration's latent).
    fn link_row(&mut self, eff: &EffRow, span: Span) -> Result<(), TypeError> {
        let eff = self.apply_row(eff);
        for l in eff.labels() {
            if l.args.is_empty() {
                continue;
            }
            let Some((_, args)) = self.expr.row_ctx.iter().rev().find(|(n, _)| *n == l.name) else {
                continue;
            };
            let args = args.clone();
            for (x, y) in l.args.iter().zip(&args) {
                self.equate(x, y).map_err(|e| {
                    e.or(ErrKind::EffectInstMismatch {
                        actual: self.show_label(l),
                        expected: self.show_label(&Label {
                            name: l.name,
                            args: args.clone(),
                        }),
                    }
                    .at(span))
                })?;
            }
        }
        Ok(())
    }

    // The type-variable analogue of the row set `open_op_rows` collects: every type
    // variable the operation's own signature mentions, in a stable order. The
    // effect declaration's parameters have been substituted out by then, so what is
    // left is the operation's own.
    fn op_signature_vars(params: &[Type], ret: &Type) -> BTreeSet<Sym> {
        let mut vars = BTreeSet::new();
        for p in params {
            collect_type_vars(p, &mut vars);
        }
        collect_type_vars(ret, &mut vars);
        vars
    }

    // Open every free effect-row variable in an operation signature to a fresh
    // row existential, once per use. A row-polymorphic op such as
    // `fork(() -> a ! {Async(a) | e})` carries `e` as a free row variable in its
    // stored signature; a handler clause opens it fresh so it unifies downstream
    // with the reified answer row instead of leaking a rigid variable. Ops with
    // no free row variable are untouched.
    fn open_op_rows(&mut self, params: &mut [Type], ret: &mut Type, types: &[(Sym, Type)]) {
        let mut rows = BTreeSet::new();
        for p in params.iter() {
            super::env::collect_row_vars(p, &mut rows);
        }
        super::env::collect_row_vars(ret, &mut rows);
        let bindings: Vec<_> = rows
            .into_iter()
            .map(|v| (v, EffRow::Exist(self.push_ex_row())))
            .collect();
        Self::instantiate_op(params, ret, types, &bindings);
    }

    fn instantiate_op(
        params: &mut [Type],
        ret: &mut Type,
        types: &[(Sym, Type)],
        rows: &[(Sym, EffRow)],
    ) {
        if !types.is_empty() || !rows.is_empty() {
            for ty in params.iter_mut().chain([ret]) {
                *ty = ty.instantiate(types, rows);
            }
        }
    }

    // Tie an operation's free effect-row variables to the ambient effect row at a
    // perform site. `fork(() -> a ! {Async | e})` shares the caller's open row
    // tail for `e`, so a forked computation's effects are absorbed into the
    // caller's obligation and flow out to whoever handles the effect: a fiber
    // performing `Log` makes the caller (and `run_async`) demand a `Log` handler
    // rather than smuggling it past the scheduler. Outside any function body (no
    // ambient scope) it falls back to a fresh row. Ops with no free row variable
    // are untouched, so the rest of the corpus is unaffected.
    fn bind_op_rows_to_ambient(&mut self, params: &mut [Type], ret: &mut Type) {
        let existing_tail = self.expr.cur_row.as_ref().map(|s| s.tail);
        let tail = existing_tail.unwrap_or_else(|| self.push_ex_row());
        let target = EffRow::Exist(tail);
        let mut rows = BTreeSet::new();
        for p in params.iter() {
            super::env::collect_row_vars(p, &mut rows);
        }
        super::env::collect_row_vars(ret, &mut rows);
        if rows.is_empty() {
            return;
        }
        let bindings: Vec<_> = rows.into_iter().map(|v| (v, target.clone())).collect();
        Self::instantiate_op(params, ret, &[], &bindings);
        // The op's own effect label was just absorbed into the ambient tail
        // (`perform_ty`, rule 1), and that same tail is what the callback row
        // variable now binds to; a higher-order op like `fork(() -> a ! {Async(a)
        // | e})` therefore splices its own `Async` back on top of the copy it
        // already contributed, yielding a spurious `{Async(a), Async(a) | e0}`.
        // Rows are multisets, so that second copy would otherwise survive into
        // Typed Core and read as a `mask`. Collapse it here, at its one source, by
        // zonking (so the tail's absorbed copy is visible) and deduplicating; a
        // real `mask` copy is added in `synth_mask`, never through this splice, so
        // it is untouched.
        for p in params.iter_mut() {
            *p = self.apply(p).map_rows(&super::subsume::dedup_row);
        }
        *ret = self.apply(ret).map_rows(&super::subsume::dedup_row);
    }

    // The type of a perform site for a parametric op: the op signature with
    // effect parameters replaced by the instantiation in force, and any
    // leftover return-only variables opened fresh per site. The op's own effect
    // label is absorbed into the ambient row here, so a direct `do op` demands
    // its effect by inference (rule 1); the label's args are the same
    // existentials that instantiate the op type, so the value- and row-level
    // views of the effect stay tied.
    fn perform_ty(&mut self, info: &super::EffOpInfo, span: Span) -> Result<Type, TypeError> {
        let eff_sym = info.effect_name;
        let found = self
            .expr
            .row_ctx
            .iter()
            .rev()
            .find(|(n, _)| *n == eff_sym)
            .map(|(_, args)| args.clone());
        let args = found.unwrap_or_else(|| {
            info.eff_params
                .iter()
                .map(|_| Type::Exist(self.push_ex()))
                .collect()
        });
        let label = Label {
            name: eff_sym,
            args: args.clone(),
        };
        self.absorb_row(&EffRow::Extend(label, Box::new(EffRow::Empty)))
            .map_err(|e| e.at(span))?;
        let (mut params, mut ret) = info.instantiate(&args);
        let mut pv = BTreeSet::new();
        for p in &params {
            collect_type_vars(p, &mut pv);
        }
        let mut rv = BTreeSet::new();
        collect_type_vars(&ret, &mut rv);
        let fresh: Vec<_> = rv
            .difference(&pv)
            .map(|&v| (v, Type::Exist(self.push_ex())))
            .collect();
        if !fresh.is_empty() {
            ret = ret.instantiate(&fresh, &[]);
        }
        self.bind_op_rows_to_ambient(&mut params, &mut ret);
        Ok(Type::fun(params, ret))
    }

    // Effect-type parameter count for `eff`. Not-found means zero, correct both
    // ways: builtins (`IO`, `Exn`) have none, and an undeclared effect (e.g.
    // `mask<Nope>`) reaches here before the perform/mask existence check rejects
    // it, so zero is a superseded placeholder.
    fn eff_arity(&self, eff: Sym) -> usize {
        self.session
            .eff_ops
            .values()
            .find(|i| i.effect_name == eff)
            .map_or(0, |i| i.eff_params.len())
    }

    // `mask<E>(body)`: the masked ops bypass the innermost `E` handler, so the
    // expression demands one more enclosing `E` handler than the body itself
    // does. Rows are multisets, so this is a typing rule, not lexical
    // bookkeeping: the mask's contribution to the enclosing row is everything the
    // body performs PLUS one extra copy of `E`, and each enclosing `E` handler
    // discharges exactly one copy. The body is synthesised under a fresh ambient
    // so its effects are computed in isolation and then merged (matching, so
    // sibling effects reconcile to a shared count) rather than accumulated in
    // place; a plain absorb of `{E}` would MATCH the body's own `E` and lose the
    // tunnelled copy, which is exactly the pre-repair under-reporting bug.
    async fn synth_mask(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        eff: &str,
        body: &S<Expr<Core>>,
        span: Span,
    ) -> Result<Type, TypeError> {
        let eff_sym = Sym::from(eff);
        if !self
            .session
            .eff_ops
            .values()
            .any(|i| i.effect_name == eff_sym)
            && !super::env::is_builtin_effect(eff)
        {
            return Err(ErrKind::UnknownEffectInMask {
                eff: eff.to_string(),
            }
            .at(span));
        }
        let body_row = self.push_ex_row();
        let prefix = self
            .expr
            .cur_row
            .as_ref()
            .map_or_else(Vec::new, |s| s.prefix.clone());
        let saved_row = self.expr.cur_row.replace(RowScope {
            tail: body_row,
            prefix,
            expected: EffRow::Exist(body_row),
            outer: self.enclosing_tails(),
        });
        let outer_uses = mem::take(&mut self.expr.operation_uses);
        let body_ty = self.synth_child(stk, env, body).await;
        let mut body_uses = mem::take(&mut self.expr.operation_uses);
        self.expr.operation_uses = outer_uses;
        self.expr.cur_row = saved_row;
        let t = body_ty?;
        let args = (0..self.eff_arity(eff_sym))
            .map(|_| Type::Exist(self.push_ex()))
            .collect();
        let label = Label {
            name: eff_sym,
            args,
        };
        // `{E | body_eff}`: prepend the extra masked copy to the body's own row,
        // then absorb the whole thing. Absorbing splices the extra `E` onto the
        // ambient's open end while matching the body's effects against whatever
        // the enclosing scope already carries, giving `max(existing, body) + 1`
        // copies of `E` -- the correct multiset for a tunnelled operation.
        let body_eff = self.apply_row(&EffRow::Exist(body_row));
        let contribution = EffRow::Extend(label, Box::new(body_eff));
        // Mask changes which handler frame may subtract an operation, not the
        // operation's identity. Preserve a direct Known set (so an adjacent
        // outer partial handler can still cancel it); only introduce OpaqueAll
        // when the masked body supplied no operation-local evidence for E.
        if !body_uses.by_effect.contains_key(&eff_sym) {
            body_uses.insert_all(eff_sym);
        }
        self.expr.operation_uses.merge(body_uses);
        self.absorb_row(&contribution).map_err(|e| e.at(span))?;
        Ok(t)
    }

    // An exhaustive handler discharges every effect it names, so a body whose
    // row ends in an open tail without naming one of them is choosing nothing
    // yet: `handle action() with ask() ..` over an unannotated `action` leaves
    // `action`'s row an existential. Solving that tail to include the handled
    // label is the one solution under which the handler is not dead code, and
    // without it the label is never discharged and leaks into the enclosing
    // row.
    //
    // The handler may choose that solution only for a row the declaration takes
    // as input. Widening the effects an argument may perform makes the function
    // accept more callers and promise nothing new. A row the declaration hands
    // back is another matter: its result (`Concurrent@step`'s `Cmd(a, e)`), or a
    // scope this handler's residual flows into (a recursive call's ambient),
    // would then carry the label to every consumer, and the residual would
    // contain itself.
    fn open_owned_tail(
        &mut self,
        body_row: u32,
        handled: &BTreeSet<Sym>,
        scope: &[(Sym, Vec<Type>)],
    ) -> Result<bool, crate::tc::TcErr> {
        let mut opened = false;
        for &name in handled {
            // An incoming action cannot name a cell or handler instance
            // allocated inside this function. The fixed prefix covers local uses.
            if names::parse_scoped_escape(name.as_str()).is_some() {
                continue;
            }
            let row = self.apply_row(&EffRow::Exist(body_row));
            let &EffRow::Exist(tail) = row.tail() else {
                return Ok(opened);
            };
            if row.label_names().contains(&name) || !self.only_an_input(tail) {
                continue;
            }
            self.rewrite_row(&row, &handler_label(name, scope))?;
            opened = true;
        }
        Ok(opened)
    }

    // Whether a clause performs an effect this handler handles, through one of
    // its operations or a function whose type carries it (`smap`'s `emit` clause
    // re-emits). Such a handler leaves the label in its own row whatever the
    // body does, so the handled label in the body is not a leak, and owning the
    // tail would give the action a second copy of it. An enclosing exhaustive
    // handler for that same effect consumes the forwarded copy, so the
    // action can use both handlers and needs an independent slot for each.
    fn forwards(&self, env: &Env, arms: &[HandlerArm<Core>], handled: &BTreeSet<Sym>) -> bool {
        arms.iter()
            .filter_map(|arm| match arm {
                HandlerArm::Op(_, _, _, body)
                | HandlerArm::Return(_, body)
                | HandlerArm::Finally(body) => Some(body),
                HandlerArm::Sugar(_) => None,
            })
            .flat_map(referenced_names)
            .any(|name| {
                self.session
                    .eff_ops
                    .get(&name)
                    .map(|info| info.effect_name)
                    .map_or_else(
                        || {
                            env.get(&Sym::from(&name)).is_some_and(|ty| {
                                let mut labels = BTreeSet::new();
                                row_labels(&self.apply(ty), &mut labels);
                                !labels.is_disjoint(handled)
                            })
                        },
                        |effect| handled.contains(&effect),
                    )
            })
    }

    // A nested lambda must retain the private effects it captures. An
    // incoming callback invoked by that lambda can share its residual
    // tail, but cannot perform the lambda's own reads or writes. Wait for
    // the complete body before joining, including for generated loop thunks.
    fn absorb_call(&mut self, eff: &EffRow, span: Span) -> Result<(), TypeError> {
        let captures = self.expr.cur_row.as_ref().is_some_and(|scope| {
            self.expr.handler_stack.iter().any(|frame| {
                frame.handled.iter().any(|name| {
                    names::parse_scoped_escape(name.as_str()).is_some()
                        && !scope.prefix.iter().any(|l| l.name == *name)
                })
            })
        });
        if captures {
            if let EffRow::Exist(row) = self.apply_row(eff) {
                if self.input_action(row) && self.only_an_input(row) {
                    self.discharge_row_deferred(row, &BTreeSet::new(), span);
                    return Ok(());
                }
            }
        }
        // When forwarding an input through an open callback, align the
        // entire rows. Linking just the tails would make a label supplied
        // by the callback prefix appear again in the shared residual.
        if let Some(scope) = &self.expr.cur_row {
            if !scope.prefix.is_empty() && matches!(scope.expected.tail(), EffRow::Exist(_)) {
                let actual = self.apply_row(eff);
                let expected = self.apply_row(&scope.expected);
                if let (EffRow::Exist(a), EffRow::Exist(b)) = (actual.tail(), expected.tail()) {
                    if a != b && self.input_action(*a) && self.only_an_input(*a) {
                        return self.unify_row(&actual, &expected).map_err(|e| e.at(span));
                    }
                }
            }
        }
        self.absorb_row(eff).map_err(|e| e.at(span))
    }

    // A forwarding clause can expose an extra handler to an input action.
    // Do not open a local accumulator (for example a comprehension's Emit)
    // this way. Its tail can be tied back to the clause itself. Look through
    // the deferred discharges of inner handlers before testing the input.
    fn input_action(&self, body_row: u32) -> bool {
        let Some(me) = &self.decl.cur_self else {
            return false;
        };
        let mut rows = BTreeSet::from([body_row]);
        for pending in self.decl.pending_residuals.iter().rev() {
            if rows.contains(&pending.tail) {
                if let EffRow::Exist(tail) = self.apply_row(&pending.row).tail() {
                    rows.insert(*tail);
                }
            }
        }
        let ty = self.apply(&me.self_ty);
        rows.into_iter().any(|row| {
            let row = self.apply_row(&EffRow::Exist(row));
            matches!(row.tail(), EffRow::Exist(tail) if produces(&ty, *tail, false))
        })
    }

    fn only_an_input(&self, tail: u32) -> bool {
        let produced = self.decl.cur_self.as_ref().is_some_and(|me| {
            produces(&self.apply(&me.self_ty), tail, true)
                || me.signature_rows.iter().any(|&r| {
                    let mut fv = BTreeSet::new();
                    self.apply_row(&EffRow::Exist(r)).free_exist_row(&mut fv);
                    fv.contains(&tail)
                })
        });
        !produced && !self.reaches_enclosing(tail)
    }

    fn reaches_enclosing(&self, tail: u32) -> bool {
        self.enclosing_tails().iter().any(|&outer| {
            let mut fv = BTreeSet::new();
            self.apply_row(&EffRow::Exist(outer))
                .free_exist_row(&mut fv);
            fv.contains(&tail)
        })
    }

    // Synthesize a handler body under a fresh effect obligation, then discharge
    // the labels this handler names back into the enclosing row, so a handled
    // effect (even one that arrived through a function value) vanishes from the
    // surrounding function's row while the unhandled residual flows outward.
    #[allow(clippy::too_many_arguments)] // The stack is an explicit continuation parameter.
    async fn synth_handle_body(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        body: &S<Expr<Core>>,
        scope: &[(Sym, Vec<Type>)],
        arms: &[HandlerArm<Core>],
        mode: HandlerMode,
        span: Span,
    ) -> Result<(Type, OperationUses, u32, Option<EffRow>), TypeError> {
        let handler_uses = mem::take(&mut self.expr.operation_uses);
        let body_row = self.push_ex_row();
        // This handler joins the active stack while its body is checked, so a
        // `mask` inside the body can find it and tunnel an effect past it.
        let handled: BTreeSet<Sym> = arms
            .iter()
            .filter_map(|a| match a {
                HandlerArm::Op(op, ..) => self.session.eff_ops.get(op).map(|i| i.effect_name),
                _ => None,
            })
            .collect();
        let mut prefix = self
            .expr
            .cur_row
            .as_ref()
            .map_or_else(Vec::new, |s| s.prefix.clone());
        // A local cell is available to the body, never to an incoming
        // callback. Keep its label out of their shared inference tail.
        if mode == HandlerMode::Exhaustive {
            for &name in &handled {
                if names::parse_scoped_escape(name.as_str()).is_some() {
                    prefix.push(handler_label(name, scope));
                }
            }
        }
        let saved_row = self.expr.cur_row.replace(RowScope {
            tail: body_row,
            prefix,
            expected: EffRow::Exist(body_row),
            outer: self.enclosing_tails(),
        });
        self.expr.handler_stack.push(HandlerFrame {
            handled,
            exhaustive: mode == HandlerMode::Exhaustive,
        });
        let depth = self.expr.row_ctx.len();
        self.expr.row_ctx.extend(scope.iter().cloned());
        let body_ty = self.synth_child(stk, env, body).await;
        self.expr.row_ctx.truncate(depth);
        let frame = self.expr.handler_stack.pop().expect("handler frame");
        self.expr.cur_row = saved_row;
        let mut body_uses = mem::take(&mut self.expr.operation_uses);
        self.expr.operation_uses = handler_uses;
        let body_ty = self.apply(&body_ty?);
        let owned = mode == HandlerMode::Exhaustive
            && (!self.forwards(env, arms, &frame.handled)
                || frame.handled.iter().all(|effect| {
                    self.expr
                        .handler_stack
                        .iter()
                        .any(|outer| outer.exhaustive && outer.handled.contains(effect))
                }) && self.input_action(body_row))
            && self
                .open_owned_tail(body_row, &frame.handled, scope)
                .map_err(|e| e.at(span))?;
        let handled_operations = self.handled_operations(arms);
        if mode == HandlerMode::Partial && body_uses.open_row {
            // The open tail may instantiate to any effect this partial handler
            // names. Since that uncertainty blocks label discharge, preserve the
            // same proof in the operation summary as OpaqueAll rather than
            // subtracting a locally known operation and contradicting the row.
            for effect in handled_operations.keys() {
                body_uses.insert_all(*effect);
            }
        }
        let discharge_candidates = match mode {
            HandlerMode::Exhaustive => frame.handled.clone(),
            HandlerMode::Partial => handled_operations
                .iter()
                .filter_map(|(effect, handled)| {
                    let covered = if body_uses.open_row {
                        false
                    } else {
                        body_uses.by_effect.get(effect).is_some_and(|uses| {
                            matches!(uses, EffectOperationUses::Known(uses) if uses.is_subset(handled))
                        })
                    };
                    covered.then_some(*effect)
                })
                .collect(),
        };
        // Discharge one occurrence of each handled effect from the multiset row.
        // A `mask` inside the body added a surplus copy, so a tunnelled effect
        // survives in the residual and the surrounding function still demands an
        // enclosing handler for it -- no separate mask bookkeeping is needed. The
        // returned `live` set is the effects still present after discharge; an
        // effect is only fully cancelled (and its operations subtracted below)
        // when it is absent from `live`.
        let (live, held) = if owned {
            let (live, resid) = self.discharge_row_deferred(body_row, &discharge_candidates, span);
            (live, Some(resid))
        } else {
            let live = self
                .discharge_row(body_row, &discharge_candidates)
                .map_err(|e| e.at(span))?;
            (live, None)
        };
        // A handled effect that stays live after this handler cancelled one of
        // its copies carries a `mask`-tunnelled surplus, so its operations belong
        // to an enclosing handler and are NOT subtracted here. An effect present
        // only because this handler never discharged it (a `partial` handler
        // whose body also performs an operation it does not cover) is not masked:
        // its covered operations are still discharged. The surplus is exactly the
        // live effects this handler actually attempted to discharge, so intersect
        // `live` with the discharge candidates.
        let masked: BTreeSet<Sym> = live.intersection(&discharge_candidates).copied().collect();
        let no_discharge = BTreeSet::new();
        let opaque_discharge: &BTreeSet<Sym> = match mode {
            HandlerMode::Exhaustive => &frame.handled,
            HandlerMode::Partial => &no_discharge,
        };
        let residual = body_uses.subtract(&handled_operations, opaque_discharge, &masked);
        self.expr.operation_uses.merge(residual.clone());
        Ok((body_ty, residual, body_row, held))
    }
}

// Whether row existential `x` occurs in `ty` where the type's holder receives it:
// a result, a latent row it performs, or anywhere variance is not tracked (a
// constructor argument is treated as both directions). A parameter flips the
// direction, so a row only an argument performs is not produced.
fn produces(ty: &Type, x: u32, positive: bool) -> bool {
    let mut pending = vec![(ty, positive)];
    while let Some((ty, positive)) = pending.pop() {
        match ty {
            Type::Fun(params, row, ret) => {
                if positive && mentions_row(row, x) {
                    return true;
                }
                pending.push((ret, positive));
                pending.extend(params.iter().map(|p| (p, !positive)));
            }
            Type::Forall(_, t) | Type::RowForall(_, t) | Type::OrNull(t) | Type::Coeffect(t, _) => {
                pending.push((t, positive));
            }
            other => {
                let mut fv = BTreeSet::new();
                other.free_exist_row(&mut fv);
                if fv.contains(&x) {
                    return true;
                }
            }
        }
    }
    false
}

fn row_labels(ty: &Type, acc: &mut BTreeSet<Sym>) {
    ty.visit_structure(
        |_| {},
        |r| {
            if let EffRow::Extend(l, _) = r {
                acc.insert(l.name);
            }
        },
    );
}

fn mentions_row(row: &EffRow, x: u32) -> bool {
    let mut fv = BTreeSet::new();
    row.free_exist_row(&mut fv);
    fv.contains(&x)
}

// For a known indexable container head, the (expected key type, element type,
// writable) triple; `None` for any other (or not-yet-resolved) type. `Array`/
// `HashMap` are writable; `List`/`String` are read-only.
pub(super) fn index_container(
    ty: &Type,
    data: &BTreeMap<String, DataInfo>,
) -> Option<(Type, Type, bool)> {
    Indexable::classify(ty, data).map(|kind| kind.signature(ty))
}
