use std::collections::{BTreeMap, BTreeSet};
use std::{mem, slice};

use marginalia::Span;

use super::env::{collect_type_vars, demand_var_kinds};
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
use crate::wired::{self, Indexable};

// Red zone / segment size for the checker's per-node recursion, matching the
// desugar and typed-Core-builder guards.
const MEBIBYTE: usize = 1024 * 1024;
const TC_MIN_STACK: usize = 4 * MEBIBYTE;
const TC_GROW_STACK: usize = 8 * MEBIBYTE;

mod decl;
mod defaulting;
mod diagnostics;
mod numeric;
mod paths;
mod records;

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
    fn bare(t: &Type) -> Type {
        match t {
            Type::Forall(v, body) => Type::Forall(*v, Box::new(bare(body))),
            Type::RowForall(v, body) => Type::RowForall(*v, Box::new(bare(body))),
            Type::Fun(ps, _, r) => Type::Fun(ps.clone(), EffRow::Empty, r.clone()),
            other => other.clone(),
        }
    }
    bare(a) == bare(b)
}

// Whether an expression is a syntactic value: a form whose elaboration can be
// duplicated at each use site without duplicating an effect, a computation, or
// an observable identity. Lambdas, literals, and variables qualify, an
// annotation is transparent, and an aggregate qualifies when every element
// does. This is the admission rule for both halves of local generalization:
// only a value generalizes over types, and only a value may be expanded per use
// by elaboration.
fn is_syntactic_value(e: &Expr<Core>) -> bool {
    match e {
        Expr::Int(_)
        | Expr::Float(_)
        | Expr::Char(_)
        | Expr::Bool(_)
        | Expr::Unit
        | Expr::Str(_)
        | Expr::Var(_)
        | Expr::Lam(_, _) => true,
        Expr::Ann(inner, _) => is_syntactic_value(&inner.node),
        Expr::Tuple(elems) | Expr::UnboxedTuple(elems) | Expr::List(elems) => {
            elems.iter().all(|elem| is_syntactic_value(&elem.node))
        }
        _ => false,
    }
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
    if let ast::Pattern::Var(x) = &p.node {
        bound.push(x.clone());
    }
    p.node.each_child(&mut |sub| pattern_binders(sub, bound));
}

// Collect the free term variables of `e`: every `Var` not bound by a binder
// within `e` itself. Binder forms are handled here; every other form recurses
// through `Expr::each_child`, so a future variant is walked with no binders
// tracked, which can only over-report a variable as free (the safe direction
// for `generalize_let`'s admission decision).
fn open_vars(e: &S<Expr<Core>>, bound: &mut Vec<String>, out: &mut BTreeSet<String>) {
    match &e.node {
        Expr::Var(x) => {
            if !bound.iter().any(|b| b == x) {
                out.insert(x.clone());
            }
        }
        Expr::Let(x, v, b) => {
            open_vars(v, bound, out);
            bound.push(x.clone());
            open_vars(b, bound, out);
            bound.pop();
        }
        Expr::Lam(ps, body) => {
            let depth = bound.len();
            bound.extend(ps.iter().map(|p| p.name.clone()));
            open_vars(body, bound, out);
            bound.truncate(depth);
        }
        Expr::Match(scrut, arms) => {
            open_vars(scrut, bound, out);
            for arm in arms {
                let depth = bound.len();
                pattern_binders(&arm.pat, bound);
                if let Some(g) = &arm.guard {
                    open_vars(g, bound, out);
                }
                open_vars(&arm.body, bound, out);
                bound.truncate(depth);
            }
        }
        Expr::Handle(body, arms, _) => {
            open_vars(body, bound, out);
            for arm in arms {
                match arm {
                    HandlerArm::Return(x, arm_body) => {
                        bound.push(x.clone());
                        open_vars(arm_body, bound, out);
                        bound.pop();
                    }
                    HandlerArm::Op(_, params, resume, arm_body) => {
                        let depth = bound.len();
                        bound.extend(params.iter().cloned());
                        bound.push(resume.clone());
                        open_vars(arm_body, bound, out);
                        bound.truncate(depth);
                    }
                    HandlerArm::Finally(arm_body) => open_vars(arm_body, bound, out),
                    #[expect(
                        clippy::uninhabited_references,
                        reason = "Never is uninhabited in Core; arm is unreachable"
                    )]
                    HandlerArm::Sugar(never) => match *never {},
                }
            }
        }
        other => other.each_child(&mut |child| open_vars(child, bound, out)),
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
            self.generalized_lets.insert(value.id);
        }
        scheme
    }

    /// Check initializers in order, generalizing before extending the scope.
    /// Tooltip inference delimits an effect row at each node, so it must
    /// re-enter the regular judgment for each nested binding.
    fn bind_lets<'e>(
        &mut self,
        env: &Env,
        mut expr: &'e S<Expr<Core>>,
        mut nested: impl FnMut(NodeId),
    ) -> Result<(Env, &'e S<Expr<Core>>), TypeError> {
        let mut scope = env.clone();
        while let Expr::Let(name, value, rest) = &expr.node {
            let ty = self.synth(&scope, value)?;
            let scheme = self.generalize_let(&scope, value, &ty);
            scope.insert_local(Sym::from(name), scheme);
            expr = rest;
            if self.track_tooltips || !matches!(expr.node, Expr::Let(..)) {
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
        self.operation_uses.insert(effect, operation);
    }

    // A public effect row carries labels, not operation subsets. Treat each
    // concrete label as every operation declared by that effect, and preserve
    // any open tail as an explicit precision barrier.
    fn note_opaque_row(&mut self, row: &EffRow) {
        let row = self.apply_row(row);
        for label in row.labels() {
            self.operation_uses.insert_all(label.name);
        }
        if !matches!(row.tail(), EffRow::Empty) {
            self.operation_uses.open_row = true;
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
        self.precise_calls.get(row).cloned()
    }

    // After checking a direct thunk-taking operation, its free row has unified
    // with the ambient accumulator. Preserve every now-visible label except the
    // operation's own effect as opaque interface provenance; the own operation
    // keeps the singleton recorded at the call site.
    fn note_ambient_residual(&mut self, own_effect: Sym) {
        let Some(tail) = self.cur_row.as_ref().map(|scope| scope.tail) else {
            self.operation_uses.open_row = true;
            return;
        };
        let row = self.apply_row(&EffRow::Exist(tail));
        for label in row.labels() {
            if label.name != own_effect {
                self.operation_uses.insert_all(label.name);
            }
        }
        self.operation_uses.open_row = true;
    }

    fn handled_operations(&self, arms: &[HandlerArm<Core>]) -> BTreeMap<Sym, BTreeSet<Sym>> {
        let mut handled = BTreeMap::<Sym, BTreeSet<Sym>>::new();
        for arm in arms {
            if let HandlerArm::Op(operation, ..) = arm {
                if let Some(info) = self.eff_ops.get(operation) {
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
        if head.as_str() != wired::TY_VEC || args.len() != 2 {
            return None;
        }
        // The declaration is known, so this is a sanity check rather than a way of
        // recognising `Vec`: one constructor, and the positions read from the kinds
        // rather than assumed, so a re-declaration retires the form rather than
        // misreading it.
        let info = self.data.get(head.as_str())?;
        if info.ctors.len() != 1 {
            return None;
        }
        let kinds = info.param_kinds();
        let elem_i = kinds.iter().position(|k| *k == Kind::Type)?;
        let nat_i = kinds.iter().position(|k| *k == Kind::Nat)?;
        Some((elem_i, nat_i, Sym::from(info.ctors[0].as_str())))
    }

    fn check(&mut self, env: &Env, e: &S<Expr<Core>>, ty: &Type) -> Result<(), TypeError> {
        self.with_tooltip_row(e.id, e.span, |tc| tc.check_node(env, e, ty))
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
        let Some(ann) = &p.ty else {
            return Ok(None);
        };
        self.check_annot_rows(ann, span)?;
        let mut var_kinds = BTreeMap::new();
        demand_var_kinds(ann, self.data, &mut var_kinds, span)?;
        Ok(Some(self.convert_annot_fresh(ann)))
    }

    fn check_node(&mut self, env: &Env, e: &S<Expr<Core>>, ty: &Type) -> Result<(), TypeError> {
        // Branches and nested initializers still recurse outside block spines.
        stacker::maybe_grow(TC_MIN_STACK, TC_GROW_STACK, || {
            self.check_node_inner(env, e, ty)
        })
    }

    fn check_node_inner(
        &mut self,
        env: &Env,
        e: &S<Expr<Core>>,
        ty: &Type,
    ) -> Result<(), TypeError> {
        let span = e.span;
        let id = e.id;
        // A list literal against `Vec` takes its length from the literal's own element
        // count, so `[1, 2, 3]` fills a `Vec(Int, 3)` position with no construction
        // function in sight. Decided here rather than in an arm below, because the
        // expected type is what decides it and a guard cannot bind what an arm needs.
        if let (Expr::List(elems), Type::Con(_, args), Some((elem_i, nat_i, ctor))) =
            (&e.node, ty, self.shape_indexed_ctor(ty))
        {
            let elem_ty = self.apply(&args[elem_i]);
            for elem in elems {
                self.check(env, elem, &elem_ty)?;
            }
            // The dimension is unified rather than merely compared, so a literal against
            // a variable length solves it, a clash names both lengths, and a rigid length
            // is refused rather than forced.
            let want = self.apply(&args[nat_i]);
            let got = Type::Nat(u64::try_from(elems.len()).unwrap_or(u64::MAX));
            self.subtype(&got, &want).map_err(|e| {
                e.or(TypeError::TypeMismatch {
                    span,
                    expected: want.show(),
                    found: got.show(),
                })
            })?;
            // Elaboration cannot see the expected type, so the constructor it wraps the
            // element chain in is recorded against this node.
            self.shape_indexed.insert(id, ctor);
            return Ok(());
        }
        match (&e.node, ty) {
            (Expr::Hole(name), _) => {
                self.record_hole(env, name, span, ty.clone());
                self.pending.push((id, ty.clone()));
                Ok(())
            }
            (_, Type::Forall(n, b)) => {
                // Skolemize with a fresh identity rendering as `n`: nested
                // same-name `forall` binders get distinct context entries.
                let sk = Sym::fresh_named(*n);
                let b1 = b.subst_var(*n, &Type::Var(sk));
                self.ctx.push(Entry::Uni(sk));
                self.check(env, e, &b1)?;
                self.drop_uni(sk).map_err(|err| err.at(span))?;
                Ok(())
            }
            (_, Type::RowForall(n, b)) => {
                let sk = Sym::fresh_named(*n);
                let b1 = b.subst_row_var(*n, &EffRow::Var(sk));
                self.ctx.push(Entry::RowUni(sk));
                self.check(env, e, &b1)?;
                self.drop_row_uni(sk).map_err(|err| err.at(span))?;
                Ok(())
            }
            (Expr::Lam(ps, body), Type::Fun(doms, eff, ret)) if ps.len() == doms.len() => {
                let mut env2 = env.clone();
                for (p, d) in ps.iter().zip(doms.iter()) {
                    // With both an annotation and an expected domain in hand the
                    // body binds at the annotation, and the domain is held to it.
                    // The direction is contravariant and only looks reversible:
                    // the caller supplies the domain's values while the body reads
                    // them at the annotation, so every domain value must be usable
                    // as the annotation, never the other way round.
                    let bound = match self.param_annot(p, span)? {
                        Some(ann) => {
                            let d = self.apply(d);
                            self.subtype(&d, &ann).map_err(|e| {
                                e.or(TypeError::TypeMismatch {
                                    span,
                                    expected: ann.show(),
                                    found: d.show(),
                                })
                            })?;
                            ann
                        }
                        None => d.clone(),
                    };
                    env2.insert_local(Sym::from(&p.name), bound);
                }
                // Scope the body's effects into the expected arrow row: its fixed
                // labels become the prefix (so a body that performs them adds
                // nothing) and its tail absorbs anything extra. A flexible tail
                // means a pure body checks fine against an effectful type (the
                // closure introduction form admits row subsumption); a closed or
                // rigid tail is pinned afterward so the body may not exceed it.
                let eff = self.apply_row(eff);
                let mut prefix = Vec::new();
                let mut cursor = &eff;
                while let EffRow::Extend(l, more) = cursor {
                    prefix.push(l.clone());
                    cursor = more;
                }
                let (tail, closed) = match cursor {
                    EffRow::Exist(r) => (*r, None),
                    other => (self.push_ex_row(), Some(other.clone())),
                };
                let propagate_latent_uses = self.cur_row.as_ref().is_some_and(
                    |scope| matches!(eff.tail(), EffRow::Exist(row) if *row == scope.tail),
                );
                // Constructing a lambda does not perform its body's operations.
                // Keep their effect-label row on the arrow, but delimit the
                // operation-local accumulator just as the row scope is delimited.
                // The exception is a thunk row explicitly tied to the ambient by
                // an operation signature (`fork`-style): invoking that operation
                // may run the thunk, so those uses belong to the perform site.
                let outer_uses = mem::take(&mut self.operation_uses);
                let checked = self.with_row_scope(
                    RowScope {
                        tail,
                        prefix,
                        expected: eff.clone(),
                        outer: self.enclosing_tails(),
                    },
                    |tc| tc.check(&env2, body, ret),
                );
                let latent_uses = mem::take(&mut self.operation_uses);
                self.operation_uses = outer_uses;
                if propagate_latent_uses {
                    self.operation_uses.merge(latent_uses);
                }
                checked?;
                if let Some(closed) = closed {
                    self.unify_row(&EffRow::Exist(tail), &closed)
                        .map_err(|e| e.at(span))?;
                }
                Ok(())
            }
            (Expr::If(c, t, e2), _) => {
                self.check(env, c, &Type::Bool)?;
                self.check(env, t, ty)?;
                self.check(env, e2, ty)
            }
            (Expr::Let(..), _) => {
                let (scope, tail) = self.bind_lets(env, e, |_| {})?;
                self.check(&scope, tail, ty)
            }
            (Expr::Match(s, arms), _) => {
                let ts = self.synth(env, s)?;
                let ts = self.apply(&ts);
                for arm in arms {
                    let env2 = self.check_pat(env, &arm.pat, &ts)?;
                    if let Some(g) = &arm.guard {
                        self.check(&env2, g, &Type::Bool)?;
                    }
                    self.check(&env2, &arm.body, ty)?;
                }
                self.check_coverage(arms, span)
            }
            (Expr::Tuple(elems), Type::Tuple(tys)) if elems.len() == tys.len() => {
                for (elem, t) in elems.iter().zip(tys) {
                    let t = self.apply(t);
                    self.check(env, elem, &t)?;
                }
                Ok(())
            }
            // A list literal against a known `List(T)` pushes `T` into each
            // element, so the tower's polymorphic literals reach through the
            // aggregate: `[1, 2, 3] : List(I64)` needs no per-element suffix, the
            // elements adopting `I64` exactly as a bare `1` in `I64` position does.
            (Expr::List(elems), Type::Con(head, args))
                if head.as_str() == LIST && args.len() == 1 =>
            {
                let elem_ty = self.apply(&args[0]);
                for elem in elems {
                    self.check(env, elem, &elem_ty)?;
                }
                Ok(())
            }
            (Expr::Int(lit), Type::I64 | Type::U64) if lit.suffix == ast::Suffix::None => {
                Self::lit_range(lit, ty, span)?;
                self.fixed.insert(id, ty.clone());
                Ok(())
            }
            // A bare integer literal adopts a `Float` expected type (the tower's
            // polymorphic literals: `let x : Float = 1` needs no `.0`). The
            // elaborator reads the recorded lane and emits a float constant, so no
            // runtime conversion survives. A suffixed literal stays its own lane
            // and falls through to the mismatch below.
            (Expr::Int(lit), Type::Float) if lit.suffix == ast::Suffix::None => {
                self.fixed.insert(id, ty.clone());
                Ok(())
            }
            // A bare integer literal at a `Num`-polymorphic type (a rigid variable
            // carrying a `Num` constraint in scope): raise the obligation on the
            // literal node so it elaborates through `from_int` at the resolved
            // lane. This is what lets generic `given Num(a)` code write `x + 1`.
            // Restricted to a variable that is actually `Num`-constrained, so a
            // literal against an unconstrained rigid variable stays the mismatch it
            // was (the signature promised nothing numeric about it).
            (Expr::Int(lit), Type::Var(v))
                if lit.suffix == ast::Suffix::None && self.num_var_in_scope(*v) =>
            {
                self.wanted.push(Wanted {
                    id,
                    span,
                    items: vec![(NUM_CLASS.into(), ty.clone(), None)],
                });
                Ok(())
            }
            // The same adoption applies through unary minus: `x + -1` in
            // `given Num(a)` code injects the exact negative `Int` literal through
            // `from_int` at the resolved lane, rather than defaulting the literal
            // to `Int` and failing against rigid `a`.
            (Expr::Neg(inner), Type::Var(v))
                if Self::bare_int_lit(inner).is_some() && self.num_var_in_scope(*v) =>
            {
                self.wanted.push(Wanted {
                    id,
                    span,
                    items: vec![(NUM_CLASS.into(), ty.clone(), None)],
                });
                Ok(())
            }
            // `-5` takes a fixed-width lane from context like `5`, but only the
            // signed one: `U64` is unsigned, and the magnitude checked is the
            // negated value so the I64 minimum is admissible.
            (Expr::Neg(inner), Type::I64 | Type::U64) if Self::bare_int_lit(inner).is_some() => {
                if *ty == Type::U64 {
                    return Err(Self::neg_unsigned(span));
                }
                let lit = Self::bare_int_lit(inner).expect("guarded by is_some");
                let negated = ast::IntLit {
                    value: -lit.value.clone(),
                    suffix: ast::Suffix::None,
                };
                Self::lit_range(&negated, ty, span)?;
                self.fixed.insert(id, ty.clone());
                Ok(())
            }
            // `-1` adopts a `Float` context like `1` does; the elaborator folds the
            // minus into the float constant it emits for the recorded lane.
            (Expr::Neg(inner), Type::Float) if Self::bare_int_lit(inner).is_some() => {
                self.fixed.insert(id, ty.clone());
                Ok(())
            }
            _ => {
                let a = self.synth_expecting(env, e, Some(ty))?;
                let a = self.apply(&a);
                let b = self.apply(ty);
                self.subtype(&a, &b).map_err(|e| {
                    e.or(TypeError::TypeMismatch {
                        span,
                        expected: b.show(),
                        found: a.show(),
                    })
                })
            }
        }
    }

    pub(super) fn synth(&mut self, env: &Env, e: &S<Expr<Core>>) -> Result<Type, TypeError> {
        self.synth_expecting(env, e, None)
    }

    // Synthesize `e`'s type with what the surrounding context expects carried
    // alongside. Only the application rule consults it, and only to solve the
    // callee's own type arguments before the call's arguments are checked; every
    // other form ignores it and synthesizes exactly as before. The expectation is
    // a hint, never an obligation: what it means for the node to have the wrong
    // type is still decided by the one subsumption the checker already performs.
    fn synth_expecting(
        &mut self,
        env: &Env,
        e: &S<Expr<Core>>,
        expected: Option<&Type>,
    ) -> Result<Type, TypeError> {
        let t = self.with_tooltip_row(e.id, e.span, |tc| tc.synth_node(env, e, expected))?;
        self.pending.push((e.id, t.clone()));
        Ok(t)
    }

    // Delimit one node's evaluation effects into a fresh row, then fold that
    // exact row back into its parent. Lambdas and handlers already delimit rows
    // inside inference, so this observes their real semantics instead of trying
    // to reconstruct effects from syntax after checking. The path is enabled
    // only for `dump typespans`/docs analysis.
    fn with_tooltip_row<T>(
        &mut self,
        id: NodeId,
        span: Span,
        f: impl FnOnce(&mut Self) -> Result<T, TypeError>,
    ) -> Result<T, TypeError> {
        if !self.track_tooltips {
            return f(self);
        }
        let row = self.push_ex_row();
        let expected = self
            .cur_row
            .as_ref()
            .map_or(EffRow::Empty, |scope| scope.expected.clone());
        let saved = self.cur_row.replace(RowScope {
            tail: row,
            prefix: Vec::new(),
            expected,
            outer: self.enclosing_tails(),
        });
        let result = f(self);
        let effects = result.as_ref().ok().map(|_| self.tooltip_effect_rows(row));
        self.cur_row = saved;
        let value = result?;
        let (reported, propagated) =
            effects.expect("successful tooltip inference has an effect row");
        self.pending_tooltip_rows.push((id, reported));
        if !matches!(propagated, EffRow::Empty) {
            self.absorb_row(&propagated)
                .map_err(|error| error.at(span))?;
        }
        Ok(value)
    }

    // Remove accumulator-only open tails while preserving a genuinely open
    // callee row as the canonical tooltip variable `e0`. This detaches the
    // child's report from its parent before sibling effects are accumulated.
    fn tooltip_effect_rows(&self, row: u32) -> (EffRow, EffRow) {
        if !self.touched_tooltip_rows.contains(&row) {
            return (EffRow::Empty, EffRow::Empty);
        }
        let applied = self.apply_row(&EffRow::Exist(row));
        let labels = applied.labels().into_iter().cloned();
        let tail = match applied.tail() {
            EffRow::Empty => EffRow::Empty,
            EffRow::Exist(id) if self.tooltip_row_scaffolds.contains(id) => EffRow::Empty,
            EffRow::Exist(_) | EffRow::Var(_) => EffRow::Var(Sym::from("e0")),
            EffRow::Extend(..) => unreachable!(),
        };
        (EffRow::canonical(labels, tail), applied)
    }

    // Run `f` under a delimited ambient effect row, restoring the previous row
    // afterwards (mirrors `with_self`). Any reading of the scoped row (e.g. to
    // collect inferred effects) must happen inside `f`, before the restore.
    fn with_row_scope<R>(&mut self, scope: RowScope, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.cur_row.replace(scope);
        let r = f(self);
        self.cur_row = saved;
        r
    }

    fn record_hole(&mut self, env: &Env, name: &str, span: Span, expected: Type) {
        let effects = self
            .cur_row
            .as_ref()
            .map_or(EffRow::Empty, |scope| scope.expected.clone());
        self.hole_sites.push(HoleSite {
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
        for (span, elem) in &self.or_null_sites {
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

    fn synth_node(
        &mut self,
        env: &Env,
        e: &S<Expr<Core>>,
        expected: Option<&Type>,
    ) -> Result<Type, TypeError> {
        // See `check_node`: the same per-node recursion depth applies on the
        // synthesis path.
        stacker::maybe_grow(TC_MIN_STACK, TC_GROW_STACK, || {
            self.synth_node_inner(env, e, expected)
        })
    }

    #[allow(clippy::too_many_lines)] // One arm per expression form; the exhaustive match is the point.
    fn synth_node_inner(
        &mut self,
        env: &Env,
        e: &S<Expr<Core>>,
        expected: Option<&Type>,
    ) -> Result<Type, TypeError> {
        let span = e.span;
        let id = e.id;
        match &e.node {
            Expr::Int(lit) => {
                let ty = match lit.suffix {
                    ast::Suffix::None => return Ok(Type::Int),
                    ast::Suffix::I64 => Type::I64,
                    ast::Suffix::U64 => Type::U64,
                };
                Self::lit_range(lit, &ty, span)?;
                self.fixed.insert(id, ty.clone());
                Ok(ty)
            }
            Expr::Float(_) => Ok(Type::Float),
            Expr::Char(_) => Ok(Type::Char),
            Expr::Str(_) => Ok(Type::Str),
            Expr::Bool(_) => Ok(Type::Bool),
            Expr::Unit => Ok(Type::Unit),
            Expr::Hole(name) => {
                let ty = Type::Exist(self.push_ex());
                self.record_hole(env, name, span, ty.clone());
                Ok(ty)
            }
            // `Null` is the null word for any element, so it takes a fresh element
            // existential that later unification pins from context. It is always
            // sound (it carries no `a`), so it records no `or_null_sites` entry.
            Expr::Var(x) if x == kw::CTOR_NULL => {
                let ty = Type::OrNull(Box::new(Type::Exist(self.push_ex())));
                self.fixed.insert(id, ty.clone());
                Ok(ty)
            }
            // Bare `This` is only meaningful applied to its argument (handled in
            // the call path); a first-class use has no place to check the element.
            Expr::Var(x) if x == kw::CTOR_THIS => Err(ErrKind::UnboundVar {
                name: format!("{x} (write `This(e)`, applied to its argument)"),
            }
            .at(span)),
            Expr::Var(x) => {
                let t = env.get(&Sym::from(x)).cloned().ok_or_else(|| {
                    ErrKind::UnboundVar { name: x.clone() }.at(span).maybe_help(
                        suggest::suggestion(x, env.keys().map(|k| names::bare_name(k.as_str()))),
                    )
                })?;
                if let Some(ConstrainedScheme {
                    scheme,
                    constraints: cs,
                }) = self.constrained.get(&Sym::from(x)).cloned()
                {
                    if same_modulo_latent_row(&t, &scheme) && !cs.is_empty() {
                        // For a mutually-recursive constrained sibling the env-visible
                        // scheme `t` carries the recursion group's shared row
                        // existential and the registered `scheme` does not;
                        // instantiate from `t` so the sibling's effects propagate to
                        // this caller (matching the unconstrained sibling path),
                        // while its dictionary evidence is still recorded. For an
                        // ordinary finalized constrained reference `t == scheme`, so
                        // this is a no-op.
                        let from = if t == scheme { &scheme } else { &t };
                        return Ok(self.instantiate_constrained(from, &cs, id, span, None));
                    }
                }
                if let Some(s) = &self.cur_self {
                    if *x == s.name && t == s.self_ty && !s.constraints.is_empty() {
                        let items = s
                            .constraints
                            .clone()
                            .into_iter()
                            .map(|(class, cty)| (class, cty, None))
                            .collect();
                        self.wanted.push(Wanted { id, span, items });
                    }
                }
                Ok(t)
            }
            Expr::Inst(f, names) => self.synth_inst(env, f, names, id, span),
            Expr::Index(recv, key) => self.synth_index(env, recv, key, span),
            Expr::IndexSet(recv, key, val) => self.synth_index_set(env, recv, key, val, span),
            Expr::Bin(op, a, b) => self.synth_bin(env, *op, a, b, id, span),
            Expr::Neg(e2) => self.synth_neg(env, e2, id, span),
            Expr::If(c, t, e2) => {
                self.check(env, c, &Type::Bool)?;
                let tt = self.synth(env, t)?;
                let tt = self.apply(&tt);
                self.check(env, e2, &tt)?;
                Ok(self.apply(&tt))
            }
            Expr::Let(..) => {
                let mut nested = Vec::new();
                let (scope, tail) = self.bind_lets(env, e, |id| nested.push(id))?;
                let result = self.synth(&scope, tail)?;
                // The outer node is recorded by synth_expecting. Preserve the
                // postorder of the intermediate nodes for checked HIR.
                self.pending
                    .extend(nested.into_iter().rev().map(|id| (id, result.clone())));
                Ok(result)
            }
            Expr::Lam(ps, body) => {
                let mut env2 = env.clone();
                let mut doms = Vec::new();
                for p in ps {
                    // An annotated parameter is already known; only an unannotated
                    // one needs an existential to be solved from its uses.
                    let dom = self
                        .param_annot(p, span)?
                        .unwrap_or_else(|| Type::Exist(self.push_ex()));
                    env2.insert_local(Sym::from(&p.name), dom.clone());
                    doms.push(dom);
                }
                let ret = self.push_ex();
                // A lambda delimits its own effect row: its body's effects are
                // captured on the arrow type, not bled into the enclosing
                // function, and re-emerge only when the closure is applied.
                let row = self.push_ex_row();
                let outer_uses = mem::take(&mut self.operation_uses);
                let checked = self.with_row_scope(
                    RowScope {
                        tail: row,
                        prefix: Vec::new(),
                        expected: EffRow::Exist(row),
                        outer: self.enclosing_tails(),
                    },
                    |tc| tc.check(&env2, body, &Type::Exist(ret)),
                );
                let _latent_uses = mem::take(&mut self.operation_uses);
                self.operation_uses = outer_uses;
                checked?;
                Ok(self.apply(&Type::fun_eff(doms, EffRow::Exist(row), Type::Exist(ret))))
            }
            Expr::Call(f, args) => {
                if let Expr::Var(x) = &f.node {
                    // `This(e)` builds a non-allocating nullable from `e`. The
                    // element type is `e`'s type; its non-null soundness is checked
                    // after inference (`or_null_sites`), so `This` is held to the
                    // same rule as a written `OrNull(a)` even with no annotation.
                    if x == kw::CTOR_THIS {
                        let [arg] = args.as_slice() else {
                            return Err(ErrKind::UnboundVar {
                                name: format!(
                                    "This takes exactly one argument, given {}",
                                    args.len()
                                ),
                            }
                            .at(span));
                        };
                        let elem = self.synth(env, arg)?;
                        self.or_null_sites.push((span, elem.clone()));
                        let ty = Type::OrNull(Box::new(elem));
                        self.fixed.insert(id, ty.clone());
                        return Ok(ty);
                    }
                    // `print`/`println` carry a `Show(a)` obligation. It is
                    // emitted procedurally (like the Eq/Ord ladders) rather than
                    // stored on the scheme: a concrete argument is discharged by
                    // the elaborator's structural printer and must not pay a
                    // dictionary (raw strings, empty containers, and un-`derived`
                    // ADTs would otherwise fail to resolve), so only a polymorphic
                    // argument (a rigid type var) raises the constraint. Active
                    // only when the `Show` class is in scope (prelude present); a
                    // prelude-free program keeps the elaborator's own rejection.
                    if OUTPUT_BUILTINS.contains(&x.as_str())
                        && args.len() == 1
                        && self.classes.contains_key(&Sym::from(SHOW_CLASS))
                    {
                        return self.synth_print(env, f, &args[0], span);
                    }
                    if let Some(info) = self.eff_ops.get(x).cloned() {
                        let effect = info.effect_name;
                        self.note_operation(effect, Sym::from(x));
                        // A parametric op, or a non-parametric op whose signature
                        // carries a free effect-row variable (a thunk-taking op),
                        // instantiates its op type through `perform_ty`, which ties
                        // those row variables to the ambient row. That is what lets
                        // a thunk argument's extra effects flow out of the perform
                        // site instead of being absorbed into a fresh, unconnected
                        // row and silently dropped.
                        let has_free_row = info.has_free_row_vars();
                        if !info.eff_params.is_empty() || has_free_row {
                            self.synth(env, f)?;
                            let fty = self.perform_ty(&info, span)?;
                            let mut direct = OperationUses::default();
                            direct.insert(info.effect_name, Sym::from(x));
                            let result = self.app_synth_with_uses(
                                env,
                                &fty,
                                args,
                                span,
                                Some(&direct),
                                expected,
                            );
                            // A free signature row is an interface boundary. Its
                            // concrete thunk uses (when the argument is a lambda)
                            // were merged above, but a closure value can hide any
                            // residual tail; keep that uncertainty without
                            // widening the operation's own singleton effect.
                            if has_free_row {
                                self.note_ambient_residual(info.effect_name);
                            }
                            return result;
                        }
                        // A non-parametric op with no thunk row carries no effect
                        // args, so its row obligation (rule 1) is a bare label; emit
                        // it, then type the call through the ordinary env-scheme
                        // path below.
                        let eff = info.effect_name;
                        self.absorb_row(&EffRow::singleton(eff))
                            .map_err(|e| e.at(span))?;
                    }
                }
                let tf = self.synth(env, f)?;
                let tf = self.apply(&tf);
                let precise = match &f.node {
                    Expr::Var(name) => self.precise_call(env, name),
                    _ => None,
                };
                self.app_synth_with_uses(env, &tf, args, span, precise.as_ref(), expected)
            }
            Expr::Pipe(x, f) => {
                let tf = self.synth(env, f)?;
                let tf = self.apply(&tf);
                let precise = match &f.node {
                    Expr::Var(name) => self.precise_call(env, name),
                    _ => None,
                };
                self.app_synth_with_uses(
                    env,
                    &tf,
                    slice::from_ref(x),
                    span,
                    precise.as_ref(),
                    expected,
                )
            }
            Expr::Match(s, arms) => {
                let ts = self.synth(env, s)?;
                let ts = self.apply(&ts);
                let ret = self.push_ex();
                for arm in arms {
                    let env2 = self.check_pat(env, &arm.pat, &ts)?;
                    if let Some(g) = &arm.guard {
                        self.check(&env2, g, &Type::Bool)?;
                    }
                    self.check(&env2, &arm.body, &Type::Exist(ret))?;
                }
                self.check_coverage(arms, span)?;
                Ok(self.apply(&Type::Exist(ret)))
            }
            Expr::Tuple(elems) => {
                let ts: Result<Vec<_>, _> =
                    elems.iter().map(|elem| self.synth(env, elem)).collect();
                let ts = ts?;
                Ok(Type::Tuple(ts.iter().map(|t| self.apply(t)).collect()))
            }
            // Unboxed products type structurally, exactly like their boxed
            // counterparts; the representation (`Repr::Product`) is carried by the
            // distinct `Type` variant. Only the lowering to Core is still a later
            // slice, so a constructed unboxed value is rejected at elaboration.
            Expr::UnboxedTuple(elems) => {
                let ts: Result<Vec<_>, _> =
                    elems.iter().map(|elem| self.synth(env, elem)).collect();
                let ts = ts?;
                Ok(Type::UnboxedTuple(
                    ts.iter().map(|t| self.apply(t)).collect(),
                ))
            }
            Expr::UnboxedRecord(fields) => {
                let mut fs = Vec::with_capacity(fields.len());
                for (name, elem) in fields {
                    let t = self.synth(env, elem)?;
                    fs.push((Sym::from(name.as_str()), self.apply(&t)));
                }
                Ok(Type::UnboxedRecord(fs))
            }
            Expr::UnboxedField(e, field) => {
                let te = self.synth(env, e)?;
                let te = self.apply(&te);
                match &te {
                    Type::UnboxedRecord(fs) => {
                        let Some(fi) = fs.iter().position(|(n, _)| n.as_str() == field) else {
                            return Err(ErrKind::UnknownField {
                                field: field.clone(),
                                ctor: te.show(),
                            }
                            .at(span)
                            .maybe_help(suggest::suggestion(
                                field,
                                fs.iter().map(|(n, _)| n.as_str()),
                            )));
                        };
                        // Record the field's position and the record arity so
                        // elaboration can lower the projection to a positional
                        // tuple `Case`.
                        self.unboxed_field.insert(id, (fi, fs.len()));
                        Ok(fs[fi].1.clone())
                    }
                    other => Err(ErrKind::FieldAccessNonRecord { ty: other.show() }.at(span)),
                }
            }
            Expr::List(elems) => {
                let ex = self.push_ex();
                for elem in elems {
                    self.check(env, elem, &Type::Exist(ex))?;
                }
                Ok(Type::Con(LIST.into(), vec![self.apply(&Type::Exist(ex))]))
            }
            Expr::FieldAccess(e, field) => {
                let te = self.synth(env, e)?;
                let te = self.apply(&te);
                let ctor_name = match &te {
                    Type::Con(n, _) => *n,
                    other => {
                        return Err(ErrKind::FieldAccessNonRecord { ty: other.show() }.at(span))
                    }
                };
                let (cname, field_ty, fi, arity) =
                    self.find_field_projection(span, ctor_name.as_str(), field, &te)?;
                if self
                    .field_res
                    .insert(
                        id,
                        FieldRef {
                            ctor: cname,
                            index: fi,
                            arity,
                        },
                    )
                    .is_some()
                {
                    return Err(TypeError::InternalInvariant {
                        msg: format!("field node {} produced duplicate resolution facts", id.0),
                    });
                }
                Ok(field_ty)
            }
            Expr::RecordCreate(ctor_name, field_exprs) => {
                self.synth_record_create(env, ctor_name, field_exprs, span)
            }
            Expr::RecordUpdate(base_expr, ctor_name, field_exprs) => {
                self.synth_record_update(env, base_expr, ctor_name, field_exprs, span)
            }
            Expr::RecordUpdatePath(base, ups) => self.update_path(env, base, ups, id, span),
            Expr::Handle(body, arms, mode) => self.synth_handle(env, body, arms, *mode, id, span),
            Expr::Mask(eff, body) => self.synth_mask(env, eff, body, span),
            Expr::Ann(inner, ann) => {
                self.check_annot_rows(ann, span)?;
                let mut var_kinds = BTreeMap::new();
                demand_var_kinds(ann, self.data, &mut var_kinds, span)?;
                let t = self.convert_annot_fresh(ann);
                self.check(env, inner, &t)?;
                Ok(self.apply(&t))
            }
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
        match self.constrained.get(&Sym::from(x)).cloned() {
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
    fn synth_handle(
        &mut self,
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
        if !self.handler_nodes.insert(id) {
            return Err(TypeError::InternalInvariant {
                msg: format!("handler node {} checked more than once", id.0),
            });
        }
        let outer_uses = mem::take(&mut self.operation_uses);
        let mut scope = Vec::new();
        let mut seen = BTreeSet::new();
        for arm in arms {
            if let HandlerArm::Op(op_name, ..) = arm {
                if let Some(info) = self.eff_ops.get(op_name).cloned() {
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
        let (body_ty, body_residual, body_row, held) =
            self.synth_handle_body(env, body, &scope, arms, mode, span)?;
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
            self.subtype(&a, &b).map_err(|e| {
                e.or(TypeError::TypeMismatch {
                    span,
                    expected: b.show(),
                    found: a.show(),
                })
            })?;
        }
        for arm in arms {
            match arm {
                HandlerArm::Return(x, arm_body) => {
                    let mut env2 = env.clone();
                    env2.insert_local(Sym::from(x), body_ty.clone());
                    self.check(&env2, arm_body, &Type::Exist(ret_ex))?;
                }
                // The cleanup clause runs after the handler has been left: it
                // sees no clause binder, answers unit, and whatever it performs
                // joins the handler's residual like any other clause. It may
                // not perform an operation that never resumes, since that
                // would abandon the cleanups still pending behind it.
                HandlerArm::Finally(arm_body) => {
                    let clause_uses = mem::take(&mut self.operation_uses);
                    self.check(env, arm_body, &Type::Unit)?;
                    let cleanup_uses = mem::replace(&mut self.operation_uses, clause_uses);
                    if let Some((op, effect)) = self.aborting_operation(&cleanup_uses) {
                        return Err(ErrKind::CleanupClauseAborts { op, effect }.at(arm_body.span));
                    }
                    self.operation_uses.merge(cleanup_uses);
                }
                HandlerArm::Op(op_name, params, k_var, arm_body) => {
                    if let Some(info) = self.eff_ops.get(op_name).cloned() {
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
                            self.ctx.push(Entry::Uni(sk));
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
                        self.precise_calls.insert(k_row, body_residual.clone());
                        let checked = self.check(&env2, arm_body, &Type::Exist(ret_ex));
                        self.precise_calls.remove(&k_row);
                        self.retire_unis(&skolems);
                        checked?;
                    } else {
                        return Err(ErrKind::UnknownEffectOp {
                            op: op_name.clone(),
                        }
                        .at(span)
                        .maybe_help(suggest::suggestion(
                            op_name,
                            self.eff_ops.keys().map(|k| names::bare_name(k)),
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
        let residual = mem::take(&mut self.operation_uses);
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
        if self.handler_residuals.insert(id, fact).is_some() {
            return Err(TypeError::InternalInvariant {
                msg: format!("handler node {} produced duplicate residual facts", id.0),
            });
        }
        self.operation_uses = outer_uses;
        self.operation_uses.merge(residual);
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
                EffectOperationUses::Known(operations) => operations
                    .iter()
                    .find_map(|op| self.eff_ops.get_key_value(&op.to_string()).and_then(never)),
                EffectOperationUses::All => self.eff_ops.iter().find_map(never),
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
                    if let Some(info) = self.eff_ops.get(op_name) {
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
                if let Some(info) = self.eff_ops.get(op_name) {
                    by_effect
                        .entry(info.effect_name)
                        .or_default()
                        .insert(op_name.as_str());
                }
            }
        }
        for (effect, handled) in &by_effect {
            let missing: Vec<&str> = self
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
    fn synth_index(
        &mut self,
        env: &Env,
        recv: &S<Expr<Core>>,
        key: &S<Expr<Core>>,
        span: Span,
    ) -> Result<Type, TypeError> {
        let recv_ty = self.synth(env, recv)?;
        let recv_ty = self.apply(&recv_ty);
        let fail = EffRow::singleton(Sym::from(names::FAIL_EFFECT));
        self.note_opaque_row(&fail);
        self.absorb_row(&fail).map_err(|e| e.at(span))?;
        if let Some((kty, elem, _)) = index_container(&recv_ty) {
            self.check(env, key, &kty)?;
            Ok(self.apply(&elem))
        } else if matches!(recv_ty, Type::Exist(_)) {
            let key_ty = self.synth(env, key)?;
            let result = self.push_ex();
            self.index_ops.push(IndexOp {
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

    // `recv[key] := val`: a total in-place write returning the container. Same
    // eager/deferred split as `synth_index`; only `Array`/`HashMap` are writable.
    fn synth_index_set(
        &mut self,
        env: &Env,
        recv: &S<Expr<Core>>,
        key: &S<Expr<Core>>,
        val: &S<Expr<Core>>,
        span: Span,
    ) -> Result<Type, TypeError> {
        let recv_ty = self.synth(env, recv)?;
        let recv_ty = self.apply(&recv_ty);
        match index_container(&recv_ty) {
            Some((kty, elem, true)) => {
                self.check(env, key, &kty)?;
                let elem = self.apply(&elem);
                self.check(env, val, &elem)?;
                Ok(recv_ty)
            }
            None if matches!(recv_ty, Type::Exist(_)) => {
                let key_ty = self.synth(env, key)?;
                let val_ty = self.synth(env, val)?;
                let result = self.push_ex();
                self.index_ops.push(IndexOp {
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

    fn app_synth(
        &mut self,
        env: &Env,
        fty: &Type,
        args: &[S<Expr<Core>>],
        span: Span,
    ) -> Result<Type, TypeError> {
        self.app_synth_with_uses(env, fty, args, span, None, None)
    }

    fn app_synth_with_uses(
        &mut self,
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
                self.app_synth_with_uses(env, &b2, args, span, precise, expected)
            }
            Type::RowForall(n, b) => {
                let r = self.push_ex_row();
                let b2 = b.subst_row_var(*n, &EffRow::Exist(r));
                self.app_synth_with_uses(env, &b2, args, span, precise, expected)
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
                self.app_synth_with_uses(env, inner, args, span, precise, expected)
            }
            Type::Exist(a) => {
                let ret = self.fresh_id();
                let row = self.fresh_id();
                let arg_exs: Vec<u32> = args.iter().map(|_| self.fresh_id()).collect();
                self.articulate(*a, &arg_exs, row, ret)
                    .map_err(|e| e.at(span))?;
                for (ex, arg) in arg_exs.iter().zip(args) {
                    self.check(env, arg, &Type::Exist(*ex))?;
                }
                // Applying a function value performs its effects: fold the
                // still-unknown callee row into the ambient obligation.
                if let Some(uses) = precise {
                    self.operation_uses.merge(uses.clone());
                } else {
                    self.note_opaque_row(&EffRow::Exist(row));
                }
                self.absorb_row(&EffRow::Exist(row))
                    .map_err(|e| e.at(span))?;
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
                        self.subtype(&got, &want).map_err(|e| {
                            e.or(TypeError::TypeMismatch {
                                span,
                                expected: want.show(),
                                found: got.show(),
                            })
                        })?;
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
                        self.check(env, arg, &d)?;
                    }
                }
                if args.len() == doms.len() {
                    self.link_row(eff, span)?;
                    // The callee's effects become the caller's: fold its row
                    // into the ambient obligation (open-row dedups, and a
                    // flexible callee tail propagates as a row variable).
                    if let Some(uses) = precise {
                        self.operation_uses.merge(uses.clone());
                    } else {
                        self.note_opaque_row(eff);
                    }
                    self.absorb_row(eff).map_err(|e| e.at(span))?;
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
    fn synth_print(
        &mut self,
        env: &Env,
        f: &S<Expr<Core>>,
        arg: &S<Expr<Core>>,
        span: Span,
    ) -> Result<Type, TypeError> {
        let scheme = self.synth(env, f)?;
        let scheme = self.apply(&scheme);
        let Type::Forall(n, body) = &scheme else {
            return self.app_synth(env, &scheme, slice::from_ref(arg), span);
        };
        let ex = self.push_ex();
        let fun = body.subst_var(*n, &Type::Exist(ex));
        let res = self.app_synth(env, &fun, slice::from_ref(arg), span)?;
        let at = self.apply(&Type::Exist(ex));
        let mut vars = BTreeSet::new();
        collect_type_vars(&at, &mut vars);
        if !vars.is_empty() {
            self.wanted.push(Wanted {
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
            let Some((_, args)) = self.row_ctx.iter().rev().find(|(n, _)| *n == l.name) else {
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
        let existing_tail = self.cur_row.as_ref().map(|s| s.tail);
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
        self.eff_ops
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
    fn synth_mask(
        &mut self,
        env: &Env,
        eff: &str,
        body: &S<Expr<Core>>,
        span: Span,
    ) -> Result<Type, TypeError> {
        let eff_sym = Sym::from(eff);
        if !self.eff_ops.values().any(|i| i.effect_name == eff_sym)
            && !super::env::is_builtin_effect(eff)
        {
            return Err(ErrKind::UnknownEffectInMask {
                eff: eff.to_string(),
            }
            .at(span));
        }
        let body_row = self.push_ex_row();
        let prefix = self
            .cur_row
            .as_ref()
            .map_or_else(Vec::new, |s| s.prefix.clone());
        let saved_row = self.cur_row.replace(RowScope {
            tail: body_row,
            prefix,
            expected: EffRow::Exist(body_row),
            outer: self.enclosing_tails(),
        });
        let outer_uses = mem::take(&mut self.operation_uses);
        let body_ty = self.synth(env, body);
        let mut body_uses = mem::take(&mut self.operation_uses);
        self.operation_uses = outer_uses;
        self.cur_row = saved_row;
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
        self.operation_uses.merge(body_uses);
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
            let row = self.apply_row(&EffRow::Exist(body_row));
            let &EffRow::Exist(tail) = row.tail() else {
                return Ok(opened);
            };
            if row.label_names().contains(&name) || !self.only_an_input(tail) {
                continue;
            }
            let args = scope
                .iter()
                .find(|(n, _)| *n == name)
                .map_or_else(Vec::new, |(_, args)| args.clone());
            self.rewrite_row(&row, &Label { name, args })?;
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
                self.eff_ops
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

    // A forwarding clause can expose an extra handler to an input action.
    // Do not open a local accumulator (for example a comprehension's Emit)
    // this way. Its tail can be tied back to the clause itself. Look through
    // the deferred discharges of inner handlers before testing the input.
    fn input_action(&self, body_row: u32) -> bool {
        let Some(me) = &self.cur_self else {
            return false;
        };
        let mut rows = BTreeSet::from([body_row]);
        for pending in self.pending_residuals.iter().rev() {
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
        let produced = self.cur_self.as_ref().is_some_and(|me| {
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
    fn synth_handle_body(
        &mut self,
        env: &Env,
        body: &S<Expr<Core>>,
        scope: &[(Sym, Vec<Type>)],
        arms: &[HandlerArm<Core>],
        mode: HandlerMode,
        span: Span,
    ) -> Result<(Type, OperationUses, u32, Option<EffRow>), TypeError> {
        let handler_uses = mem::take(&mut self.operation_uses);
        let body_row = self.push_ex_row();
        // A handler scopes a fresh ambient tail for its body but keeps the
        // enclosing fixed prefix.
        let prefix = self
            .cur_row
            .as_ref()
            .map_or_else(Vec::new, |s| s.prefix.clone());
        let saved_row = self.cur_row.replace(RowScope {
            tail: body_row,
            prefix,
            expected: EffRow::Exist(body_row),
            outer: self.enclosing_tails(),
        });
        // This handler joins the active stack while its body is checked, so a
        // `mask` inside the body can find it and tunnel an effect past it.
        let handled: BTreeSet<Sym> = arms
            .iter()
            .filter_map(|a| match a {
                HandlerArm::Op(op, ..) => self.eff_ops.get(op).map(|i| i.effect_name),
                _ => None,
            })
            .collect();
        self.handler_stack.push(HandlerFrame {
            handled,
            exhaustive: mode == HandlerMode::Exhaustive,
        });
        let body_ty = self.in_row_scope(scope, |tc| tc.synth(env, body));
        let frame = self.handler_stack.pop().expect("handler frame");
        self.cur_row = saved_row;
        let mut body_uses = mem::take(&mut self.operation_uses);
        self.operation_uses = handler_uses;
        let body_ty = self.apply(&body_ty?);
        let owned = mode == HandlerMode::Exhaustive
            && (!self.forwards(env, arms, &frame.handled)
                || frame.handled.iter().all(|effect| {
                    self.handler_stack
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
        self.operation_uses.merge(residual.clone());
        Ok((body_ty, residual, body_row, held))
    }
}

// Whether row existential `x` occurs in `ty` where the type's holder receives it:
// a result, a latent row it performs, or anywhere variance is not tracked (a
// constructor argument is treated as both directions). A parameter flips the
// direction, so a row only an argument performs is not produced.
fn produces(ty: &Type, x: u32, positive: bool) -> bool {
    match ty {
        Type::Fun(params, row, ret) => {
            params.iter().any(|p| produces(p, x, !positive))
                || (positive && mentions_row(row, x))
                || produces(ret, x, positive)
        }
        Type::Forall(_, t) | Type::RowForall(_, t) | Type::OrNull(t) | Type::Coeffect(t, _) => {
            produces(t, x, positive)
        }
        other => {
            let mut fv = BTreeSet::new();
            other.free_exist_row(&mut fv);
            fv.contains(&x)
        }
    }
}

// Every effect label named anywhere in `ty`.
fn row_labels(ty: &Type, acc: &mut BTreeSet<Sym>) {
    let row = |r: &EffRow, acc: &mut BTreeSet<Sym>| {
        acc.extend(r.label_names());
        r.for_each_arg(&mut |a| row_labels(a, acc));
    };
    match ty {
        Type::Fun(ps, r, ret) => {
            for p in ps {
                row_labels(p, acc);
            }
            row(r, acc);
            row_labels(ret, acc);
        }
        Type::Row(r) => row(r, acc),
        Type::Forall(_, t) | Type::RowForall(_, t) | Type::OrNull(t) | Type::Coeffect(t, _) => {
            row_labels(t, acc);
        }
        Type::Con(_, ts) | Type::Tuple(ts) | Type::UnboxedTuple(ts) => {
            for t in ts {
                row_labels(t, acc);
            }
        }
        Type::UnboxedRecord(fs) => fs.iter().for_each(|(_, t)| row_labels(t, acc)),
        Type::App(h, a) => {
            row_labels(h, acc);
            row_labels(a, acc);
        }
        _ => {}
    }
}

fn mentions_row(row: &EffRow, x: u32) -> bool {
    let mut fv = BTreeSet::new();
    row.free_exist_row(&mut fv);
    fv.contains(&x)
}

// For a known indexable container head, the (expected key type, element type,
// writable) triple; `None` for any other (or not-yet-resolved) type. `Array`/
// `HashMap` are writable; `List`/`String` are read-only.
pub(super) fn index_container(ty: &Type) -> Option<(Type, Type, bool)> {
    Indexable::classify(ty).map(|kind| kind.signature(ty))
}
