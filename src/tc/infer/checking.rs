//! The checking rules: one function per rule that holds an expression to an
//! expected type.

use std::mem;

use marginalia::Span;
use prism_common::worklist::{Descend, Stk};

use super::{
    ast, Core, EffRow, Entry, Env, Expr, Mode, RowScope, Rule, RuleIn, Sym, Tc, Type, TypeError,
    Wanted, NUM_CLASS, S,
};

impl Tc<'_> {
    // A list literal against `Vec` takes its length from the literal's own element
    // count, so `[1, 2, 3]` fills a `Vec(Int, 3)` position with no construction
    // function in sight. Decided here rather than in an arm below, because the
    // expected type is what decides it and a guard cannot bind what an arm needs.
    pub(super) async fn check_indexed_list(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        elems: &[S<Expr<Core>>],
        args: &[Type],
        shape: (usize, usize, Sym),
    ) -> Result<Rule, TypeError> {
        let (elem_i, nat_i, ctor) = shape;
        let (id, span) = (e.id, e.span);
        let elem_ty = self.apply(&args[elem_i]);
        for elem in elems {
            self.check_child(stk, env, elem, &elem_ty).await?;
        }
        // The dimension is unified rather than merely compared, so a literal against
        // a variable length solves it, a clash names both lengths, and a rigid length
        // is refused rather than forced.
        let want = self.apply(&args[nat_i]);
        let got = Type::Nat(u64::try_from(elems.len()).unwrap_or(u64::MAX));
        self.subtype_at(&got, &want, span)?;
        // Elaboration cannot see the expected type, so the constructor it wraps the
        // element chain in is recorded against this node.
        self.module.shape_indexed.insert(id, ctor);
        Ok(Rule::List)
    }

    pub(super) fn check_hole(&mut self, env: &Env, e: &S<Expr<Core>>, name: &str, ty: &Type) {
        let (id, span) = (e.id, e.span);
        self.record_hole(env, name, span, ty.clone());
        self.decl.pending.push((id, ty.clone()));
    }

    pub(super) async fn check_forall(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        n: &Sym,
        b: &Type,
    ) -> Result<Rule, TypeError> {
        let span = e.span;
        // Skolemize with a fresh identity rendering as `n`: nested
        // same-name `forall` binders get distinct context entries.
        let sk = Sym::fresh_named(*n);
        let b1 = b.subst_var(*n, &Type::Var(sk));
        self.decl.ctx.push(Entry::Uni(sk));
        self.check_child(stk, env, e, &b1).await?;
        self.drop_uni(sk).map_err(|err| err.at(span))?;
        Ok(Rule::Forall)
    }

    pub(super) async fn check_row_forall(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        n: &Sym,
        b: &Type,
    ) -> Result<Rule, TypeError> {
        let span = e.span;
        let sk = Sym::fresh_named(*n);
        let b1 = b.subst_row_var(*n, &EffRow::Var(sk));
        self.decl.ctx.push(Entry::RowUni(sk));
        self.check_child(stk, env, e, &b1).await?;
        self.drop_row_uni(sk).map_err(|err| err.at(span))?;
        Ok(Rule::RowForall)
    }

    #[allow(clippy::too_many_arguments)] // The stack is an explicit continuation parameter.
    pub(super) async fn check_lam(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        ps: &[ast::Param<Core>],
        body: &S<Expr<Core>>,
        doms: &[Type],
        eff: &EffRow,
        ret: &Type,
        span: Span,
    ) -> Result<Rule, TypeError> {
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
                    self.subtype_at(&d, &ann, span)?;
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
        let propagate_latent_uses =
            self.expr.cur_row.as_ref().is_some_and(
                |scope| matches!(eff.tail(), EffRow::Exist(row) if *row == scope.tail),
            );
        // Constructing a lambda does not perform its body's operations.
        // Keep their effect-label row on the arrow, but delimit the
        // operation-local accumulator just as the row scope is delimited.
        // The exception is a thunk row explicitly tied to the ambient by
        // an operation signature (`fork`-style): invoking that operation
        // may run the thunk, so those uses belong to the perform site.
        let (expected, outer) = (eff.clone(), self.enclosing_tails());
        let scope = RowScope {
            tail,
            prefix,
            expected,
            outer,
        };
        let outer_uses = mem::take(&mut self.expr.operation_uses);
        let checked = self.check_in_row(stk, scope, &env2, body, ret).await;
        let latent_uses = mem::replace(&mut self.expr.operation_uses, outer_uses);
        if propagate_latent_uses {
            self.expr.operation_uses.merge(latent_uses);
        }
        checked?;
        if let Some(closed) = closed {
            self.unify_row(&EffRow::Exist(tail), &closed)
                .map_err(|e| e.at(span))?;
        }
        Ok(Rule::Lam)
    }

    pub(super) async fn check_let(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        ty: &Type,
    ) -> Result<Rule, TypeError> {
        let (scope, tail) = self.bind_lets(stk, env, e, |_| {}).await?;
        self.check_child(stk, &scope, tail, ty).await?;
        Ok(Rule::Let)
    }

    pub(super) async fn check_match(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        s: &S<Expr<Core>>,
        arms: &[ast::Arm<Core>],
        ty: &Type,
        span: Span,
    ) -> Result<Rule, TypeError> {
        let ts = self.synth_child(stk, env, s).await?;
        let ts = self.apply(&ts);
        for arm in arms {
            let env2 = self.check_pat(env, &arm.pat, &ts)?;
            if let Some(g) = &arm.guard {
                self.check_child(stk, &env2, g, &Type::Bool).await?;
            }
            self.check_child(stk, &env2, &arm.body, ty).await?;
        }
        self.check_coverage(arms, span).map(|()| Rule::Match)
    }

    pub(super) async fn check_tuple(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        elems: &[S<Expr<Core>>],
        tys: &[Type],
    ) -> Result<Rule, TypeError> {
        for (elem, t) in elems.iter().zip(tys) {
            let t = self.apply(t);
            self.check_child(stk, env, elem, &t).await?;
        }
        Ok(Rule::Tuple)
    }

    // A list literal against a known `List(T)` pushes `T` into each
    // element, so the tower's polymorphic literals reach through the
    // aggregate: `[1, 2, 3] : List(I64)` needs no per-element suffix, the
    // elements adopting `I64` exactly as a bare `1` in `I64` position does.
    pub(super) async fn check_list(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        elems: &[S<Expr<Core>>],
        args: &[Type],
    ) -> Result<Rule, TypeError> {
        let elem_ty = self.apply(&args[0]);
        for elem in elems {
            self.check_child(stk, env, elem, &elem_ty).await?;
        }
        Ok(Rule::List)
    }

    pub(super) fn check_int(
        &mut self,
        e: &S<Expr<Core>>,
        lit: &ast::IntLit,
        ty: &Type,
    ) -> Result<Rule, TypeError> {
        let (id, span) = (e.id, e.span);
        Self::lit_range(lit, ty, span)?;
        self.module.fixed.insert(id, ty.clone());
        Ok(Rule::Int)
    }

    // A bare integer literal adopts a `Float` expected type (the tower's
    // polymorphic literals: `let x : Float = 1` needs no `.0`), and so
    // does its negation. The elaborator reads the recorded lane and emits
    // a float constant, minus folded in, so no runtime conversion
    // survives. A suffixed literal stays its own lane and falls through
    // to the mismatch below.
    pub(super) fn check_float_lit(&mut self, e: &S<Expr<Core>>, ty: &Type) {
        let id = e.id;
        self.module.fixed.insert(id, ty.clone());
    }

    // A bare integer literal at a `Num`-polymorphic type (a rigid variable
    // carrying a `Num` constraint in scope): raise the obligation on the
    // literal node so it elaborates through `from_int` at the resolved
    // lane. This is what lets generic `given Num(a)` code write `x + 1`,
    // and `x + -1` with the exact negative literal injected the same way.
    // Restricted to a variable that is actually `Num`-constrained, so a
    // literal against an unconstrained rigid variable stays the mismatch it
    // was (the signature promised nothing numeric about it).
    pub(super) fn check_num_lit(&mut self, e: &S<Expr<Core>>, ty: &Type) {
        let (id, span) = (e.id, e.span);
        self.decl.wanted.push(Wanted {
            id,
            span,
            items: vec![(NUM_CLASS.into(), ty.clone(), None)],
        });
    }

    // `-5` takes a fixed-width lane from context like `5`, but only the
    // signed one: `U64` is unsigned, and the magnitude checked is the
    // negated value so the I64 minimum is admissible.
    pub(super) fn check_neg_lit(
        &mut self,
        e: &S<Expr<Core>>,
        inner: &S<Expr<Core>>,
        ty: &Type,
    ) -> Result<Rule, TypeError> {
        let (id, span) = (e.id, e.span);
        if *ty == Type::U64 {
            return Err(Self::neg_unsigned(span));
        }
        let lit = Self::bare_int_lit(inner).expect("guarded by is_some");
        let negated = ast::IntLit {
            value: -lit.value.clone(),
            suffix: ast::Suffix::None,
        };
        Self::lit_range(&negated, ty, span)?;
        self.module.fixed.insert(id, ty.clone());
        Ok(Rule::Neg)
    }

    pub(super) async fn check_sub(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        ty: &Type,
    ) -> Result<Rule, TypeError> {
        let span = e.span;
        let mode = Mode::Synth(Some(ty));
        let at = RuleIn { env, expr: e, mode };
        let a = stk.descend(|stk| self.apply_rule(stk, at)).await?.ty;
        let a = self.apply(&a);
        let b = self.apply(ty);
        self.subtype_at(&a, &b, span)?;
        Ok(Rule::Sub)
    }
}
