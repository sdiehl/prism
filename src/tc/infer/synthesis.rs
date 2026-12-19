//! The synthesis rules whose bodies are not shared with another form: one
//! function per expression form that produces a type.

use std::mem;

use marginalia::Span;
use prism_common::worklist::{try_map, Stk};

use super::{
    ast, kw, names, same_modulo_latent_row, suggest, ConstrainedScheme, Core, EffRow, Env, ErrKind,
    Expr, FieldRef, NodeId, OperationUses, RowScope, Sym, Tc, Type, TypeError, Wanted, LIST,
    OUTPUT_BUILTINS, S, SHOW_CLASS,
};

impl Tc<'_> {
    pub(super) fn synth_int(
        &mut self,
        e: &S<Expr<Core>>,
        lit: &ast::IntLit,
    ) -> Result<Type, TypeError> {
        let (id, span) = (e.id, e.span);
        let ty = match lit.suffix {
            ast::Suffix::None => return Ok(Type::Int),
            ast::Suffix::I64 => Type::I64,
            ast::Suffix::U64 => Type::U64,
        };
        Self::lit_range(lit, &ty, span)?;
        self.module.fixed.insert(id, ty.clone());
        Ok(ty)
    }

    pub(super) fn synth_hole(&mut self, env: &Env, name: &str, span: Span) -> Type {
        let ty = Type::Exist(self.push_ex());
        self.record_hole(env, name, span, ty.clone());
        ty
    }

    // `Null` is the null word for any element, so it takes a fresh element
    // existential that later unification pins from context. It is always
    // sound (it carries no `a`), so it records no `or_null_sites` entry.
    pub(super) fn synth_null(&mut self, id: NodeId) -> Type {
        let ty = Type::OrNull(Box::new(Type::Exist(self.push_ex())));
        self.module.fixed.insert(id, ty.clone());
        ty
    }

    pub(super) fn synth_var(
        &mut self,
        env: &Env,
        e: &S<Expr<Core>>,
        x: &String,
    ) -> Result<Type, TypeError> {
        let (id, span) = (e.id, e.span);
        let t = env.get(&Sym::from(x)).cloned().ok_or_else(|| {
            ErrKind::UnboundVar { name: x.clone() }
                .at(span)
                .maybe_help(suggest::suggestion(
                    x,
                    env.keys().map(|k| names::bare_name(k.as_str())),
                ))
        })?;
        if let Some(ConstrainedScheme {
            scheme,
            constraints: cs,
        }) = self.module.constrained.get(&Sym::from(x)).cloned()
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
        if let Some(s) = &self.decl.cur_self {
            if *x == s.name && t == s.self_ty && !s.constraints.is_empty() {
                let items = s
                    .constraints
                    .clone()
                    .into_iter()
                    .map(|(class, cty)| (class, cty, None))
                    .collect();
                self.decl.wanted.push(Wanted { id, span, items });
            }
        }
        Ok(t)
    }

    pub(super) async fn synth_let(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
    ) -> Result<Type, TypeError> {
        let mut nested = Vec::new();
        let (scope, tail) = self.bind_lets(stk, env, e, |id| nested.push(id)).await?;
        let result = self.synth_child(stk, &scope, tail).await?;
        // The outer node is recorded where its rule is applied. Preserve the
        // postorder of the intermediate nodes for checked HIR.
        self.decl
            .pending
            .extend(nested.into_iter().rev().map(|id| (id, result.clone())));
        Ok(result)
    }

    pub(super) async fn synth_lam(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        ps: &[ast::Param<Core>],
        body: &S<Expr<Core>>,
        span: Span,
    ) -> Result<Type, TypeError> {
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
        let scope = RowScope {
            tail: row,
            prefix: Vec::new(),
            expected: EffRow::Exist(row),
            outer: self.enclosing_tails(),
        };
        let ret_ty = Type::Exist(ret);
        let outer_uses = mem::take(&mut self.expr.operation_uses);
        let checked = self.check_in_row(stk, scope, &env2, body, &ret_ty).await;
        self.expr.operation_uses = outer_uses;
        checked?;
        Ok(self.apply(&Type::fun_eff(doms, EffRow::Exist(row), Type::Exist(ret))))
    }

    pub(super) async fn synth_call(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        f: &S<Expr<Core>>,
        args: &[S<Expr<Core>>],
        expected: Option<&Type>,
    ) -> Result<Type, TypeError> {
        let (id, span) = (e.id, e.span);
        if let Expr::Var(x) = &f.node {
            // `This(e)` builds a non-allocating nullable from `e`. The
            // element type is `e`'s type; its non-null soundness is checked
            // after inference (`or_null_sites`), so `This` is held to the
            // same rule as a written `OrNull(a)` even with no annotation.
            if x == kw::CTOR_THIS {
                let [arg] = args else {
                    return Err(ErrKind::UnboundVar {
                        name: format!("This takes exactly one argument, given {}", args.len()),
                    }
                    .at(span));
                };
                let elem = self.synth_child(stk, env, arg).await?;
                self.module.or_null_sites.push((span, elem.clone()));
                let ty = Type::OrNull(Box::new(elem));
                self.module.fixed.insert(id, ty.clone());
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
                && self.session.classes.contains_key(&Sym::from(SHOW_CLASS))
            {
                return self.synth_print(stk, env, f, &args[0], span).await;
            }
            if let Some(info) = self.session.eff_ops.get(x).cloned() {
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
                    self.synth_child(stk, env, f).await?;
                    let fty = self.perform_ty(&info, span)?;
                    let mut direct = OperationUses::default();
                    direct.insert(info.effect_name, Sym::from(x));
                    let result = self
                        .app_synth_with_uses(stk, env, &fty, args, span, Some(&direct), expected)
                        .await;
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
        self.synth_app(stk, env, f, args, span, expected).await
    }

    pub(super) async fn synth_match(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        s: &S<Expr<Core>>,
        arms: &[ast::Arm<Core>],
        span: Span,
    ) -> Result<Type, TypeError> {
        let ts = self.synth_child(stk, env, s).await?;
        let ts = self.apply(&ts);
        let ret = self.push_ex();
        for arm in arms {
            let env2 = self.check_pat(env, &arm.pat, &ts)?;
            if let Some(g) = &arm.guard {
                self.check_child(stk, &env2, g, &Type::Bool).await?;
            }
            self.check_child(stk, &env2, &arm.body, &Type::Exist(ret))
                .await?;
        }
        self.check_coverage(arms, span)?;
        Ok(self.apply(&Type::Exist(ret)))
    }

    // Unboxed products type structurally, exactly like their boxed
    // counterparts; the representation (`Repr::Product`) is carried by the
    // distinct `Type` variant. Only the lowering to Core is still a later
    // slice, so a constructed unboxed value is rejected at elaboration.
    pub(super) async fn synth_tuple(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        elems: &[S<Expr<Core>>],
    ) -> Result<Type, TypeError> {
        let ts = try_map(elems, async |elem| self.synth_child(stk, env, elem).await).await?;
        let ts = ts.iter().map(|t| self.apply(t)).collect();
        let boxed = matches!(e.node, Expr::Tuple(_));
        Ok(if boxed {
            Type::Tuple(ts)
        } else {
            Type::UnboxedTuple(ts)
        })
    }

    pub(super) async fn synth_unboxed_record(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        fields: &[(String, S<Expr<Core>>)],
    ) -> Result<Type, TypeError> {
        let mut fs = Vec::with_capacity(fields.len());
        for (name, elem) in fields {
            let t = self.synth_child(stk, env, elem).await?;
            fs.push((Sym::from(name.as_str()), self.apply(&t)));
        }
        Ok(Type::UnboxedRecord(fs))
    }

    pub(super) async fn synth_unboxed_field(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        field: &String,
        id: NodeId,
        span: Span,
    ) -> Result<Type, TypeError> {
        let te = self.synth_child(stk, env, e).await?;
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
                self.module.unboxed_field.insert(id, (fi, fs.len()));
                Ok(fs[fi].1.clone())
            }
            other => Err(ErrKind::FieldAccessNonRecord { ty: other.show() }.at(span)),
        }
    }

    pub(super) async fn synth_list(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        elems: &[S<Expr<Core>>],
    ) -> Result<Type, TypeError> {
        let ex = self.push_ex();
        for elem in elems {
            self.check_child(stk, env, elem, &Type::Exist(ex)).await?;
        }
        Ok(Type::Con(LIST.into(), vec![self.apply(&Type::Exist(ex))]))
    }

    pub(super) async fn synth_field_access(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        e: &S<Expr<Core>>,
        field: &str,
        id: NodeId,
        span: Span,
    ) -> Result<Type, TypeError> {
        let te = self.synth_child(stk, env, e).await?;
        let te = self.apply(&te);
        let ctor_name = match &te {
            Type::Con(n, _) => *n,
            other => return Err(ErrKind::FieldAccessNonRecord { ty: other.show() }.at(span)),
        };
        let (cname, field_ty, fi, arity) =
            self.find_field_projection(span, ctor_name.as_str(), field, &te)?;
        let (ctor, index) = (cname, fi);
        let fact = FieldRef { ctor, index, arity };
        if self.module.field_res.insert(id, fact).is_some() {
            return Err(TypeError::InternalInvariant {
                msg: format!("field node {} produced duplicate resolution facts", id.0),
            });
        }
        Ok(field_ty)
    }

    pub(super) async fn synth_ann(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        inner: &S<Expr<Core>>,
        ann: &ast::Ty,
        span: Span,
    ) -> Result<Type, TypeError> {
        let t = self.annot(ann, span)?;
        self.check_child(stk, env, inner, &t).await?;
        Ok(self.apply(&t))
    }
}
