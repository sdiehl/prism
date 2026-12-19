//! Record construction, projection and functional update.

use super::{
    unboxed_unsupported, wrap_binds, BTreeMap, Chain, Comp, CorePat, CorePhase, CtorInfo, Elab,
    Error, Expr, FieldRef, Locals, NodeId, NodeRes, PathOp, PathStep, PathTerm, Span, Sym, Value,
    S,
};
use prism_common::worklist::{Descend, Stk};

type Fields = [(String, S<Expr<CorePhase>>)];

impl Elab<'_> {
    // Generate names in source order. Construction binds in declaration order,
    // while updates evaluate the base first and bind replacements in source order.
    async fn record_fields(
        &mut self,
        stk: &mut Stk,
        info: &CtorInfo,
        fields: &Fields,
        locals: &Locals,
        mut bind: impl FnMut(usize, Comp, String),
    ) -> Result<(), Error> {
        for (name, expr) in fields {
            if let Some(index) = info.fields.iter().position(|field| field.as_str() == name) {
                let value = self.elab_child(stk, expr, locals).await?;
                bind(index, value, self.fresh());
            }
        }
        Ok(())
    }

    pub(super) async fn elab_record(
        &mut self,
        stk: &mut Stk,
        name: &str,
        fields: &Fields,
        locals: &Locals,
    ) -> Result<Comp, Error> {
        let Some(info) = self.ctors.get(name) else {
            return Ok(Comp::Error(Value::Str(format!("unknown record {name}"))));
        };
        let mut ordered = vec![None; info.args.len()];
        self.record_fields(stk, info, fields, locals, |index, value, var| {
            ordered[index] = Some((value, var));
        })
        .await?;
        let mut binds = Vec::new();
        let mut arguments = Vec::new();
        for field in ordered {
            let (value, var) = field.ok_or_else(|| {
                Error::InternalInvariant(format!("missing field in record {name}"))
            })?;
            arguments.push(Value::Var(Sym::from(&var)));
            binds.push((value, var));
        }
        Ok(wrap_binds(
            binds,
            Comp::Return(Value::Ctor(name.into(), info.tag, arguments)),
        ))
    }

    pub(super) async fn elab_record_update(
        &mut self,
        stk: &mut Stk,
        base: &S<Expr<CorePhase>>,
        name: &str,
        fields: &Fields,
        locals: &Locals,
    ) -> Result<Comp, Error> {
        let Some(info) = self.ctors.get(name) else {
            return Ok(Comp::Error(Value::Str(format!("unknown record {name}"))));
        };
        let base = self.elab_child(stk, base, locals).await?;
        let scrut = Sym::from(self.fresh());
        let arity = info.args.len();
        let mut vars: Vec<_> = (0..arity).map(|_| self.fresh()).collect();
        let mut binds = Vec::new();
        for (index, var) in vars.iter().enumerate() {
            let extract =
                Self::extract_field_of(Value::Var(scrut), name, index, arity, var.clone());
            binds.push((extract, var.clone()));
        }
        self.record_fields(stk, info, fields, locals, |index, value, var| {
            vars[index].clone_from(&var);
            binds.push((value, var));
        })
        .await?;
        let arguments = vars.into_iter().map(|v| Value::Var(v.into())).collect();
        let body = Comp::Return(Value::Ctor(name.into(), info.tag, arguments));
        Ok(Comp::Bind(
            Box::new(base),
            scrut,
            Box::new(wrap_binds(binds, body)),
        ))
    }

    fn extract_field_of(scrut: Value, ctor: &str, fi: usize, n: usize, out: String) -> Comp {
        let binders = (0..n).map(|j| (j == fi).then(|| Sym::from(&out))).collect();
        let pat = CorePat::Ctor(Sym::from(ctor), binders);
        Comp::Case(scrut, vec![(pat, Comp::Return(Value::Var(out.into())))])
    }

    pub(super) async fn field_access(
        &mut self,
        stk: &mut Stk,
        id: NodeId,
        recv: &S<Expr<CorePhase>>,
        field: &str,
        locals: &Locals,
    ) -> Result<Comp, Error> {
        let ce = self.elab_child(stk, recv, locals).await?;
        let ve = self.fresh();
        let vf = self.fresh();
        let Some(NodeRes::Field(field_ref)) = self.hir.res(id) else {
            return Err(Error::InternalInvariant(format!(
                "missing checked resolution for field `{field}` at node {}",
                id.0
            )));
        };
        let extract = Self::extract_field_of(
            Value::Var(ve.clone().into()),
            &field_ref.ctor,
            field_ref.index,
            field_ref.arity,
            vf,
        );
        Ok(Comp::Bind(Box::new(ce), ve.into(), Box::new(extract)))
    }

    // Project the `fi`-th component out of a positional product (an unboxed record
    // lowered to a tuple). A `Case` binding only that field and returning it
    // reuses the product-destructuring RC and pattern machinery, so the projection
    // is refcount-balanced by construction (the unbound fields drop, the bound one
    // transfers out) exactly as a `let (_, x, _) = t` would be.
    fn extract_tuple_field_of(scrut: Value, fi: usize, n: usize, out: String) -> Comp {
        let binders = (0..n).map(|j| (j == fi).then(|| Sym::from(&out))).collect();
        let pat = CorePat::Tuple(binders);
        Comp::Case(scrut, vec![(pat, Comp::Return(Value::Var(out.into())))])
    }

    // An unboxed record lowers to a positional unboxed tuple in its type's field
    // order (which its value always matches, since record types unify only at the
    // same field order). Field names are erased into positions; projection
    // recovers them by index.
    pub(super) async fn elab_unboxed_record(
        &mut self,
        stk: &mut Stk,
        fields: &[(String, S<Expr<CorePhase>>)],
        locals: &Locals,
    ) -> Result<Comp, Error> {
        let mut binds = Vec::new();
        let mut arguments = Vec::new();
        for (_, elem) in fields {
            let c = self.elab_child(stk, elem, locals).await?;
            let v = self.fresh();
            binds.push((c, v.clone()));
            arguments.push(Value::Var(v.into()));
        }
        Ok(wrap_binds(
            binds,
            Comp::Return(Value::UnboxedTuple(arguments)),
        ))
    }

    // Field projection is a positional tuple `Case`: the type checker resolved the
    // field to its index (the HIR's recorded resolution), so this reuses product
    // destructuring and its refcount handling.
    pub(super) async fn elab_unboxed_field(
        &mut self,
        stk: &mut Stk,
        id: NodeId,
        recv: &S<Expr<CorePhase>>,
        span: Span,
        locals: &Locals,
    ) -> Result<Comp, Error> {
        let Some(&NodeRes::UnboxedField(fi, n)) = self.hir.res(id) else {
            return Err(unboxed_unsupported(span));
        };
        let ce = self.elab_child(stk, recv, locals).await?;
        let ve = self.fresh();
        let vf = self.fresh();
        let extract = Self::extract_tuple_field_of(Value::Var(ve.clone().into()), fi, n, vf);
        Ok(Comp::Bind(Box::new(ce), ve.into(), Box::new(extract)))
    }

    // Nested rebuild along each path: one single-arm Case per level, each arm
    // ending in Return(Ctor), the exact shape the reuse analysis rewrites to
    // in-place mutation when the spine is uniquely owned.
    pub(super) async fn elab_update_path(
        &mut self,
        stk: &mut Stk,
        id: NodeId,
        base_expr: &S<Expr<CorePhase>>,
        ups: &[(Vec<PathStep<CorePhase>>, PathOp<CorePhase>)],
        locals: &Locals,
    ) -> Result<Comp, Error> {
        let Some(NodeRes::Paths(chains)) = self.hir.res(id) else {
            return Err(Error::InternalInvariant(format!(
                "missing checked update-path resolution for node {}",
                id.0
            )));
        };
        let chains = chains.clone();
        let base_comp = self.elab_child(stk, base_expr, locals).await?;
        let bv = self.fresh();
        let mut binds = Vec::new();
        let mut items = Vec::new();
        for ((_, op), chain) in ups.iter().zip(chains) {
            let c = self.elab_child(stk, op.expr(), locals).await?;
            let v = self.fresh();
            binds.push((c, v.clone()));
            let val = Value::Var(v.into());
            let term = match op {
                PathOp::Set(_) => PathTerm::Set(val),
                PathOp::Modify(_) => PathTerm::Modify(val),
            };
            items.push((chain, term));
        }
        let rebuilt = wrap_binds(binds, self.rebuild_path(stk, &bv, items).await?);
        Ok(Comp::Bind(
            Box::new(base_comp),
            bv.into(),
            Box::new(rebuilt),
        ))
    }

    // One Case per level: bind every field, rebuild the constructor with the
    // updated slots, descend for paths that go deeper. Items at one level
    // share the level's single constructor.
    async fn rebuild_path(
        &mut self,
        stk: &mut Stk,
        scrut: &str,
        items: Vec<(Chain, PathTerm)>,
    ) -> Result<Comp, Error> {
        let FieldRef {
            ctor: cname,
            arity: n,
            ..
        } = items
            .first()
            .and_then(|(chain, _)| chain.first())
            .ok_or_else(|| Error::InternalInvariant("empty record-update path".into()))?
            .clone();
        let tag = self.ctors.get(&cname).map_or(0, |i| i.tag);
        let fields: Vec<String> = (0..n).map(|_| self.fresh()).collect();
        let mut arguments: Vec<Value> = fields
            .iter()
            .map(|f| Value::Var(f.clone().into()))
            .collect();
        let mut groups: BTreeMap<usize, Vec<(Chain, PathTerm)>> = BTreeMap::new();
        for (chain, v) in items {
            groups.entry(chain[0].index).or_default().push((chain, v));
        }
        let mut binds = Vec::new();
        for (fi, group) in groups {
            if group[0].0.len() == 1 {
                let term = group
                    .into_iter()
                    .next()
                    .ok_or_else(|| {
                        Error::InternalInvariant("empty record-update path group".into())
                    })?
                    .1;
                arguments[fi] = match term {
                    PathTerm::Set(v) => v,
                    // `~ f`: force the function value and apply it to the old
                    // field, binding the result as the new field.
                    PathTerm::Modify(f) => {
                        let nv = self.fresh();
                        let app = Comp::App(
                            Box::new(Comp::Force(f)),
                            vec![Value::Var(fields[fi].clone().into())],
                        );
                        binds.push((app, nv.clone()));
                        Value::Var(nv.into())
                    }
                };
            } else {
                let sub = group
                    .into_iter()
                    .map(|(mut ch, v)| {
                        ch.remove(0);
                        (ch, v)
                    })
                    .collect();
                let inner = stk
                    .descend(|stk| self.rebuild_path(stk, &fields[fi], sub))
                    .await?;
                let nv = self.fresh();
                binds.push((inner, nv.clone()));
                arguments[fi] = Value::Var(nv.into());
            }
        }
        let pat = CorePat::Ctor(
            Sym::from(&cname),
            fields.iter().map(|f| Some(Sym::from(f))).collect(),
        );
        let body = wrap_binds(
            binds,
            Comp::Return(Value::Ctor(cname.into(), tag, arguments)),
        );
        Ok(Comp::Case(Value::Var(scrut.into()), vec![(pat, body)]))
    }
}
