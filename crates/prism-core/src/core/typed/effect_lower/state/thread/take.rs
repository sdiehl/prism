//! Early termination for a handler that takes a bounded prefix of a stream.

use super::super::uniformity::is_take;
use super::{
    as_var, associate_binds, binder_var, branch_resumes, free_comp_vars, free_value_vars,
    instantiate_fn, is_alias_return, peel, resolve, resume_call, source_type, unit_value, BTreeMap,
    BTreeSet, CompSig, CoreType, EffRow, Loc, Spine, StepAt, Sym, Threader, Type, TypedBinder,
    TypedComp, TypedCompKind, TypedPattern, TypedValue, TypedValueKind,
};
use prism_common::worklist::{self, Descend, Stk};

/// The argument of `g(n)` when a computation evaluates to a unary application
/// of `g` through A-normal-form binds, the seed resolved to its source value.
fn anf_app_arg(g: Sym, c: &TypedComp) -> Option<TypedValue> {
    let mut subst: BTreeMap<Sym, TypedValue> = BTreeMap::new();
    let mut cur = c;
    loop {
        match cur.kind() {
            TypedCompKind::Bind(m, x, n) => {
                let TypedCompKind::Return(v) = m.kind() else {
                    return None;
                };
                subst.insert(x.name(), v.clone());
                cur = n;
            }
            TypedCompKind::App { callee, args, .. } => {
                let TypedCompKind::Force(v) = callee.kind() else {
                    return None;
                };
                let name = as_var(v)?;
                let resolved = as_var(&resolve(
                    &binder_var(&TypedBinder::new(name, v.ty().clone())),
                    &subst,
                ))
                .unwrap_or(name);
                if resolved != g {
                    return None;
                }
                let [a] = args.as_slice() else {
                    return None;
                };
                return Some(resolve(a, &subst));
            }
            _ => return None,
        }
    }
}

/// Constant context for the `stake` lowering: the downstream evidence, the
/// operation, the active evidence map (for rewriting non-producer subterms),
/// the live resume aliases, and the take's own `Step` instantiation.
struct TakeSite<'a> {
    ev: &'a TypedBinder,
    op: Sym,
    evs: &'a BTreeMap<Sym, Sym>,
    aliases: &'a BTreeSet<Sym>,
    step: &'a StepAt,
}

impl Threader<'_> {
    /// The seed of `let g = handle s(()) with <stake>; g(n)`, or `None` when
    /// this bind is not that shape: the handle's single clause must be a take,
    /// and `g(n)` is matched through its A-normal-form binds with the seed
    /// resolved back to its source value.
    pub(super) fn take_seed(&self, m: &TypedComp, g: Sym, rest: &TypedComp) -> Option<TypedValue> {
        let TypedCompKind::Handle { ops, .. } = m.kind() else {
            return None;
        };
        let [clause] = ops.arms() else {
            return None;
        };
        if !is_take(clause, self.latent) {
            return None;
        }
        anf_app_arg(g, rest)
    }

    /// Lower a `stake` via the `Step` protocol.
    ///
    /// The clause `\(cnt) -> if c then { do op(x); resume(next) } else <drop>`
    /// becomes the source's evidence over `Step (dstep, cnt)`: it pairs its
    /// counter with the downstream state, re-emits into the downstream evidence
    /// while resuming, and yields `SDone` when it drops the continuation. The
    /// handled body threads from the combined seed `SMore (st, n)`, and the
    /// consumer takes back the downstream step the loop carried.
    pub(super) async fn thread_take_step(
        &mut self,
        stk: &mut Stk,
        handle: &TypedComp,
        seed: &TypedValue,
        evs: &BTreeMap<Sym, Sym>,
        loc: &Loc,
        st: &TypedBinder,
    ) -> Option<TypedComp> {
        let TypedCompKind::Handle { body, ops, .. } = handle.kind() else {
            return None;
        };
        let [clause] = ops.arms() else {
            return None;
        };
        let op = clause.name();
        let TypedCompKind::Return(v) = clause.body().kind() else {
            return None;
        };
        let TypedValueKind::Thunk(t) = &peel(v).kind else {
            return None;
        };
        let TypedCompKind::Lam(ps, inner) = t.kind() else {
            return None;
        };
        let [cnt] = ps.as_slice() else {
            return None;
        };
        let mut aliases = BTreeSet::new();
        aliases.insert(clause.resume().name());

        // The take's own step: its payload pairs the downstream step with the
        // counter, and both constructors carry the same pair.
        let pair_ty = Type::Tuple(vec![
            source_type(st.ty()).ok()?,
            source_type(cnt.ty()).ok()?,
        ]);
        let step = StepAt::new(pair_ty.clone(), pair_ty.clone());
        let downstream = self.evidence(evs, op, st.ty())?;

        // Evidence for the source: unpack the step, run the clause's leading
        // counter-test binds and branch, threading the resume side into the
        // downstream evidence and the drop side into `SDone`.
        let dstep = TypedBinder::new(self.mint("ds"), st.ty().clone());
        let take = TakeSite {
            ev: &downstream,
            op,
            evs,
            aliases: &aliases,
            step: &step,
        };
        let smore_body = stk
            .descend(|stk| self.take_clause_step(stk, inner, &take, loc, &dstep, cnt))
            .await?;
        let tstep = TypedBinder::new(self.mint("ts"), step.ty());
        // The SDone payload is the outer take pair (downstream step, counter),
        // not the bare downstream step; both the pattern and the reconstructed
        // value carry it.
        let sd = TypedBinder::new(self.mint("sd"), CoreType::Source(pair_ty));
        let sd_val = step.sdone(binder_var(&sd));
        let evt_body = TypedComp::new(
            smore_body.sig().clone(),
            TypedCompKind::Case(
                binder_var(&tstep),
                vec![
                    self.step_pair_arm(&step, true, dstep.clone(), cnt.clone(), smore_body)?,
                    (
                        step.done_pattern(sd),
                        TypedComp::new(
                            CompSig::new(step.ty(), EffRow::Empty),
                            TypedCompKind::Return(sd_val),
                        ),
                    ),
                ],
            ),
        );
        let mut evt_params = clause.params().to_vec();
        evt_params.push(tstep);
        let evt_lam = Self::lam(evt_params, evt_body);
        let (evt, evs_src) = self.forwarding_evidence(evs, op, evt_lam);

        // Thread the source from the combined seed with the take's evidence
        // shadowing its operation, then take back the downstream step the loop
        // carried: `SMore` or `SDone`, same payload.
        let seedvar = TypedBinder::new(self.mint("st"), step.ty());
        let combined = step.smore(TypedValue::new(
            CoreType::Source(Type::Tuple(vec![
                source_type(st.ty()).ok()?,
                source_type(seed.ty()).ok()?,
            ])),
            TypedValueKind::Tuple(vec![binder_var(st), seed.clone()]),
        ));
        let saved_step = self.step.replace(step.clone());
        let threaded = stk
            .descend(|stk| self.thread_st_step(stk, body, &evs_src, loc, &seedvar))
            .await?;
        self.step = saved_step;
        let fin = TypedBinder::new(self.mint("fin"), step.ty());
        let d1 = TypedBinder::new(self.mint("d"), st.ty().clone());
        let w1 = TypedBinder::new(self.mint("w"), cnt.ty().clone());
        let d2 = TypedBinder::new(self.mint("d"), st.ty().clone());
        let w2 = TypedBinder::new(self.mint("w"), cnt.ty().clone());
        let ret_d = |d: &TypedBinder| {
            TypedComp::new(
                CompSig::new(d.ty().clone(), EffRow::Empty),
                TypedCompKind::Return(binder_var(d)),
            )
        };
        let extract = TypedComp::new(
            CompSig::new(st.ty().clone(), EffRow::Empty),
            TypedCompKind::Case(
                binder_var(&fin),
                vec![
                    self.step_pair_arm(&step, true, d1.clone(), w1, ret_d(&d1))?,
                    self.step_pair_arm(&step, false, d2.clone(), w2, ret_d(&d2))?,
                ],
            ),
        );
        let seeded = Self::bind(
            TypedComp::new(
                CompSig::new(combined.ty().clone(), EffRow::Empty),
                TypedCompKind::Return(combined),
            ),
            seedvar,
            Self::bind(threaded, fin, extract),
        );
        Some(evt.bind(seeded))
    }

    /// The `SMore` arm of a take's evidence: keep the clause's leading
    /// counter-testing binds, then transform the tail `if`: the resuming side
    /// folds the downstream evidence and continues, and the dropping side stops
    /// with `SDone` carrying the current downstream step and counter.
    async fn take_clause_step(
        &mut self,
        stk: &mut Stk,
        c: &TypedComp,
        t: &TakeSite<'_>,
        loc: &Loc,
        dstep: &TypedBinder,
        cnt: &TypedBinder,
    ) -> Option<TypedComp> {
        Some(match c.kind() {
            TypedCompKind::Bind(m, x, n) => {
                let tail = stk
                    .descend(|stk| self.take_clause_step(stk, n, t, loc, dstep, cnt))
                    .await?;
                TypedComp::new(
                    tail.sig().clone(),
                    TypedCompKind::Bind(m.clone(), x.clone(), Box::new(tail)),
                )
            }
            TypedCompKind::If(cond, b1, b2) => {
                let (resume_b, drop_b, invert) = if branch_resumes(b1, t.aliases) {
                    (b1, b2, false)
                } else {
                    (b2, b1, true)
                };
                let more = self.take_thread_step(stk, resume_b, t, loc, dstep).await?;
                let d = TypedBinder::new(self.mint("d"), drop_b.sig().result().clone());
                let stopped = t.step.sdone(TypedValue::new(
                    CoreType::Source(Type::Tuple(vec![
                        source_type(dstep.ty()).ok()?,
                        source_type(cnt.ty()).ok()?,
                    ])),
                    TypedValueKind::Tuple(vec![binder_var(dstep), binder_var(cnt)]),
                ));
                let dropped = TypedComp::new(
                    CompSig::new(t.step.ty(), EffRow::Empty),
                    TypedCompKind::Bind(
                        Box::new(
                            stk.descend(|stk| self.rewrite_step(stk, drop_b, loc, t.evs))
                                .await?,
                        ),
                        d,
                        Box::new(TypedComp::new(
                            CompSig::new(t.step.ty(), EffRow::Empty),
                            TypedCompKind::Return(stopped),
                        )),
                    ),
                );
                let (bt, be) = if invert {
                    (dropped, more)
                } else {
                    (more, dropped)
                };
                TypedComp::new(
                    bt.sig().clone(),
                    TypedCompKind::If(cond.clone(), Box::new(bt), Box::new(be)),
                )
            }
            _ => return None,
        })
    }

    /// Thread the resuming branch of a take clause into `SMore ((dstep'), next)`:
    /// each re-emit folds into the downstream evidence, advancing the downstream
    /// step, and the parameter-passing resume becomes the new step carrying the
    /// advanced downstream step and the next counter value.
    async fn take_thread_step(
        &mut self,
        stk: &mut Stk,
        c: &TypedComp,
        t: &TakeSite<'_>,
        loc: &Loc,
        dstep: &TypedBinder,
    ) -> Option<TypedComp> {
        {
            let reads = Spine::reads(c);
            let spine = Spine {
                body: c,
                reads: &reads,
            };
            stk.descend(|stk| self.take_spine_step(stk, spine, t, loc, dstep))
                .await
        }
    }

    async fn take_spine_step(
        &mut self,
        stk: &mut Stk,
        spine: Spine<'_>,
        t: &TakeSite<'_>,
        loc: &Loc,
        dstep: &TypedBinder,
    ) -> Option<TypedComp> {
        let c = spine.body;
        Some(match c.kind() {
            // Right-associate a bind-of-bind so a re-emit at the tail of a
            // sub-block surfaces as a head this pass can rewrite.
            TypedCompKind::Bind(m, ..) if matches!(m.kind(), TypedCompKind::Bind(..)) => {
                let reassoc = associate_binds(c);
                return self.take_thread_step(stk, &reassoc, t, loc, dstep).await;
            }
            TypedCompKind::Bind(m, x, n) if is_alias_return(m, t.aliases) => {
                let mut a2 = t.aliases.clone();
                a2.insert(x.name());
                let site = TakeSite { aliases: &a2, ..*t };
                return stk
                    .descend(|stk| self.take_spine_step(stk, spine.tail(n).1, &site, loc, dstep))
                    .await;
            }
            // A re-emit: fold the downstream evidence, advancing the step.
            TypedCompKind::Bind(m, x, n) if matches!(m.kind(), TypedCompKind::Do { operation, .. } if *operation == t.op) =>
            {
                let TypedCompKind::Do {
                    args,
                    instantiation,
                    ..
                } = m.kind()
                else {
                    unreachable!("guarded above")
                };
                let mut a: Vec<TypedValue> = worklist::collect_some(args.iter(), async |arg| {
                    stk.descend(|stk| self.rewrite_value_step(stk, arg, loc, t.evs))
                        .await
                })
                .await?;
                a.push(binder_var(dstep));
                let ds2 = TypedBinder::new(self.mint("ds"), dstep.ty().clone());
                let CoreType::Thunk(thunk) = t.ev.ty() else {
                    return None;
                };
                let CoreType::Function(fun) = thunk.result() else {
                    return None;
                };
                // The forced clause may already be instantiated; keep the
                // source Do's arguments only when the clause is still
                // polymorphic, and derive the App body (result and residual
                // row) from that instantiated signature rather than an empty
                // row.
                let inst = if fun.quantifiers().is_empty() {
                    Vec::new()
                } else {
                    instantiation.clone()
                };
                let applied = instantiate_fn(fun, &inst).ok()?;
                let call = TypedComp::new(
                    applied.body().clone(),
                    TypedCompKind::App {
                        callee: Box::new(TypedComp::new(
                            thunk.as_ref().clone(),
                            TypedCompKind::Force(binder_var(t.ev)),
                        )),
                        instantiation: inst,
                        args: a,
                    },
                );
                let (reads, tail) = spine.tail(n);
                let mut cont = stk
                    .descend(|stk| self.take_spine_step(stk, tail, t, loc, &ds2))
                    .await?;
                if reads {
                    cont = TypedComp::new(
                        cont.sig().clone(),
                        TypedCompKind::Bind(
                            Box::new(TypedComp::new(
                                CompSig::new(CoreType::Source(Type::Unit), EffRow::Empty),
                                TypedCompKind::Return(unit_value()),
                            )),
                            x.clone(),
                            Box::new(cont),
                        ),
                    );
                }
                Self::bind(call, ds2, cont)
            }
            // The double application `k(())(next)`: stop with the carried step.
            TypedCompKind::Bind(m, kr, n) if resume_call(m, t.aliases) => {
                let TypedCompKind::App { callee, args, .. } = n.kind() else {
                    return None;
                };
                if !matches!(callee.kind(), TypedCompKind::Force(k)
                    if as_var(k) == Some(kr.name()))
                {
                    return None;
                }
                let [next] = args.as_slice() else {
                    return None;
                };
                if !free_value_vars(next).is_disjoint(t.aliases) {
                    return None;
                }
                let stepped = t.step.smore(TypedValue::new(
                    CoreType::Source(Type::Tuple(vec![
                        source_type(dstep.ty()).ok()?,
                        source_type(next.ty()).ok()?,
                    ])),
                    TypedValueKind::Tuple(vec![binder_var(dstep), next.clone()]),
                ));
                TypedComp::new(
                    CompSig::new(t.step.ty(), EffRow::Empty),
                    TypedCompKind::Return(stepped),
                )
            }
            TypedCompKind::Bind(m, x, n) if free_comp_vars(m).is_disjoint(t.aliases) => {
                let tail = stk
                    .descend(|stk| self.take_spine_step(stk, spine.tail(n).1, t, loc, dstep))
                    .await?;
                TypedComp::new(
                    tail.sig().clone(),
                    TypedCompKind::Bind(m.clone(), x.clone(), Box::new(tail)),
                )
            }
            TypedCompKind::If(v, tb, e) if free_value_vars(v).is_disjoint(t.aliases) => {
                let t2 = self.take_thread_step(stk, tb, t, loc, dstep).await?;
                let e2 = self.take_thread_step(stk, e, t, loc, dstep).await?;
                TypedComp::new(
                    t2.sig().clone(),
                    TypedCompKind::If(v.clone(), Box::new(t2), Box::new(e2)),
                )
            }
            _ => return None,
        })
    }

    /// `Ctor(p) => case p of (a, b) => body`: a step over a state pair, unpacked
    /// in two steps because codegen binds only flat `Var` subpatterns.
    ///
    /// `None` when either component's source type cannot be recovered: a helper
    /// may never invent a witness where extraction fails, so an unrecoverable
    /// pair declines the whole take rather than shipping a fiction.
    fn step_pair_arm(
        &mut self,
        step: &StepAt,
        more: bool,
        a: TypedBinder,
        b: TypedBinder,
        body: TypedComp,
    ) -> Option<(TypedPattern, TypedComp)> {
        let p = TypedBinder::new(
            self.mint("p"),
            CoreType::Source(Type::Tuple(vec![
                source_type(a.ty()).ok()?,
                source_type(b.ty()).ok()?,
            ])),
        );
        let inner = TypedComp::new(
            body.sig().clone(),
            TypedCompKind::Case(
                binder_var(&p),
                vec![(TypedPattern::Tuple(vec![Some(a), Some(b)]), body)],
            ),
        );
        let pattern = if more {
            step.more_pattern(p)
        } else {
            step.done_pattern(p)
        };
        Some((pattern, inner))
    }
}
