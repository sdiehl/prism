use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use super::super::context::collect_row_names;
use super::super::product::LoweredMethod;
use super::super::subsume::without_labels_once;
use super::defaulting::{default_except, default_open_rows};
use super::diagnostics::{forall_ty_binders, poly_recursion_hint};
use crate::error::{ErrKind, TypeError};
use crate::names;
use crate::sym::Sym;
use crate::syntax::ast::{self, Core, Decl};
use crate::types::deps;
use crate::types::ty::{EffRow, Effects, Type};

use super::super::env::{
    annotation_scheme, collect_type_vars, demand_var_kinds, for_each_row_tail, signature_ty_vars,
    Annot,
};
use super::super::{
    require_pure_konst, BodyWitness, ClassConstraint, ClassInfo, ConstrainedScheme, Env,
    HoleBinding, HoleCandidate, HoleReport, InstInfo, Label, OperationUses, Renames, RowScope,
    SelfRef, Tc, TcErr,
};

// The existentials and scaffolding a declaration's body is inferred against: its
// parameter domains, return type, class constraints, parametric-effect scope,
// open row tail (`mu`) with its fixed-label prefix, and the assembled
// monomorphic self-type. Produced by `seed_decl`, consumed by `infer_body` and
// `finish_decl`, so a recursion group can seed every member before inferring any.
struct DeclSeed {
    doms: Vec<Type>,
    ret: Type,
    cur: Vec<(String, Type)>,
    scope: Vec<(Sym, Vec<Type>)>,
    mu: u32,
    expected_row: EffRow,
    self_ty: Type,
    signature_rows: BTreeMap<String, u32>,
}

// The scheme a sibling or self reference sees during SCC body inference: the
// generalized `annotation_scheme` with its outermost latent effect row bound to
// this member's shared row existential `mu`. Effect inference is monomorphic
// within a recursion group, so a sibling call must propagate the callee's
// inferred effects through `mu` exactly as an unannotated member's monomorphic
// self-type does. Without it, a member whose only effects come from a sibling
// call is inferred pure and its declared row is lost between checking and typed
// Core, producing a false "never performed" warning followed by E9996. Type
// recursion stays polymorphic: the quantified type variables refresh per
// instantiation; the effect rows are shared across the group.
fn recursive_scheme(mut scheme: Type, seed: &DeclSeed) -> Type {
    // Keep type quantifiers. Reuse the seeded rows and anonymous holes
    // so recursive calls see the same residuals as the declaration.
    let mut current = &mut scheme;
    loop {
        match current {
            Type::Forall(_, body) => current = body,
            Type::RowForall(_, body) => *current = body.take(),
            Type::Fun(..) => {
                *current = seed.self_ty.clone();
                break;
            }
            _ => break,
        }
    }
    scheme
}

impl Tc<'_> {
    // Scope the ambient self-reference state (name, type, constraints) so a
    // recursive call cannot leak one declaration's state into the next.
    fn with_self<R>(
        &mut self,
        name: String,
        ty: Type,
        cs: Vec<(String, Type)>,
        signature_rows: BTreeSet<u32>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let prev = self.decl.cur_self.replace(SelfRef {
            name,
            self_ty: ty,
            constraints: cs,
            signature_rows,
        });
        let r = f(self);
        self.decl.cur_self = prev;
        r
    }

    // Set one declaration's span facts aside until its scheme exists. Taking them
    // out of the shared buffers is what keeps a group's members separable: each is
    // rendered under its own naming, and the buffers are refilled by the next body.
    fn defer_spans(&mut self) {
        let spans = mem::take(&mut self.decl.pending);
        let rows = mem::take(&mut self.decl.pending_tooltip_rows);
        self.decl.deferred_spans.push_back((spans, rows));
        self.decl.touched_tooltip_rows.clear();
        self.decl.tooltip_row_scaffolds.clear();
    }

    // Zonk the spans of the declaration whose scheme has just been built, and render
    // its tooltips under that scheme's own naming.
    //
    // Both halves belong here rather than at the end of the body. The zonk, because
    // a group's solutions are only complete once every member's body has run. The
    // naming. `renames` is also carried by the exported scheme, so body and
    // signature render with the same variable names.
    fn flush_deferred(&mut self, renames: &Renames) {
        let Some((spans, rows)) = self.decl.deferred_spans.pop_front() else {
            return;
        };
        for (id, t) in spans {
            let t = self.apply(&t);
            self.module.span_types.insert(id, t);
        }
        self.decl.renames = Some(renames.clone());
        // Collapsed by id first: a node pushed twice renders once, and in id order.
        let rows: BTreeMap<_, _> = rows.into_iter().collect();
        for (id, row) in rows {
            if let Some(ty) = self.module.span_types.get(&id).cloned() {
                let rendered = self.report_tooltip(&ty, &row);
                self.module.tooltip_rows.insert(id, rendered);
            }
        }
        self.decl.renames = None;
    }

    // Zonk after resolve_all, while this declaration's solutions are still in ctx.
    fn flush_spans(&mut self) {
        for (id, t) in mem::take(&mut self.decl.pending) {
            let t = self.apply(&t);
            self.module.span_types.insert(id, t);
        }
        let pending: BTreeMap<_, _> = mem::take(&mut self.decl.pending_tooltip_rows)
            .into_iter()
            .collect();
        for (id, row) in pending {
            if let Some(ty) = self.module.span_types.get(&id).cloned() {
                let rendered = self.report_tooltip(&ty, &row);
                self.module.tooltip_rows.insert(id, rendered);
            }
        }
        self.decl.touched_tooltip_rows.clear();
        self.decl.tooltip_row_scaffolds.clear();
    }

    // Turn inference-time hole sites into stable public reports while their
    // context solutions are still live. Candidate compatibility uses the real
    // subsumption relation in a rolled-back context, so ranking cannot constrain
    // either the hole or a later candidate.
    pub(in crate::tc) fn flush_holes(&mut self) {
        for site in mem::take(&mut self.decl.hole_sites) {
            let expected = self.apply(&site.expected);
            let expected_s = self.report_type(&expected);
            let effects = self.report_row(&site.effects);
            let mut bindings: Vec<HoleBinding> = site
                .env
                .iter()
                .filter(|(name, _)| !name.as_str().contains('@'))
                .map(|(name, ty)| HoleBinding {
                    name: name.to_string(),
                    ty: self.report_type(&self.apply(ty)),
                })
                .collect();
            bindings.sort_by(|a, b| a.name.cmp(&b.name));

            let mut candidates = Vec::new();
            for binding in &bindings {
                let Some(candidate) = site.env.get(&Sym::from(&binding.name)).cloned() else {
                    continue;
                };
                let candidate = self.apply(&candidate);
                let exact = candidate == expected;
                let saved_ctx = self.decl.ctx.clone();
                let saved_next = self.next;
                let fits = self.subtype(&candidate, &expected).is_ok();
                self.decl.ctx = saved_ctx;
                self.next = saved_next;
                if fits {
                    candidates.push(HoleCandidate {
                        name: binding.name.clone(),
                        ty: binding.ty.clone(),
                        exact,
                    });
                }
            }
            candidates.sort_by(|a, b| (!a.exact, &a.name).cmp(&(!b.exact, &b.name)));
            self.module.holes.push(HoleReport {
                name: site.name,
                start: site.span.start,
                end: site.span.end,
                expected: expected_s,
                effects,
                bindings,
                candidates,
            });
        }
    }

    fn report_type(&self, ty: &Type) -> String {
        self.generalize(&Env::new(), ty).show()
    }

    fn report_row(&self, row: &EffRow) -> String {
        let shown = self.generalize(&Env::new(), &Type::Row(self.apply_row(row)));
        let mut body = &shown;
        while let Type::Forall(_, next) | Type::RowForall(_, next) = body {
            body = next;
        }
        match body {
            Type::Row(row) => Self::show_report_row(row),
            _ => Self::show_report_row(&self.apply_row(row)),
        }
    }

    // Generalize the node type and evaluation row together so metavariables use
    // the same canonical naming pass. This is the docs generator's canonical
    // type printer, with a row that says nothing about the expression omitted.
    fn report_tooltip(&self, ty: &Type, row: &EffRow) -> String {
        let pair = Type::Tuple(vec![self.apply(ty), Type::Row(self.apply_row(row))]);
        // Under the enclosing declaration's own naming where there is one, so a
        // variable shared with the signature keeps the signature's letter.
        let shown = self.decl.renames.as_ref().map_or_else(
            || self.generalize(&Env::new(), &pair),
            |seed| self.generalize_seeded(&Env::new(), &pair, seed),
        );
        let mut body = &shown;
        while let Type::Forall(_, next) | Type::RowForall(_, next) = body {
            body = next;
        }
        match body {
            Type::Tuple(parts) if parts.len() == 2 => match &parts[1] {
                // A pure expression reads as its type alone: the empty row is
                // the default, so `! {}` would be noise on most spans. So is a
                // label-free row whose tail no caller can see (`Int ! {| e0}`
                // in a function whose type never mentions `e0`): it only says
                // the expression fits any context. A tail tied to a parameter
                // still prints, since it names the caller's effects.
                Type::Row(row) => {
                    let shown_row = Self::show_report_row(row);
                    let silent_tail =
                        match (row.labels().is_empty(), row.tail(), &self.decl.visible_rows) {
                            (true, EffRow::Var(v), Some(visible)) => {
                                let mut in_value = BTreeSet::new();
                                collect_row_names(&parts[0], &mut in_value);
                                !visible.contains(v.as_str()) && !in_value.contains(v.as_str())
                            }
                            _ => false,
                        };
                    if shown_row == "{}" || silent_tail {
                        parts[0].show()
                    } else {
                        format!("{} ! {}", parts[0].show(), shown_row)
                    }
                }
                _ => unreachable!("tooltip pair carries an effect row"),
            },
            _ => unreachable!("tooltip generalization preserves its pair"),
        }
    }

    fn show_report_row(row: &EffRow) -> String {
        let mut labels: Vec<String> = row.labels().into_iter().map(Label::show).collect();
        labels.sort();
        let tail = match row.tail() {
            EffRow::Empty => None,
            EffRow::Var(name) => Some(name.to_string()),
            EffRow::Exist(id) => Some(format!("?r{id}")),
            EffRow::Extend(..) => unreachable!(),
        };
        match (labels.is_empty(), tail) {
            (true, None) => "{}".into(),
            (true, Some(tail)) => format!("{{| {tail}}}"),
            (false, None) => format!("{{{}}}", labels.join(", ")),
            (false, Some(tail)) => format!("{{{} | {tail}}}", labels.join(", ")),
        }
    }

    // A single acyclic (or self-recursive) function: seed its monomorphic
    // self-type, infer its body against it, then generalize. The three stages
    // are factored so a mutually recursive group (`infer_scc`) can interleave
    // them: seed every member first, infer every body against the shared
    // monomorphic variables, then generalize the whole group.
    pub(in crate::tc) fn infer_decl(
        &mut self,
        env: &Env,
        d: &Decl<Core>,
    ) -> Result<Type, TypeError> {
        self.reset_ctx();
        let seed = self.seed_decl(d)?;
        self.infer_body(env, d, &seed).map_err(|e| {
            // A self-recursive call typed monomorphically cannot be used at a
            // second type without a signature; name the remedy (only on the error
            // path, and only for an actually self-recursive function).
            if deps::is_self_recursive(d) {
                poly_recursion_hint(e, d)
            } else {
                e
            }
        })?;
        self.finish_decl(env, d, &seed)
    }

    // SCC-granular inference for a mutually recursive group (two or more members
    // that reference each other). Seed every member's environment entry before
    // inferring any body: an unannotated member is seeded with its monomorphic
    // self-type (existentials shared between its entry and its own body), so a
    // mutual call unifies structure between siblings rather than instantiating a
    // structure-free stub. An annotated member is seeded with its generalized
    // annotation scheme, so calls to it check against the annotation (decidable
    // polymorphic recursion). Every member is then generalized against the
    // environment that held before the group, so a recursion group is generalized
    // once, after the whole group is inferred.
    pub(in crate::tc) fn infer_scc(
        &mut self,
        env: &mut Env,
        members: &[&Decl<Core>],
    ) -> Result<Vec<Type>, TypeError> {
        let env_outer = env.clone();
        self.reset_ctx();
        // Seed every member. `env` accumulates the group's env-visible schemes so
        // a sibling reference resolves to a real (monomorphic or annotated) type,
        // not a placeholder stub.
        let mut seeds = Vec::with_capacity(members.len());
        for d in members {
            let seed = if d.konst {
                self.seed_konst(d).map_err(|e| e.in_fn(&d.name))?
            } else {
                self.seed_decl(d).map_err(|e| e.in_fn(&d.name))?
            };
            // A constant or an unannotated function exposes its monomorphic
            // self-type (shared existentials let a sibling unify structure); a
            // fully annotated function exposes its generalized annotation scheme
            // (a sibling call checks against it, supporting polymorphic recursion).
            let visible = annotation_scheme(d, self.session.data)
                .map_or_else(|| seed.self_ty.clone(), |s| recursive_scheme(s, &seed));
            env.insert(Sym::from(&d.name), visible);
            seeds.push(seed);
        }
        // Infer every body against the seeded group.
        for (d, seed) in members.iter().zip(&seeds) {
            // A monomorphic mutual call that needs the sibling at a second type
            // cannot be typed without a signature; name the remedy.
            self.infer_body(env, d, seed)
                .map_err(|e| poly_recursion_hint(e, d).in_fn(&d.name))?;
            // A `konst` member must be pure: its body's effects accumulated into
            // the seeded ambient row, so hold it to an empty inferred row.
            if d.konst {
                let effs = self.apply_row(&EffRow::Exist(seed.mu)).label_names();
                require_pure_konst(d, &effs)?;
            }
        }
        // Generalize every member once against the pre-group environment so the
        // group's shared existentials all generalize.
        let mut out = Vec::with_capacity(members.len());
        for (d, seed) in members.iter().zip(&seeds) {
            let g = self
                .finish_decl(&env_outer, d, seed)
                .map_err(|e| e.in_fn(&d.name))?;
            env.insert(Sym::from(&d.name), g.clone());
            out.push(g);
        }
        Ok(out)
    }

    // Allocate the parameter, return, and effect-row existentials and build the
    // monomorphic self-type without touching any shared environment. This does not
    // reset the context, so a caller can seed several members into one shared
    // context before inferring them.
    fn seed_decl(&mut self, d: &Decl<Core>) -> Result<DeclSeed, TypeError> {
        // One kind per variable across every annotation of the declaration
        // (params, return, and constraints share one signature scope).
        let mut var_kinds = BTreeMap::new();
        for p in &d.params {
            if let Some(ann) = &p.ty {
                self.check_annot_rows(ann, d.span)?;
                demand_var_kinds(ann, self.session.data, &mut var_kinds, d.span)?;
            }
        }
        if let Some(ann) = &d.ret {
            self.check_annot_rows(ann, d.span)?;
            demand_var_kinds(ann, self.session.data, &mut var_kinds, d.span)?;
        }
        if let Some(ls) = &d.eff {
            self.check_labels(ls, d.span)?;
        }
        for c in &d.constraints {
            // Constraint heads are classes, not datatypes: their parameter
            // kinds (higher-kinded for `Functor`/`Foldable`) live in the class
            // system, which checks them itself, so the per-variable kind pass
            // does not read constraint types (it would wrongly demand `Type`
            // for an HKT class parameter).
            self.check_annot_rows(&c.ty, c.span)?;
        }
        let mut ty_ex = BTreeMap::new();
        let mut row_ex = BTreeMap::new();
        // A bare signature type variable is an implicit `forall a` and enters the
        // body check rigid (a `Type::Var`, which the unifier refuses to equate
        // with a concrete type or a second rigid variable), so a body that would
        // narrow `a` to `Int` is a type error rather than a silent specialization;
        // `finish_decl` re-quantifies these into the exported polymorphic scheme.
        // Row variables stay flexible (effect inference is principal).
        let rigid_ty = signature_ty_vars(d, self.session.data);
        let no_rigid = BTreeSet::new();
        let mut doms = Vec::new();
        for p in &d.params {
            let t = match &p.ty {
                Some(ann) => {
                    let mut a = Annot::with_rigid(&mut ty_ex, &mut row_ex, &rigid_ty, &no_rigid);
                    self.convert_annot(ann, &mut a)
                }
                None => Type::Exist(self.push_ex()),
            };
            doms.push(t);
        }
        let ret = match &d.ret {
            Some(ann) => {
                let mut a = Annot::with_rigid(&mut ty_ex, &mut row_ex, &rigid_ty, &no_rigid);
                self.convert_annot(ann, &mut a)
            }
            None => Type::Exist(self.push_ex()),
        };
        let mut cur = Vec::new();
        for c in &d.constraints {
            let mut a = Annot::with_rigid(&mut ty_ex, &mut row_ex, &rigid_ty, &no_rigid);
            let t = self.convert_annot(&c.ty, &mut a);
            cur.push((c.class.clone(), t));
        }
        // Effect inference is principal: the function's row starts empty and
        // open, and the labels are discovered by inference alone (rule-1 direct
        // performs, applied effect-carrying callees, builtin rows, and `mask`),
        // never seeded from the syntactic set pass. The only thing the annotation
        // contributes here is the *argument* instantiation of a parametric effect
        // it names: scoping `(effect, declared args)` makes a perform of that
        // effect unify against the declared types (so `!{Emit(String)}` rejects
        // `emit(1)`), while the prefix stays empty so the label is still
        // discovered by inference and a declared-but-unperformed effect still
        // warns in `finalize_fn`.
        let mut scope: Vec<(Sym, Vec<Type>)> = Vec::new();
        let mut expected_labels = Vec::new();
        if let Some(ls) = &d.eff {
            for al in ls {
                let args: Vec<Type> = al
                    .args
                    .iter()
                    .map(|t| {
                        let mut a =
                            Annot::with_rigid(&mut ty_ex, &mut row_ex, &rigid_ty, &no_rigid);
                        self.convert_annot(t, &mut a)
                    })
                    .collect();
                if !args.is_empty() {
                    scope.push((Sym::from(&al.name), args.clone()));
                }
                expected_labels.push(Label {
                    name: Sym::from(&al.name),
                    args,
                });
            }
        }
        for (name, &id) in &row_ex {
            if !name.starts_with(names::WILD) {
                self.decl
                    .ctx
                    .signature_rigids
                    .insert(id, (Sym::from(&d.name), Sym::from(name)));
            }
        }
        let mu = self.push_ex_row();
        let expected_row = if d.eff.is_some() {
            EffRow::canonical(expected_labels, EffRow::Empty)
        } else {
            EffRow::Exist(mu)
        };
        let self_ty = Type::fun_eff(doms.clone(), EffRow::Exist(mu), ret.clone());
        Ok(DeclSeed {
            doms,
            ret,
            cur,
            scope,
            mu,
            expected_row,
            self_ty,
            signature_rows: row_ex,
        })
    }

    // Seed a constant member of a recursion group with its value type (no arrow or
    // effects), taken from the annotation or a fresh existential. `finish_decl`
    // applies the same value restriction as `infer_const`; the dummy row tail keeps
    // the shared seed shape and carries no label, so it defaults to empty.
    fn seed_konst(&mut self, d: &Decl<Core>) -> Result<DeclSeed, TypeError> {
        let val = match &d.ret {
            Some(ann) => self.annot(ann, d.span)?,
            None => Type::Exist(self.push_ex()),
        };
        let mu = self.push_ex_row();
        Ok(DeclSeed {
            doms: Vec::new(),
            ret: val.clone(),
            cur: Vec::new(),
            scope: Vec::new(),
            mu,
            expected_row: EffRow::Empty,
            self_ty: val,
            signature_rows: BTreeMap::new(),
        })
    }

    // Check the body against the seeded self-type. `env` holds the entry for this
    // member's own name (a recursive call) and the visible schemes of any siblings
    // (a mutual call). The self-entry is re-inserted last so it wins over any
    // colliding parameter name, matching the pre-split order.
    //
    // The self-entry for a plain annotated function is its generalized annotation
    // scheme, so a recursive call instantiates it and may be used at a second type
    // (annotated polymorphic recursion, e.g. over a nested datatype). An
    // unannotated function uses its monomorphic self-type, so a recursive call
    // unifies against the same variables (monomorphic recursion, the only sound
    // option without a signature). A *constrained* function keeps the monomorphic
    // self-type so its recursive call still discharges the constraint against the
    // enclosing dictionary parameter (`cur_self`) rather than re-resolving it.
    // Reset the per-declaration obligation buffers (class constraints, numeric
    // defaulting candidates, index-op resolutions, and local operation-use
    // refinement) before checking a new body. Handler residual facts accumulate
    // program-wide, but no in-progress use or continuation summary may cross a
    // declaration/SCC-member boundary.
    fn clear_obligations(&mut self) -> Result<(), TypeError> {
        if !self.expr.handler_stack.is_empty() {
            return Err(TypeError::InternalInvariant {
                msg: "handler scope escaped its declaration boundary".into(),
            });
        }
        self.settle_residuals()?;
        self.decl.wanted.clear();
        self.decl.num_default.clear();
        self.decl.neg_default.clear();
        self.decl.index_ops.clear();
        self.expr.operation_uses = OperationUses::default();
        self.decl.precise_calls.clear();
        Ok(())
    }

    fn infer_body(&mut self, env: &Env, d: &Decl<Core>, seed: &DeclSeed) -> Result<(), TypeError> {
        self.clear_obligations()?;
        let mut env2 = env.clone();
        for (p, t) in d.params.iter().zip(&seed.doms) {
            env2.insert_local(Sym::from(&p.name), t.clone());
        }
        let self_entry = if d.constraints.is_empty() {
            annotation_scheme(d, self.session.data)
                .map_or_else(|| seed.self_ty.clone(), |s| recursive_scheme(s, seed))
        } else {
            seed.self_ty.clone()
        };
        env2.insert(Sym::from(&d.name), self_entry);
        let saved_row = self.expr.cur_row.replace(RowScope {
            tail: seed.mu,
            prefix: Vec::new(),
            expected: seed.expected_row.clone(),
            outer: self.enclosing_tails(),
        });
        let checked = self.in_row_scope(&seed.scope, |tc| {
            let mut signature_rows = BTreeSet::new();
            for ty in seed.doms.iter().chain([&seed.ret]) {
                ty.free_exist_row(&mut signature_rows);
            }
            signature_rows.extend(seed.signature_rows.values().copied());
            tc.with_self(
                d.name.clone(),
                seed.self_ty.clone(),
                seed.cur.clone(),
                signature_rows,
                |tc| {
                    tc.check(&env2, &d.body, &seed.ret)?;
                    tc.settle_residuals()?;
                    tc.resolve_all()
                },
            )
        });
        self.expr.cur_row = saved_row;
        checked?;
        // Held, not read. This declaration's own constraints are settled here, but a
        // mutually recursive sibling's are not. In `Cli@lex_go`, the later
        // `lex_long` body pins `specs`. Zonking now would report `specs` as the
        // unsolved variable it still is at this instant. `finish_decl` reads them
        // once the whole group is inferred, under the scheme it builds there.
        //
        // Holes stay here: a hole is reported against the declaration that wrote it
        // and its report is a diagnostic, not a side table.
        self.defer_spans();
        self.flush_holes();
        // Record the principal-body-effect witness while the solutions are
        // live: the ambient row the body actually accumulated, read before
        // generalization (`default_open_rows`) re-opens a pure row for context
        // fit and destroys the closedness fact. The row is closed for the
        // borrow rule exactly when its tail stayed this declaration's own
        // ambient (or emptied): a tail that solved to a row variable or
        // existential also reachable from the parameter or return types means
        // the body forwards interface effects (a higher-order argument's, or a
        // returned computation's), which can suspend.
        // A named inference hole in the declaration row shares the
        // residual after removing each written occurrence exactly once.
        if let Some(name) = d.eff_tail.as_ref().filter(|v| v.starts_with(names::WILD)) {
            if let Some(&id) = seed.signature_rows.get(name) {
                let mut residual = self.apply_row(&EffRow::Exist(seed.mu));
                for label in seed.expected_row.labels() {
                    residual = without_labels_once(&residual, &BTreeSet::from([label.name]));
                }
                self.unify_row(&EffRow::Exist(id), &residual)
                    .map_err(|e| e.at(d.span))?;
            }
        }
        let row = self.apply_row(&EffRow::Exist(seed.mu));
        let closed = match row.tail() {
            EffRow::Empty => true,
            tail @ (EffRow::Var(_) | EffRow::Exist(_)) => {
                let mut in_iface = false;
                let mut scan = |t: &Type| {
                    for_each_row_tail(t, &mut |other| in_iface |= other == tail);
                };
                for dom in &seed.doms {
                    scan(&self.apply(dom));
                }
                scan(&self.apply(&seed.ret));
                !in_iface
            }
            EffRow::Extend(..) => false,
        };
        if !closed
            && d.eff.is_some()
            && !d
                .eff_tail
                .as_deref()
                .is_some_and(|v| v.starts_with(names::WILD))
        {
            let promised = d
                .eff_tail
                .as_ref()
                .and_then(|n| seed.signature_rows.get(n))
                .map_or(EffRow::Empty, |id| self.apply_row(&EffRow::Exist(*id)));
            if row.tail() != promised.tail() {
                // An unannotated callback can supply the unused portion of
                // the declared row. The solver rejects specializing a named
                // signature row or equating two distinct rigid tails.
                let mut available =
                    EffRow::canonical(seed.expected_row.labels().into_iter().cloned(), promised);
                for label in row.labels() {
                    available = without_labels_once(&available, &BTreeSet::from([label.name]));
                }
                self.unify_row(row.tail(), &available)
                    .map_err(|e| e.at(d.span))?;
            }
        }
        let row = self.apply_row(&row);
        self.module.body_witness.insert(
            d.name.clone(),
            BodyWitness {
                effects: row.label_names(),
                closed,
            },
        );
        Ok(())
    }

    // Generalize the inferred self-type against `env`, as it stood before this
    // member or its group was seeded, and record any class constraints. This
    // generalizes the group's shared existentials together.
    fn finish_decl(
        &mut self,
        env: &Env,
        d: &Decl<Core>,
        seed: &DeclSeed,
    ) -> Result<Type, TypeError> {
        // Unconstrained ambient rows default to empty (pure); only rows tied to
        // a parameter's row variable survive as effect polymorphism. A function
        // additionally keeps its own latent row open so it fits an effectful
        // context by solving that variable under row unification.
        let mut keep = BTreeSet::new();
        for id in seed.signature_rows.values() {
            if self.decl.ctx.signature_rigids.contains_key(id) {
                self.apply_row(&EffRow::Exist(*id))
                    .free_exist_row(&mut keep);
            }
        }
        let self_ty = default_except(&self.apply(&seed.self_ty), keep);
        let (g, renames) = self.generalize_decl_map(env, &self_ty);
        self.check_scoped_effects(&g).map_err(|e| e.at(d.span))?;
        self.decl.visible_rows = Some(visible_rows(&g));
        self.flush_deferred(&renames);
        self.decl.visible_rows = None;
        if !d.constraints.is_empty() {
            // The scheme's quantified type variables; a constraint may mention only
            // these. A rigid signature variable that no parameter or result uses is
            // not among them, so `given C(b)` on an unused `b` is ambiguous.
            let mut quantified = BTreeSet::new();
            forall_ty_binders(&g, &mut quantified);
            let mut final_cs = Vec::new();
            for ((class, t), c) in seed.cur.iter().zip(&d.constraints) {
                let mut t2 = renames.apply(&self.apply(t));
                // Ambiguous if the constraint carries an existential inference never
                // fixed, or a type variable the scheme does not quantify: no call
                // site could ever determine which instance to pass.
                let mut left = BTreeSet::new();
                t2.free_exist(&mut left);
                let mut tvars = BTreeSet::new();
                collect_type_vars(&t2, &mut tvars);
                let stray = !tvars.is_subset(&quantified);
                if !left.is_empty() || stray {
                    for e in &left {
                        t2 = t2.subst_exist(*e, &Type::Var("_".into()));
                    }
                    return Err(ErrKind::AmbiguousConstraint {
                        class: class.clone(),
                        ty: t2.show(),
                        name: d.name.clone(),
                    }
                    .at(c.span));
                }
                final_cs.push(ClassConstraint {
                    class: Sym::from(class),
                    head: t2,
                });
            }
            self.module.constrained.insert(
                Sym::from(&d.name),
                ConstrainedScheme {
                    scheme: g.clone(),
                    constraints: final_cs,
                },
            );
        }
        Ok(g)
    }

    // Run `f` (a body inference ending in `resolve_all`) under a fresh ambient
    // effect row, and return the concrete labels the body accumulated alongside
    // its result. A value or expression has no function arrow to read its row
    // off, so the purity checks (konst, pure instance methods) and the REPL get
    // the principal inferred effects this way instead of a syntactic set pass.
    pub(in crate::tc) fn scoped_effects<R>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<R, TypeError>,
    ) -> Result<(R, Effects), TypeError> {
        let mu = self.push_ex_row();
        self.scoped_effects_with_tail(mu, EffRow::Exist(mu), f)
    }

    pub(in crate::tc) fn scoped_effects_expected<R>(
        &mut self,
        expected: EffRow,
        f: impl FnOnce(&mut Self) -> Result<R, TypeError>,
    ) -> Result<(R, Effects), TypeError> {
        let mu = self.push_ex_row();
        self.scoped_effects_with_tail(mu, expected, f)
    }

    fn scoped_effects_with_tail<R>(
        &mut self,
        mu: u32,
        expected: EffRow,
        f: impl FnOnce(&mut Self) -> Result<R, TypeError>,
    ) -> Result<(R, Effects), TypeError> {
        let (r, effs) = self.with_row_scope(
            RowScope {
                tail: mu,
                prefix: Vec::new(),
                expected,
                outer: self.enclosing_tails(),
            },
            |tc| {
                let r = f(tc);
                let effs = if r.is_ok() {
                    tc.apply_row(&EffRow::Exist(mu)).label_names()
                } else {
                    Effects::new()
                };
                (r, effs)
            },
        );
        Ok((r?, effs))
    }

    fn check_scoped_effects(&self, scheme: &Type) -> Result<(), TcErr> {
        // Check the whole scheme, including callback domains and nested
        // results, before it can enter a module interface.
        let mut escape = None;
        scheme.visit_structure(
            |_| {},
            |row| {
                if let EffRow::Extend(label, _) = row {
                    if escape.is_none() && names::parse_scoped_escape(label.name.as_str()).is_some()
                    {
                        escape = Some(self.missing_effect(label));
                    }
                }
            },
        );
        if let Some(message) = escape {
            return Err(TcErr::Fail(message));
        }
        Ok(())
    }

    // A top-level constant: its type is the body's value type (no arrow). With
    // an annotation the body is checked against it, else it is synthesized. The
    // result is generalized so polymorphic constants (`map_empty = Tip`)
    // instantiate fresh at each reference. The inferred effects are returned so
    // the caller can hold a `konst` to purity.
    pub(in crate::tc) fn infer_const(
        &mut self,
        env: &Env,
        d: &Decl<Core>,
    ) -> Result<(Type, Effects), TypeError> {
        self.reset_ctx();
        self.clear_obligations()?;
        let (ty, effs) = self.scoped_effects_expected(EffRow::Empty, |tc| {
            let ty = if let Some(ann) = &d.ret {
                let t = tc.annot(ann, d.span)?;
                tc.check(env, &d.body, &t)?;
                Ok(t)
            } else {
                tc.synth(env, &d.body)
            };
            let ty = ty?;
            tc.resolve_all()?;
            Ok(ty)
        })?;
        // Generalized before the spans are flushed, not after, so the declaration's
        // naming exists while its nodes are being rendered. `generalize_decl_map`
        // reads the context without touching it, so pulling it earlier leaves the
        // scheme it returns exactly the one this returned when it ran last.
        let t = default_open_rows(&self.apply(&ty));
        let (scheme, renames) = self.generalize_decl_map(env, &t);
        self.check_scoped_effects(&scheme)
            .map_err(|e| e.at(d.span))?;
        self.decl.renames = Some(renames);
        self.decl.visible_rows = Some(visible_rows(&scheme));
        self.flush_spans();
        self.flush_holes();
        self.decl.renames = None;
        self.decl.visible_rows = None;
        Ok((scheme, effs))
    }

    pub(in crate::tc) fn check_instance(
        &mut self,
        env: &Env,
        inst: &ast::InstanceDecl<Core>,
        info: &InstInfo,
        class: &ClassInfo,
    ) -> Result<(), TypeError> {
        for m in &inst.methods {
            self.reset_ctx();
            self.clear_obligations()?;
            let (_, sig) = class
                .methods
                .iter()
                .find(|(n, _)| n.as_str() == m.name.as_str())
                .ok_or_else(|| TypeError::InternalInvariant {
                    msg: format!("instance method `{}` missing from class", m.name),
                })?;
            // Check the instance method's entire instantiated scheme, including
            // its effect row. The declared row bounds which concrete effects the
            // body may
            // perform: an effect-polymorphic method (`fmap : ... ! {| e}`) may
            // only forward effects that flow through the row variable, which stay
            // as the variable and never appear as concrete labels, so its
            // declared concrete labels are empty. A universally quantified row
            // obligates parametricity; it is not permission to choose a new
            // concrete effect (the `leak` hole). A pure method (`rank : (a) ->
            // Int`) likewise has an empty declared row and must be pure.
            let expected = info.method_type(class, sig);
            let Type::Fun(doms, exp_row, ret) = &expected else {
                return Err(TypeError::InternalInvariant {
                    msg: format!("class method `{}` signature is not a function type", m.name),
                });
            };
            let declared_labels = exp_row.label_names();
            let mut env2 = env.clone();
            for (p, t) in m.params.iter().zip(doms) {
                env2.insert_local(Sym::from(&p.name), t.clone());
            }
            let qual = format!("{}.{}", inst.name, m.name);
            let ((), effs) = self.scoped_effects_expected(exp_row.clone(), |tc| {
                let ctx = info
                    .context
                    .iter()
                    .map(|(c, t)| (c.to_string(), t.clone()))
                    .collect();
                let mut signature_rows = BTreeSet::new();
                expected.free_exist_row(&mut signature_rows);
                tc.with_self(qual.clone(), expected.clone(), ctx, signature_rows, |tc| {
                    tc.check(&env2, &m.body, ret)
                        .and_then(|()| tc.resolve_all())
                })
                .map_err(|e| e.in_fn(&qual))
            })?;
            // Deliberately unseeded, unlike a function's spans. Seeding from the
            // class signature instantiated at this head was measured and made things
            // worse. A method body can use class methods at several instantiations.
            // `eqPair`, for example, uses `eq` at both components. Pinning both to
            // one naming conflates different types.
            self.flush_spans();
            self.flush_holes();
            // Recorded before the check below consumes it: this row is the only
            // account of what an instance method performs, since a method is
            // checked from inside its instance and never becomes a `DeclInfo`.
            self.module.lowered_methods.insert(
                Sym::from(names::instance_method(&inst.name, &m.name)),
                LoweredMethod {
                    owner: Sym::from(&inst.name),
                    effects: effs.clone(),
                },
            );
            let undeclared: Vec<String> = effs
                .iter()
                .filter(|eff| !declared_labels.contains(eff))
                .map(Sym::to_string)
                .collect();
            if !undeclared.is_empty() {
                return Err(ErrKind::InstanceMethodImpure {
                    inst: inst.name.clone(),
                    method: m.name.clone(),
                    effects: undeclared.join(", "),
                }
                .at(m.body.span));
            }
        }
        Ok(())
    }
}

// The row variables a declaration's callers see: everything its parameters and
// result mention. A function's own latent row is left out, since a tail that
// appears only there says nothing beyond "fits any context".
fn visible_rows(scheme: &Type) -> BTreeSet<String> {
    let mut body = scheme;
    while let Type::Forall(_, next) | Type::RowForall(_, next) = body {
        body = next;
    }
    let mut rows = BTreeSet::new();
    match body {
        Type::Fun(params, _, result) => {
            for p in params {
                collect_row_names(p, &mut rows);
            }
            collect_row_names(result, &mut rows);
        }
        other => collect_row_names(other, &mut rows),
    }
    rows
}
