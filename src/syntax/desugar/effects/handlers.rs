//! Handler-arm sugar and named handler instances. Resumability checks,
//! tail-resumptive/val/final clause lowering, and the `with f <- handler`
//! rewrite that clones handled ops into a fresh private effect.

use std::collections::{BTreeMap, BTreeSet};

use marginalia::Span;

use super::escape::{escapes, free_resume};
use super::{Binding, InstanceOps, Vars};
use crate::error::{suggest, ErrKind, TypeError};
use crate::names::{self, CONT};
use crate::syntax::ast::{
    Core, EffOp, EffectDecl, Expr, Grade, HandlerArm, HandlerMode, SugarArm, Ty, S,
};
use crate::syntax::desugar::{call, evar, sp, Cx};

pub(super) type Vals = Vec<(String, S<Expr<Core>>)>;

fn ty_vars(t: &Ty, out: &mut BTreeSet<String>) {
    // The walk reaches App args, row-literal labels, and a function's
    // effect-row label arguments.
    for t in t.walk() {
        if let Ty::Var(n) = t {
            out.insert(n.clone());
        }
    }
}

// A var in the return type but no parameter and no effect parameter: fresh
// per perform site, so no value can ever flow back through the continuation.
fn poly_ret(sig: &EffOp, eff_params: &[String]) -> bool {
    let mut pv = BTreeSet::new();
    for p in &sig.params {
        ty_vars(p, &mut pv);
    }
    let mut rv = BTreeSet::new();
    ty_vars(&sig.ret, &mut rv);
    rv.into_iter()
        .any(|v| !pv.contains(&v) && !eff_params.contains(&v))
}

// The declared grade of `op`, or `Many` for an op with no signature in scope
// (a compiler-synthesized effect never carries a stricter grade at a user-
// written clause, so the check never bites it).
fn declared_grade(op: &str, cx: &Cx) -> Grade {
    cx.op_sigs
        .get(op)
        .map_or(Grade::Many, |(_, _, sig)| sig.grade)
}

// Reject a handler clause more general than its op's declared grade (the whole
// typing rule: clause grade at most op grade). The caret lands on the clause,
// naming the op, its declared grade, and what the clause did.
fn check_grade(op: &str, clause: Grade, span: Span, cx: &Cx) -> Result<(), TypeError> {
    let declared = declared_grade(op, cx);
    if clause <= declared {
        return Ok(());
    }
    let did = match clause {
        Grade::Never => unreachable!("Never is the least grade, never exceeds a declared grade"),
        Grade::Once => "this clause resumes the continuation",
        Grade::Many => "this clause may resume the continuation more than once",
    };
    let limit = match declared {
        Grade::Never => "which never resumes",
        Grade::Once => "which resumes exactly once, in tail position",
        Grade::Many => unreachable!("Many is the greatest grade, nothing exceeds it"),
    };
    Err(ErrKind::HandlerGradeExceeded {
        op: op.to_string(),
        grade: declared.word().to_string(),
        limit: limit.to_string(),
        did: did.to_string(),
    }
    .at(span))
}

// The grade of a bare (keyword-free) clause, read from how its body uses the
// continuation binder `k`. A single direct tail application is `Once`; no use is
// `Never`; anything else (more than one application, `k` used as a plain value,
// `k` applied under a nested lambda whose call count is unknown, or `k` resumed
// in non-tail position) is `Many`. Typed effect lowering's var erasure
// recomputes the same single-shot classification over Core; this is the
// up-front check. It is conservative, so a clause it cannot prove to be a
// single tail resume is `Many` and a stricter declared grade rejects it. The
// clause body starts in tail position.
fn bare_ctl_grade(body: &S<Expr<Core>>, k: &str) -> Grade {
    // Only a single direct call in tail position qualifies. Descending
    // under a lambda (or into an argument) permanently loses tail position.
    let mut grade = Grade::Never;
    let mut pending = vec![(body, true)];
    while let Some((expr, tail)) = pending.pop() {
        match &expr.node {
            Expr::Var(n) if n == k => return Grade::Many,
            Expr::Call(head, args) if matches!(&head.node,Expr::Var(n) if n==k) => {
                if !tail || grade == Grade::Once {
                    return Grade::Many;
                }
                grade = Grade::Once;
                pending.extend(args.iter().map(|a| (a, false)));
            }
            Expr::If(c, t, f) => {
                pending.extend([(c.as_ref(), false), (t.as_ref(), tail), (f.as_ref(), tail)]);
            }
            Expr::Let(_, v, b) => pending.extend([(v.as_ref(), false), (b.as_ref(), tail)]),
            Expr::Match(scrut, arms) => {
                pending.push((scrut, false));
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        pending.push((g, false));
                    }
                    pending.push((&arm.body, tail));
                }
            }
            node => node.each_child(&mut |child| pending.push((child, false))),
        }
    }
    grade
}

fn check_resumable(op: &str, span: Span, cx: &Cx) -> Result<(), TypeError> {
    if cx
        .op_sigs
        .get(op)
        .is_some_and(|(_, ps, sig)| poly_ret(sig, ps))
    {
        return Err(ErrKind::OpPolymorphicReturn { op: op.to_string() }.at(span));
    }
    Ok(())
}

// Lower handler arm sugar. `once op(ps) => e` is tail-resumptive for `op(ps, k)
// => k(e)`. `val v = e` binds e once before the handler installs, and each `v()`
// in the handled block resumes with it. `never op(ps) => e` never resumes,
// so a free `resume` is a targeted error and the hygienic CONT binder goes
// unused, discarding the captured continuation.
pub(super) struct Clauses<'a> {
    remaining: &'a [HandlerArm],
    cleanup: bool,
    out: Vec<HandlerArm<Core>>,
    vals: Vals,
}

impl<'a> Clauses<'a> {
    pub(super) fn new(arms: &'a [HandlerArm]) -> Self {
        Self {
            remaining: arms,
            cleanup: arms.iter().any(|a| matches!(a, HandlerArm::Finally(_))),
            out: Vec::with_capacity(arms.len()),
            vals: Vec::new(),
        }
    }

    // Validate and enter exactly one clause. Earlier bodies must finish
    // before later diagnostics or fresh names are produced.
    pub(super) fn next(
        &self,
        env: &Vars,
        cx: &Cx,
    ) -> Result<Option<(&'a S<Expr>, Vars)>, TypeError> {
        let Some(arm) = self.remaining.first() else {
            return Ok(None);
        };
        let mut scope = env.clone();
        let mut bind = |p: &String| {
            scope.insert(p.clone(), Binding::Local);
        };
        let body = match arm {
            HandlerArm::Return(name, body) => {
                bind(name);
                body
            }
            HandlerArm::Finally(body) => body,
            HandlerArm::Op(op, ps, k, body) => {
                check_resumable(op, body.span, cx)?;
                for p in ps {
                    bind(p);
                }
                bind(k);
                body
            }
            HandlerArm::Sugar(SugarArm::Once(op, ps, body)) => {
                check_resumable(op, body.span, cx)?;
                check_grade(op, Grade::Once, body.span, cx)?;
                for p in ps {
                    bind(p);
                }
                body
            }
            HandlerArm::Sugar(SugarArm::Val(op, body)) => {
                check_resumable(op, body.span, cx)?;
                check_grade(op, Grade::Once, body.span, cx)?;
                body
            }
            HandlerArm::Sugar(SugarArm::Never(_, ps, body)) => {
                if let Some(bad) = free_resume(body, false) {
                    return Err(ErrKind::NeverClauseResumes.at(bad));
                }
                for p in ps {
                    bind(p);
                }
                body
            }
        };
        Ok(Some((body, scope)))
    }

    pub(super) fn accept(&mut self, body: S<Expr<Core>>, cx: &mut Cx) -> Result<(), TypeError> {
        let (arm, rest) = self.remaining.split_first().expect("pending clause");
        self.remaining = rest;
        self.out.push(match arm {
            HandlerArm::Return(x, _) => HandlerArm::Return(x.clone(), body),
            HandlerArm::Finally(_) => HandlerArm::Finally(body),
            HandlerArm::Op(op, ps, k, source) => {
                let grade = bare_ctl_grade(&body, k);
                check_grade(op, grade, source.span, cx)?;
                if self.cleanup && grade > Grade::Once {
                    return Err(
                        ErrKind::CleanupHandlerClauseMany { op: op.clone() }.at(source.span)
                    );
                }
                HandlerArm::Op(op.clone(), ps.clone(), k.clone(), body)
            }
            HandlerArm::Sugar(SugarArm::Once(op, ps, _)) => {
                let span = body.span;
                let resume = call(evar(CONT, Span::empty(span.start)), vec![body], span);
                HandlerArm::Op(op.clone(), ps.clone(), CONT.into(), resume)
            }
            HandlerArm::Sugar(SugarArm::Val(v, _)) => {
                let tmp = names::val_tmp(cx.next.bump());
                let span = body.span;
                self.vals.push((tmp.clone(), body));
                let resume = call(
                    evar(CONT, Span::empty(span.start)),
                    vec![evar(&tmp, span)],
                    span,
                );
                HandlerArm::Op(v.clone(), Vec::new(), CONT.into(), resume)
            }
            HandlerArm::Sugar(SugarArm::Never(op, ps, _)) => {
                HandlerArm::Op(op.clone(), ps.clone(), CONT.into(), body)
            }
        });
        Ok(())
    }
    pub(super) fn finish(self) -> (Vec<HandlerArm<Core>>, Vals) {
        debug_assert!(self.remaining.is_empty());
        (self.out, self.vals)
    }
}

pub(super) fn wrap_vals(vals: Vals, handled: S<Expr<Core>>, span: Span) -> S<Expr<Core>> {
    vals.into_iter().rev().fold(handled, |acc, (tmp, init)| {
        sp(Expr::Let(tmp, Box::new(init), Box::new(acc)), span)
    })
}

const fn arm_op(a: &HandlerArm) -> Option<&String> {
    match a {
        HandlerArm::Return(..) | HandlerArm::Finally(..) => None,
        HandlerArm::Op(op, ..)
        | HandlerArm::Sugar(
            SugarArm::Once(op, ..) | SugarArm::Never(op, ..) | SugarArm::Val(op, ..),
        ) => Some(op),
    }
}

fn rename_arm(a: HandlerArm, ops: &BTreeMap<String, String>) -> HandlerArm {
    let m = |op: String| ops.get(&op).cloned().unwrap_or(op);
    match a {
        HandlerArm::Return(x, b) => HandlerArm::Return(x, b),
        HandlerArm::Finally(b) => HandlerArm::Finally(b),
        HandlerArm::Op(op, ps, k, b) => HandlerArm::Op(m(op), ps, k, b),
        HandlerArm::Sugar(SugarArm::Once(op, ps, b)) => {
            HandlerArm::Sugar(SugarArm::Once(m(op), ps, b))
        }
        HandlerArm::Sugar(SugarArm::Never(op, ps, b)) => {
            HandlerArm::Sugar(SugarArm::Never(m(op), ps, b))
        }
        HandlerArm::Sugar(SugarArm::Val(op, b)) => HandlerArm::Sugar(SugarArm::Val(m(op), b)),
    }
}

// `with f <- handler { .. }` generalizes the `var` machinery: the handled ops
// are cloned into a fresh private effect (op@f@n, unforgeable since `@` cannot
// appear in source identifiers), `f.op(args)` dispatches to it, the handle here
// discharges it, and the escape analysis keeps the instance from outliving its
// handler.
pub(super) struct Named {
    pub(super) renamed: Vec<HandlerArm>,
    pub(super) scope: Vars,
    pub(super) ops: BTreeSet<String>,
}

pub(super) fn named(
    f: &str,
    arms: &[HandlerArm],
    span: Span,
    env: &Vars,
    cx: &mut Cx,
) -> Result<Named, TypeError> {
    let n = cx.next.bump();
    let mut ops = BTreeMap::new();
    let mut eff = None;
    let mut eff_params = Vec::new();
    let mut decl_ops = Vec::new();
    for op in arms.iter().filter_map(arm_op) {
        let Some((src_eff, src_params, sig)) = cx.op_sigs.get(op) else {
            return Err(ErrKind::UnknownHandlerOp {
                op: op.clone(),
                handler: f.to_string(),
            }
            .at(span)
            .maybe_help(suggest::suggestion(
                op,
                cx.op_sigs.keys().map(|k| names::bare_name(k)),
            )));
        };
        // All handled ops must come from one effect: the private EffectDecl below
        // records a single `eff_params`, so mixing effects would leave later ops'
        // signatures referencing type params that are not in scope.
        match &eff {
            None => {
                eff = Some(src_eff.clone());
                eff_params.clone_from(src_params);
            }
            Some(prev) if prev != src_eff => {
                return Err(ErrKind::HandlerMixesEffects {
                    handler: f.to_string(),
                    first: prev.clone(),
                    second: src_eff.clone(),
                }
                .at(span));
            }
            Some(_) => {}
        }
        let mangled = names::named_op(op, f, n);
        decl_ops.push(EffOp {
            name: mangled.clone(),
            params: sig.params.clone(),
            ret: sig.ret.clone(),
            // The cloned private op keeps the source op's declared grade, so a
            // named handler is checked against the same multiplicity.
            grade: sig.grade,
            span: Span::default(),
        });
        ops.insert(op.clone(), mangled);
    }
    let Some(eff) = eff else {
        return Err(ErrKind::HandlerNoOps {
            handler: f.to_string(),
        }
        .at(span));
    };
    let eff_name = names::named_effect(&eff, f, n);
    for op in &decl_ops {
        cx.op_sigs.insert(
            op.name.clone(),
            (eff_name.clone(), eff_params.clone(), op.clone()),
        );
    }
    cx.effects.push(EffectDecl {
        name: eff_name,
        params: eff_params,
        ops: decl_ops,
        span,
    });
    let renamed: Vec<HandlerArm> = arms.iter().cloned().map(|a| rename_arm(a, &ops)).collect();
    let mut scope = env.clone();
    scope.insert(f.into(), Binding::Instance(InstanceOps::from_names(&ops)));
    Ok(Named {
        renamed,
        scope,
        ops: ops.into_values().collect(),
    })
}

pub(super) fn finish_named(
    f: &str,
    span: Span,
    opset: &BTreeSet<String>,
    body2: S<Expr<Core>>,
    clauses: Clauses<'_>,
    cx: &Cx,
) -> Result<S<Expr<Core>>, TypeError> {
    let (arms2, vals) = clauses.finish();
    if let Some(bad) = escapes(&body2, opset, &cx.ctors) {
        return Err(ErrKind::HandlerEscapes {
            handler: f.to_string(),
        }
        .at(bad));
    }
    let handled = sp(
        Expr::Handle(Box::new(body2), arms2, HandlerMode::Exhaustive),
        span,
    );
    Ok(wrap_vals(vals, handled, span))
}
