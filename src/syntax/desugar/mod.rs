//! Surface desugaring driver and shared constructors.
//!
//! `var x := e` becomes a per-var algebraic effect: reads are `get@x@n(())`,
//! writes are `set@x@n(e)`, and the block runs under a parameter-passing handler
//! applied to the initial value, so the effect is discharged and the enclosing
//! function stays observably pure. (Built in `effects/vars.rs`.)

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use marginalia::Span;

use super::ast::{
    Arm, BigInt, Constraint, Core, Decl, EffOp, EffectDecl, Expr, Fip, Grade, InstanceDecl, IntLit,
    NodeId, Param, Pattern, Phase, Program, Row, Spanned, Suffix, Total, Ty, S,
};
use crate::core::builtins::OUTPUT_BUILTINS;
use crate::error::{ErrKind, TypeError};
use crate::kw;
use crate::names;
use crate::types::coeffect::CoeffectFact;
use crate::types::properties::{declaration_params, Properties, FUNCTION_ENV};
use crate::types::{Checked, Type, TypecheckSeed};
use prism_common::fresh::Fresh;
use prism_common::worklist::{Descend, Stack, Stk};

mod aliases;
mod derive;
mod effects;

pub(crate) use effects::referenced_names;
mod ids;
mod orpat;
mod stable;
mod synonyms;

use aliases::expand_aliases;
use derive::derive_instances;
use effects::{rw, wrap_return, Binding, Vars};
use ids::assign_ids;
use stable::expand_stable;
pub(crate) use stable::{family_lock, routes_to_current, stable_rung_digests};
use synonyms::expand_synonyms;

pub use prism_syntax::sugar::{
    assign_stmt, build_stable, compound_assign, compound_stmt, decl_mods, dot_call, dot_op_removed,
    grade_word_msg, interp_lit, let_pat, let_stmt, mig_dir, open_if, pattern_decl, seq_stmt,
    try_mark, with_rest, with_stmt, IfTail, StableItem, DECLINE_DIM_ARITH, FLIP_CLASS, FLIP_EFFECT,
    FLIP_INSTANCE, GRADE_MANY_CLAUSE, MIGRATE_RESUME, MIGRATE_RET_ORDER,
};

// Per-op record: owning effect name, that effect's type parameters, signature.
pub(super) type OpSig = (String, Vec<String>, EffOp);

// Per-pattern record: declared arity and whether a `make` clause exists.
pub(super) type PatMap = BTreeMap<String, (usize, bool)>;

// Per-fn record: each parameter's name and capture-free default, in order. The
// call rewrite consults it to resolve named arguments and fill omitted defaults.
pub(super) type FnSig = Vec<(String, Option<S<Expr>>)>;

pub(super) struct Cx {
    prelude_range: bool,
    pub(super) next: Fresh,
    pub(super) ctors: BTreeSet<String>,
    // Per constructor: arity and field names (empty when positional). Drives the
    // `?Ctor` prism lowering, which rebuilds the constructor positionally.
    pub(super) ctor_shapes: BTreeMap<String, (usize, Vec<String>)>,
    // Per constructor: how many constructors its type has, so the prism `match`
    // drops its pass-through arm when the paths already cover every constructor.
    pub(super) ctor_total: BTreeMap<String, usize>,
    pub(super) effects: Vec<EffectDecl>,
    pub(super) op_sigs: BTreeMap<String, OpSig>,
    pub(super) errors: BTreeSet<String>,
    pub(super) patterns: PatMap,
    pub(super) fn_sigs: BTreeMap<String, FnSig>,
}

// Hygienic return-type var for a throw op: never resumes, so the checker
// instantiates it fresh at each throw site.
const THROW_RET: &str = "a@throw";

// A one-op effect whose op never resumes (its result is the freshened-per-site
// THROW_RET var pinned to `never`). `fail`, `break`/`continue`, and every
// `error` are all this exact shape, differing only in name and op params.
fn throw_effect(name: String, op_name: String, op_params: Vec<Ty>, span: Span) -> EffectDecl {
    EffectDecl {
        name,
        params: Vec::new(),
        ops: vec![EffOp {
            name: op_name,
            params: op_params,
            ret: Ty::Var(THROW_RET.into()),
            // Never resumes: the poly-return restriction already forces every
            // handler to `never`, so grade Zero states the same fact.
            grade: Grade::Never,
            span: Span::default(),
        }],
        span,
    }
}

// `fail()` is the anonymous twin of an `error`: a builtin one-op effect always
// in scope, so any expression can short-circuit and the row tracks it.
fn inject_fail(prog: &mut Program) {
    prog.effects.push(throw_effect(
        names::FAIL_EFFECT.into(),
        names::FAIL_OP.into(),
        Vec::new(),
        Span::empty(0),
    ));
}

// `break` / `continue` desugar to non-resumable performs of these one-op effects,
// each discharged by a handler the loop desugar installs, so neither ever appears
// in a surfaced row. Always in scope (like `fail`), reusing THROW_RET so the
// checker instantiates the op's result fresh per site and pins it to `never`.
fn inject_loop_effects(prog: &mut Program) {
    for (eff, op) in [
        (names::BREAK_EFFECT, names::BREAK_OP),
        (names::CONTINUE_EFFECT, names::CONTINUE_OP),
    ] {
        prog.effects.push(throw_effect(
            eff.into(),
            op.into(),
            Vec::new(),
            Span::empty(0),
        ));
    }
}

// `return e` desugars to a non-resumable perform of this one-op effect, caught by
// a handler the fn-body desugar wraps around a function that uses it. The op
// carries the value: a polymorphic param (instantiated to the function's result
// type at each `return`) and a never-resume result, so `return` type-checks in any
// position and the surfaced row stays clean.
fn inject_return_effect(prog: &mut Program) {
    // `Return(a)` is parametric in the carried value `a`: a handler picks one `a`
    // for its scope, so every `return` in the same function unifies its value with
    // that one type (the function's result type), exactly as `Emit(a)` ties a
    // stream's element type. The op result is the never-resume var, freshened and
    // restricted to `never` per site.
    prog.effects.push(EffectDecl {
        name: names::RETURN_EFFECT.into(),
        params: vec![names::RETURN_VAL.into()],
        ops: vec![EffOp {
            name: names::RETURN_OP.into(),
            params: vec![Ty::Var(names::RETURN_VAL.into())],
            ret: Ty::Var(THROW_RET.into()),
            grade: Grade::Never,
            span: Span::default(),
        }],
        span: Span::empty(0),
    });
}

// `error Name(T, ..)` is a one-op effect whose op never resumes.
fn lower_errors(prog: &mut Program) -> BTreeSet<String> {
    let mut names_out = BTreeSet::new();
    for e in mem::take(&mut prog.errors) {
        names_out.insert(e.name.clone());
        prog.effects.push(throw_effect(
            e.name.clone(),
            names::throw_op(&e.name),
            e.params,
            e.span,
        ));
    }
    names_out
}

// A `pattern` declaration lowers to hidden top-level functions (`view@P`,
// `make@P`); the map drives the match and call rewrites below.
fn lower_patterns(prog: &mut Program, ctors: &BTreeSet<String>) -> Result<PatMap, TypeError> {
    let mut out = PatMap::new();
    for p in mem::take(&mut prog.patterns) {
        if ctors.contains(&p.name) {
            return Err(ErrKind::PatternClashesCtor {
                name: p.name.clone(),
            }
            .at(p.span));
        }
        // `for` names a concrete type (a monomorphic view from a lambda) or a
        // single-param class (a view dispatched through a class method, so one
        // pattern deconstructs every instance type). In the class form the view
        // clause names the method, whose signature fully types the synthesized
        // view; a `make` would need a construction method, so it is rejected.
        let mut make_ret = None;
        let view = if let Some(cl) = prog.classes.iter().find(|c| c.name == p.for_ty) {
            if p.make.is_some() {
                return Err(ErrKind::ClassPatternHasMake {
                    name: p.name.clone(),
                }
                .at(p.span));
            }
            let Expr::Var(method) = &p.view.node else {
                return Err(ErrKind::ClassPatternViewNotMethod {
                    name: p.name.clone(),
                    class: p.for_ty.clone(),
                }
                .at(p.view.span));
            };
            let Some(mty) = cl.methods.iter().find(|m| &m.name == method).map(|m| &m.ty) else {
                return Err(ErrKind::PatternViewUnknownMethod {
                    method: method.clone(),
                    class: p.for_ty.clone(),
                }
                .at(p.view.span));
            };
            let fun = match mty {
                Ty::Forall(_, b) => b.as_ref(),
                t => t,
            };
            let Ty::Fun(ps, _, ret) = fun else {
                return Err(ErrKind::ViewMethodNotFunction {
                    method: method.clone(),
                }
                .at(p.view.span));
            };
            if ps.len() != 1 {
                return Err(ErrKind::ViewMethodArity {
                    method: method.clone(),
                }
                .at(p.view.span));
            }
            let tv = Ty::Var(cl.param.clone());
            let ret_ty = ret.as_ref().clone();
            let body = call(evar(method, p.span), vec![evar("_x", p.span)], p.span);
            let mut d = lift_lam(
                names::pat_view(&p.name),
                lam1("_x", body, p.span),
                p.span,
                kw::VIEW,
                &p.name,
            )?;
            d.params[0].ty = Some(tv.clone());
            d.ret = Some(ret_ty);
            d.constraints = vec![Constraint {
                class: p.for_ty.clone(),
                ty: tv,
                span: p.span,
            }];
            d
        } else if let Some(data) = prog.types.iter().find(|d| d.name == p.for_ty) {
            let fty = Ty::Con(
                p.for_ty.clone(),
                data.params.iter().cloned().map(Ty::Var).collect(),
            );
            make_ret = Some(fty.clone());
            let mut d = lift_lam(
                names::pat_view(&p.name),
                p.view.clone(),
                p.span,
                kw::VIEW,
                &p.name,
            )?;
            d.params[0].ty = Some(fty);
            d
        } else {
            return Err(ErrKind::PatternForUnknownType {
                name: p.name.clone(),
                ty: p.for_ty.clone(),
            }
            .at(p.span));
        };
        if out
            .insert(p.name.clone(), (p.params.len(), p.make.is_some()))
            .is_some()
        {
            return Err(ErrKind::DuplicateDecl {
                kind: "pattern".into(),
                name: p.name.clone(),
            }
            .at(p.span));
        }
        // Splice both fns at the first fn declared after this pattern, so source
        // order is preserved across several patterns (each inserted fn carries
        // the pattern's own span, so a later pattern lands after them). Inserting
        // make then view at the same index leaves [view, make]; the order between
        // a pattern's own two fns is irrelevant, since they resolve by name.
        let at = prog
            .fns
            .iter()
            .position(|d| d.span.start > p.span.start)
            .unwrap_or(prog.fns.len());
        if let Some(mk) = p.make {
            let mut d = lift_lam(names::pat_make(&p.name), mk, p.span, kw::MAKE, &p.name)?;
            d.ret = make_ret;
            prog.fns.insert(at, d);
        }
        prog.fns.insert(at, view);
    }
    Ok(out)
}

// Fold a function's trailing `where` bindings into nested `let`s around its
// body. Bindings are let*-scoped: the first is outermost, so each sees those
// before it (non-recursive, matching the language's plain `let`).
fn fold_wheres(d: &mut Decl) {
    if d.wheres.is_empty() {
        return;
    }
    let span = d.body.span;
    // Zero-width `let` wrappers: the original body alone keeps its span (and
    // therefore its tooltip); each `where` binding's expression keeps its own
    // honest parsed span.
    let anchor = Span::empty(span.start);
    let body = mem::replace(&mut d.body, sp(Expr::Unit, span));
    d.body = mem::take(&mut d.wheres)
        .into_iter()
        .rev()
        .fold(body, |acc, (n, v)| {
            sp(Expr::Let(n, Box::new(v), Box::new(acc)), anchor)
        });
}

// Lower a pattern clause body into a hidden top-level function. A `view`/`make`
// clause must be written as a lambda (`view` takes the scrutinee, `make` one
// argument per pattern parameter); a bare expression (e.g. a plain function
// reference) has no parameters to bind and is rejected with a pointed error
// rather than reaching the constructor blindly.
fn lift_lam(
    name: String,
    mut lam: S<Expr>,
    span: Span,
    clause: &str,
    pat: &str,
) -> Result<Decl, TypeError> {
    let clause_span = lam.span;
    let Expr::Lam(params, body) = &mut lam.node else {
        return Err(ErrKind::PatternClauseNotLambda {
            clause: clause.to_string(),
            pat: pat.to_string(),
        }
        .at(clause_span));
    };
    Ok(Decl {
        name,
        params: mem::take(params),
        ret: None,
        eff: None,
        eff_tail: None,
        constraints: Vec::new(),
        body: mem::replace(body, sp(Expr::Unit, clause_span)),
        wheres: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        konst: false,
        test: false,
        total: Total::No,
        fip: Fip::No,
        replayable: false,
        no_alloc: false,
        bounded_stack: false,
        linear: false,
        span,
    })
}

// A later definition replaces an earlier one of the same name, so user
// functions shadow the prelude. Matches the interpreter's env semantics and
// keeps codegen from emitting the dead earlier copy.
fn shadow_fns(prog: &mut Program) {
    let mut seen = BTreeSet::new();
    let mut kept: Vec<Decl> = prog
        .fns
        .drain(..)
        .rev()
        .filter(|d| seen.insert(d.name.clone()))
        .collect();
    kept.reverse();
    prog.fns = kept;
}

// How a diagnostic names the effect that owns an operation: the effect itself,
// plus the module its declaration came from. A root-program effect carries no
// module path and is named alone; a prelude one is named as the prelude, whose
// module path is a compiler-owned spelling no source can write.
fn effect_origin(effect: &str) -> String {
    let module = names::module_of(effect);
    let bare = names::bare_name(effect);
    if module.is_empty() {
        format!("effect `{bare}`")
    } else if module == names::PRELUDE_MODULE {
        format!("effect `{bare}` in the prelude")
    } else {
        format!("effect `{bare}` in module `{module}`")
    }
}

// Ops dispatch by name within a module, so a redeclared effect or op would
// silently shadow an earlier one (including the prelude's Emit). Reject it up
// front. This is the earliest phase that sees every declaration a program
// compiles: the resolver has already merged the imported modules in and given
// each module's operations their canonical names, so two operations reaching the
// same name here really do collide, whichever entry path (single file, project
// build, seeded module check) got us here.
fn check_effect_dups(prog: &Program) -> Result<(), TypeError> {
    let mut effs = BTreeSet::new();
    let mut ops: BTreeMap<&str, (&str, Span)> = BTreeMap::new();
    for e in &prog.effects {
        if let Some((_, reason)) = crate::names::RESERVED_SEAM_EFFECTS
            .iter()
            .find(|(n, _)| *n == e.name)
        {
            return Err(ErrKind::ReservedEffectName {
                name: e.name.clone(),
                reason: (*reason).to_string(),
            }
            .at(e.span));
        }
        if !effs.insert(e.name.as_str()) {
            return Err(ErrKind::DuplicateDecl {
                kind: "effect".into(),
                name: e.name.clone(),
            }
            .at(e.span));
        }
        for op in &e.ops {
            if let Some((prev, prev_span)) = ops.insert(&op.name, (&e.name, e.span)) {
                let op_name = names::bare_name(&op.name).to_string();
                return Err(ErrKind::DuplicateEffectOp {
                    op: op_name.clone(),
                    first: prev.to_string(),
                    second: e.name.clone(),
                }
                .at(e.span)
                .label(
                    prev_span,
                    format!("`{op_name}` is first declared by {}", effect_origin(prev)),
                )
                .with_help(format!(
                    "rename the operation in {}, or handle it through its own effect",
                    effect_origin(&e.name)
                )));
            }
        }
    }
    Ok(())
}

// Reject any usage row that survives in a type. One walk over every surface
// position that carries a `Ty` (fn signatures, class methods, instance heads,
// contexts and methods, data constructors, effect operations, synonyms, and
// aliases), one diagnostic shape, so no reserved fact can acquire a meaning by
// slipping through a position this pass does not visit.
fn reject_coeffect_tys(prog: &Program) -> Result<(), TypeError> {
    // Preorder over an explicit stack, so the first offending position in
    // source order is the one reported.
    fn check(t: &Ty, span: Span) -> Result<(), TypeError> {
        let mut root = Some(t);
        let mut pending = Vec::new();
        while let Some(t) = root.take().or_else(|| pending.pop()) {
            let start = pending.len();
            match t {
                Ty::Coeffect(inner, row) => {
                    // An unwired fact is always the reserved-fact error.
                    if let Some(f) = row.first_unwired() {
                        return Err(ErrKind::CoeffectFactUnimplemented {
                            fact: f.to_string(),
                        }
                        .at(span));
                    }
                    // A wired callable-contract row (`@ once` / `@ many` / `@ portable`,
                    // optionally joined by the `@ noalloc` certificate) on a function
                    // type is a valid contract; it flows to the type checker, and the
                    // allocation certificate is proved or demanded at the claim-check
                    // seam. Anything else is misplaced, with the fix chosen by what the
                    // row is: a closure contract on a non-function type has no closure
                    // boundary to constrain, while a declaration claim on a
                    // non-function type (`@ noalloc` / `@ bounded_stack` / `@ linear`)
                    // belongs at the fn root and `@ noescape` is admitted only on a
                    // function domain (below).
                    if row.is_callable_contract() && matches!(**inner, Ty::Fun(..)) {
                        pending.push(inner.as_ref());
                    } else if row.is_closure_contract() {
                        return Err(ErrKind::CoeffectUsageRowMisplaced {
                            row: row.to_string(),
                        }
                        .at(span));
                    } else {
                        return Err(ErrKind::CoeffectRowMisplaced {
                            row: row.to_string(),
                        }
                        .at(span));
                    }
                }
                // A function type's domain may carry the scoped-token contract
                // (`(Builder @ noescape) -> a`): the callback promises that argument
                // does not outlive the call. Admitted here, positionally, and nowhere
                // else; the manual walk mirrors `each_child` for `Fun` (domains, row
                // label arguments, return) so no position is skipped.
                Ty::Fun(doms, row, ret) => {
                    pending.extend(doms.iter().map(|d| match d {
                        Ty::Coeffect(inner, drow)
                            if drow.first_unwired().is_none() && drow.is_noescape_only() =>
                        {
                            inner.as_ref()
                        }
                        other => other,
                    }));
                    if let Row::Cons(labels, _) = row {
                        pending.extend(labels.iter().flat_map(|l| &l.args));
                    }
                    pending.push(ret.as_ref());
                }
                _ => t.each_child(&mut |c| pending.push(c)),
            }
            pending[start..].reverse();
        }
        Ok(())
    }
    let check_decl = |d: &Decl| -> Result<(), TypeError> {
        for p in &d.params {
            if let Some(t) = &p.ty {
                check(t, d.span)?;
            }
        }
        if let Some(t) = &d.ret {
            check(t, d.span)?;
        }
        Ok(())
    };
    for d in &prog.fns {
        check_decl(d)?;
    }
    for c in &prog.classes {
        for m in &c.methods {
            check(&m.ty, c.span)?;
        }
    }
    for i in &prog.instances {
        check(&i.head, i.span)?;
        for c in &i.context {
            check(&c.ty, i.span)?;
        }
        for m in &i.methods {
            check_decl(m)?;
        }
    }
    for ty in &prog.types {
        for c in &ty.ctors {
            for a in &c.args {
                check(a, ty.span)?;
            }
            if let Some(fs) = &c.fields {
                for (_, ft) in fs {
                    check(ft, ty.span)?;
                }
            }
        }
    }
    for e in &prog.effects {
        for op in &e.ops {
            for p in &op.params {
                check(p, e.span)?;
            }
            check(&op.ret, e.span)?;
        }
    }
    for s in &prog.synonyms {
        check(&s.ty, s.span)?;
    }
    for a in &prog.aliases {
        for label in &a.labels {
            for arg in &label.args {
                check(arg, a.span)?;
            }
        }
    }
    Ok(())
}

// A parameter annotated `((..) -> ..) @ once`: a usage row carrying `once` on a
// function type.
fn is_once_param(p: &Param) -> bool {
    matches!(&p.ty, Some(Ty::Coeffect(inner, row))
        if matches!(**inner, Ty::Fun(..)) && row.multiplicity() == Some(CoeffectFact::Once))
}

// Enforce the `@ once` linearity contract on closure parameters: each is used at
// most once in the body, and only directly (as a call head `g(x)` or a direct
// argument `h(g)`). Aliasing (`let x = g`), capture under a lambda, or any other
// occurrence forces the `many` verdict, since the number of uses is then
// unbounded. Branches take the max (only one runs); sequenced positions sum. This
// complements the type checker's contravariant subsumption, which catches handing
// a `@ once` closure to a `@ many` context; here we catch the direct reuse the
// types alone would let through.
fn check_once_linearity(prog: &Program) -> Result<(), TypeError> {
    for d in &prog.fns {
        for p in &d.params {
            if is_once_param(p) && once_uses(&d.body, &p.name) > 1 {
                return Err(ErrKind::OnceUsedMoreThanOnce {
                    fn_name: d.name.clone(),
                    param: p.name.clone(),
                }
                .at(d.span));
            }
        }
    }
    Ok(())
}

// Uses of `name` in `e`, clamped to the once lattice (0, 1, or 2 meaning "more
// than once or unbounded"). A use is `name` appearing as a call head or a direct
// argument; any other occurrence returns 2 (an escape). Sequenced positions sum
// (clamped), branches take the max.
fn once_uses(e: &S<Expr>, name: &str) -> usize {
    Stack::new()
        .enter(|stk| once_uses_at(stk, e, name))
        .finish()
}

#[allow(
    clippy::future_not_send,
    reason = "the future runs to completion on the thread that created it"
)]
async fn once_uses_at(stk: &mut Stk, e: &S<Expr>, name: &str) -> usize {
    let cap = |n: usize| n.min(2);
    match &e.node {
        // A bare occurrence not consumed as a call head or direct argument below:
        // aliased, captured, returned, or otherwise escaping.
        Expr::Var(n) if n == name => 2,
        Expr::Call(f, args) => {
            let mut total = match &f.node {
                Expr::Var(n) if n == name => 1,
                _ => stk.descend(|stk| once_uses_at(stk, f, name)).await,
            };
            for a in args {
                let u = match &a.node {
                    Expr::Var(n) if n == name => 1,
                    _ => stk.descend(|stk| once_uses_at(stk, a, name)).await,
                };
                total = cap(total + u);
            }
            total
        }
        // A lambda body may run any number of times, so capturing `name` escapes.
        // A parameter that shadows `name` rebinds it: the body's occurrences are a
        // different variable and do not count.
        Expr::Lam(params, b) => {
            if params.iter().any(|p| p.name == name) {
                0
            } else {
                usize::from(stk.descend(|stk| once_uses_at(stk, b, name)).await > 0) * 2
            }
        }
        Expr::If(c, t, el) => cap(stk.descend(|stk| once_uses_at(stk, c, name)).await
            + stk
                .descend(|stk| once_uses_at(stk, t, name))
                .await
                .max(stk.descend(|stk| once_uses_at(stk, el, name)).await)),
        // The bound value is in the outer scope; the body sees `name` only when the
        // let binder does not shadow it.
        Expr::Let(binder, v, b) => {
            let body = if binder.as_str() == name {
                0
            } else {
                stk.descend(|stk| once_uses_at(stk, b, name)).await
            };
            cap(stk.descend(|stk| once_uses_at(stk, v, name)).await + body)
        }
        Expr::Match(s, arms) => {
            let mut branch = 0;
            for a in arms {
                let mut binds = Vec::new();
                pat_binds(&a.pat, &mut binds);
                // An arm pattern that rebinds `name` makes guard and body refer
                // to the fresh binding.
                if binds.iter().any(|b| b == name) {
                    continue;
                }
                let mut uses = stk.descend(|stk| once_uses_at(stk, &a.body, name)).await;
                if let Some(g) = &a.guard {
                    uses += stk.descend(|stk| once_uses_at(stk, g, name)).await;
                }
                branch = branch.max(cap(uses));
            }
            cap(stk.descend(|stk| once_uses_at(stk, s, name)).await + branch)
        }
        _ => {
            let mut children = Vec::new();
            e.node.each_child(&mut |c| children.push(c));
            let mut total = 0;
            for c in children {
                total = cap(total + stk.descend(|stk| once_uses_at(stk, c, name)).await);
            }
            total
        }
    }
}

// A parameter annotated `((..) -> ..) @ portable`.
fn is_portable_param<P: Phase>(p: &Param<P>) -> bool {
    matches!(&p.ty, Some(Ty::Coeffect(inner, row)) if matches!(**inner, Ty::Fun(..)) && row.is_portable())
}

// Collect every free variable of `e` (occurrences not bound by an enclosing
// lambda, `let`, or match arm). Conservative around surface sugar: a form this
// does not special-case recurses through `each_child` with the current binder
// scope, so a name it cannot prove bound is reported free (a false capture only
// costs a diagnostic).
fn free_names<P: Phase>(e: &S<Expr<P>>, bound: &mut Vec<String>, out: &mut BTreeSet<String>) {
    let mut pending = vec![Scoped::Expr(e)];
    while let Some(task) = pending.pop() {
        let e = match task {
            Scoped::Expr(e) => e,
            Scoped::Bind(name) => {
                bound.push(name.clone());
                continue;
            }
            Scoped::Arm(a) => {
                pending.push(Scoped::Leave(bound.len()));
                pat_binds(&a.pat, bound);
                pending.push(Scoped::Expr(&a.body));
                pending.extend(a.guard.as_ref().map(Scoped::Expr));
                continue;
            }
            Scoped::Leave(base) => {
                bound.truncate(base);
                continue;
            }
        };
        let start = pending.len();
        match &e.node {
            Expr::Var(n) => {
                if !bound.contains(n) {
                    out.insert(n.clone());
                }
            }
            Expr::Lam(params, body) => {
                pending.extend([Scoped::Expr(body), Scoped::Leave(bound.len())]);
                bound.extend(params.iter().map(|p| p.name.clone()));
            }
            Expr::Let(name, v, b) => pending.extend([
                Scoped::Expr(v),
                Scoped::Bind(name),
                Scoped::Expr(b),
                Scoped::Leave(bound.len()),
            ]),
            Expr::Match(scrut, arms) => {
                pending.push(Scoped::Expr(scrut));
                pending.extend(arms.iter().map(Scoped::Arm));
            }
            other => other.each_child(&mut |c| pending.push(Scoped::Expr(c))),
        }
        pending[start..].reverse();
    }
}

// One step of the free-name walk: visit a subtree, bring a binder into scope,
// or drop back to the scope depth recorded where a binding form was entered.
enum Scoped<'a, P: Phase> {
    Expr(&'a S<Expr<P>>),
    Bind(&'a String),
    Arm(&'a Arm<P>),
    Leave(usize),
}

// The names a pattern binds, appended to `out`.
fn pat_binds(p: &S<Pattern>, out: &mut Vec<String>) {
    let mut root = Some(p);
    let mut pending = Vec::new();
    while let Some(p) = root.take().or_else(|| pending.pop()) {
        match &p.node {
            Pattern::Var(n) => out.push(n.clone()),
            // Alternatives bind the same names, so the first one names them all.
            Pattern::Or(alts) => pending.extend(alts.first()),
            other => {
                let start = pending.len();
                other.each_child(&mut |s| pending.push(s));
                pending[start..].reverse();
            }
        }
    }
}

// Enforce the `@ portable` mobility contract: a closure passed to a `@ portable`
// parameter may capture only names that travel to a fresh runtime: a top-level
// function or constructor (a content-addressed code reference), another
// `@ portable` parameter of the enclosing function (a relay), or a
// portable-typed parameter or local `let` (scalar data). Any other captured
// free variable (a local closure, a `var` cell, a handler op, a nonportable
// value) is rejected.
//
// A `let` is portable data when its value says so on its face (a literal, or an
// ascription to a portable type) or when the type inference gave it passes the
// same judgment. The contract is therefore checked twice. This pass runs before
// inference and refuses what no type could rescue (a captured closure literal,
// a `var` cell, a nonportable parameter), so those keep their own diagnostic
// rather than surfacing as a contract mismatch; every other `let` is taken on
// trust here and decided by [`check_portable_captures_checked`].
fn check_portable_captures(prog: &Program, seed: &TypecheckSeed) -> Result<(), TypeError> {
    check_portable_captures_with(prog, None, seed, |_, v| {
        matches!(v.node, Expr::Lam(..)).then(|| FUNCTION_ENV.to_owned())
    })
}

/// The authoritative `@ portable` capture check, over the checked program: a
/// `let` that is not portable on its face is judged by its inferred type.
pub(crate) fn check_portable_captures_checked(
    prog: &Program<Core>,
    checked: &Checked,
    seed: &TypecheckSeed,
) -> Result<(), TypeError> {
    check_portable_captures_with(prog, Some(checked), seed, |portable, v| {
        if immediate_portable(v, portable) {
            return None;
        }
        checked.facts.node_type(v.id).map_or_else(
            || Some("missing binding type".into()),
            |ty| portable.check_capture(ty).err(),
        )
    })
}

fn check_portable_captures_with<'a, P: Phase>(
    prog: &'a Program<P>,
    checked: Option<&'a Checked>,
    seed: &'a TypecheckSeed,
    let_reason: impl Fn(&Properties, &S<Expr<P>>) -> Option<String>,
) -> Result<(), TypeError> {
    let mut portable_params: BTreeMap<&str, Vec<usize>> = prog
        .fns
        .iter()
        .filter_map(|d| {
            let idxs: Vec<usize> = d
                .params
                .iter()
                .enumerate()
                .filter(|(_, p)| is_portable_param(p))
                .map(|(i, _)| i)
                .collect();
            (!idxs.is_empty()).then_some((d.name.as_str(), idxs))
        })
        .collect();
    for (name, decl) in seed.environment().iter() {
        let indices: Vec<_> = declaration_params(decl)
            .iter()
            .enumerate()
            .filter_map(|(i, t)| {
                matches!(t,Type::Coeffect(_,row) if row.is_portable()).then_some(i)
            })
            .collect();
        if !indices.is_empty() {
            portable_params.entry(name.as_str()).or_insert(indices);
        }
    }
    if portable_params.is_empty() {
        return Ok(());
    }
    let external = seed
        .environment()
        .keys()
        .map(|n| n.as_str())
        .filter(|n| !seed.effect_operations().contains_key(*n));
    let mut code_names: BTreeSet<&str> = prog
        .fns
        .iter()
        .map(|d| d.name.as_str())
        .chain(external)
        .collect();
    for t in &prog.types {
        for c in &t.ctors {
            code_names.insert(c.name.as_str());
        }
    }
    let walk = PortableWalk {
        portable_params,
        portable: Properties::with_imports(
            prog,
            seed.data_types()
                .iter()
                .map(|(n, d)| (n.as_str(), d.param_names(), &d.evidence)),
        ),
        code_names,
        let_reason,
    };
    let schemes: BTreeMap<_, _> = checked
        .into_iter()
        .flat_map(|c| &c.defs.decls)
        .map(|d| (d.name.as_str(), declaration_params(&d.ty)))
        .collect();
    for d in &prog.fns {
        let ok = d
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let reason = if is_portable_param(p) {
                    None
                } else if let Some(ty) = schemes.get(d.name.as_str()).and_then(|args| args.get(i)) {
                    walk.portable.check_capture(ty).err()
                } else if let Some(ty) = &p.ty {
                    walk.portable.refusal(ty)
                } else {
                    // Defer unannotated parameters until checking supplies a scheme.
                    checked.map(|_| "missing parameter type".to_owned())
                };
                (p.name.clone(), reason)
            })
            .collect();
        walk.calls(&d.body, &ok)?;
    }
    Ok(())
}

fn immediate_portable<P: Phase>(v: &S<Expr<P>>, portable: &Properties) -> bool {
    match &v.node {
        Expr::Int(_)
        | Expr::Float(_)
        | Expr::Char(_)
        | Expr::Bool(_)
        | Expr::Unit
        | Expr::Str(_) => true,
        Expr::Ann(_, t) => portable.judge(t),
        _ => false,
    }
}

struct PortableWalk<'a, F> {
    portable_params: BTreeMap<&'a str, Vec<usize>>,
    portable: Properties,
    code_names: BTreeSet<&'a str>,
    let_reason: F,
}

impl<F> PortableWalk<'_, F> {
    fn calls<P: Phase>(
        &self,
        e: &S<Expr<P>>,
        ok: &BTreeMap<String, Option<String>>,
    ) -> Result<(), TypeError>
    where
        F: Fn(&Properties, &S<Expr<P>>) -> Option<String>,
    {
        // A `let` scopes its name over the body: admitted when its value is
        // portable data, and withdrawn when it shadows an admitted name with
        // anything else. `scopes` holds the admissions of every `let` body the
        // walk is inside, innermost last.
        let mut scopes: Vec<BTreeMap<String, Option<String>>> = Vec::new();
        let mut pending = vec![Capture::Visit(e)];
        while let Some(task) = pending.pop() {
            let ok = scopes.last().unwrap_or(ok);
            let e = match task {
                Capture::Visit(e) => e,
                Capture::Enter(name, v) => {
                    let mut inner = ok.clone();
                    inner.insert(name.clone(), (self.let_reason)(&self.portable, v));
                    scopes.push(inner);
                    continue;
                }
                Capture::Leave => {
                    scopes.pop();
                    continue;
                }
            };
            let start = pending.len();
            match &e.node {
                Expr::Let(name, v, body) => pending.extend([
                    Capture::Visit(v),
                    Capture::Enter(name, v),
                    Capture::Visit(body),
                    Capture::Leave,
                ]),
                node => {
                    if let Expr::Call(f, args) = node {
                        if let Expr::Var(name) = &f.node {
                            if let Some(idxs) = self.portable_params.get(name.as_str()) {
                                for &i in idxs {
                                    if let Some(arg) = args.get(i) {
                                        self.arg(arg, ok)?;
                                    }
                                }
                            }
                        }
                    }
                    node.each_child(&mut |c| pending.push(Capture::Visit(c)));
                }
            }
            pending[start..].reverse();
        }
        Ok(())
    }

    // A single argument flowing into a `@ portable` parameter.
    fn arg<P: Phase>(
        &self,
        arg: &S<Expr<P>>,
        ok: &BTreeMap<String, Option<String>>,
    ) -> Result<(), TypeError> {
        let allowed = |name: &str| {
            ok.get(name)
                .map_or_else(|| self.code_names.contains(name), Option::is_none)
        };
        let bad = |subject: String| {
            let reason = ok.get(&subject).and_then(Option::as_ref);
            let err = ErrKind::PortableCapturesNonportable { subject }.at(arg.span);
            Err(if let Some(note) = reason {
                err.note(note.clone())
            } else {
                err
            })
        };
        match &arg.node {
            Expr::Lam(params, body) => {
                let mut bound: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                let mut free = BTreeSet::new();
                free_names(body, &mut bound, &mut free);
                for name in &free {
                    if !allowed(name) {
                        return bad(name.clone());
                    }
                }
                Ok(())
            }
            // A bare code reference or a relayed `@ portable` value is already
            // portable.
            Expr::Var(g) if allowed(g) => Ok(()),
            Expr::Var(g) => bad(g.clone()),
            _ => bad("a computed closure".into()),
        }
    }
}

// One step of the portable-capture walk: visit a subtree, or enter or leave the
// scope of a `let` body once its value has been walked.
enum Capture<'a, P: Phase> {
    Visit(&'a S<Expr<P>>),
    Enter(&'a String, &'a S<Expr<P>>),
    Leave,
}

// A wired-in declaration or effect that later passes assume is already on the
// program. Injections cannot fail and cannot reject, so they carry no result.
type Injection = fn(&mut Program);

// The injections, in the order they run, before any surface pass reads the
// program. `desugar_pass_order` pins the sequence.
const INJECTIONS: &[(&str, Injection)] = &[
    ("shadow_fns", shadow_fns),
    ("inject_fail", inject_fail),
    ("inject_loop_effects", inject_loop_effects),
    ("inject_return_effect", inject_return_effect),
];

// One whole-program surface pass. A `Check` only reads the program and rejects
// it; a `Rewrite` may replace parts of it. Keeping the two apart is what makes
// the order auditable: a `Check` has to run while the shape it rejects is still
// on the tree, so moving one past a `Rewrite` that erases that shape disarms it
// silently.
enum Pass {
    PortableCaptures,
    Check(fn(&Program) -> Result<(), TypeError>),
    Rewrite(fn(&mut Program) -> Result<(), TypeError>),
}

impl Pass {
    fn run(&self, prog: &mut Program, seed: &TypecheckSeed) -> Result<(), TypeError> {
        match *self {
            Self::Check(f) => f(prog),
            Self::PortableCaptures => check_portable_captures(prog, seed),
            Self::Rewrite(f) => f(prog),
        }
    }
}

// The whole-program surface passes, in the order they run. The order is the
// contract, so it lives here as data rather than as a statement sequence: each
// entry's comment says what it depends on having already happened, and
// `desugar_pass_order` pins the list so a reordering is a visible diff. The name
// sits beside the pass rather than inside it, as it does for an injection: a
// pass is selected by position here, never by name lookup, so only the order
// test reads it.
const SURFACE_PASSES: &[(&str, Pass)] = &[
    // Runs on the program `lower_errors` has already lowered, so a repeated
    // `error Foo`, an `error` colliding with an `effect` of the same name, and a
    // throw-op clashing with another effect's op are all rejected here rather
    // than silently overwriting.
    ("check_effect_dups", Pass::Check(check_effect_dups)),
    // Expand `stable` blocks into rung types, ladder functions, and synonyms
    // before deriving (the rungs derive their codecs) and synonym expansion (the
    // current-rung version tag is a synonym), and before the frozen goldens are
    // gated against the recomputed per-rung shape digests.
    ("expand_stable", Pass::Rewrite(expand_stable)),
    // Every usage row still inside a type is rejected here, before synonym and
    // alias expansion can copy one into other positions: the single wired fact
    // (`@ noalloc` at a `fn` return root) was lifted onto the decl flag at
    // parse, so anything left is a reserved fact or a misplaced certificate.
    ("reject_coeffect_tys", Pass::Check(reject_coeffect_tys)),
    ("check_once_linearity", Pass::Check(check_once_linearity)),
    ("check_portable_captures", Pass::PortableCaptures),
    ("expand_synonyms", Pass::Rewrite(expand_synonyms)),
    ("expand_aliases", Pass::Rewrite(expand_aliases)),
];

/// # Errors
/// Fails on malformed sugar, reported as a type error.
pub fn desugar(prog: Program) -> Result<Program<Core>, TypeError> {
    desugar_with_scope(prog, &BTreeMap::new(), &BTreeMap::new())
}

/// Desugar with imported class and helper canonical names supplied by checked
/// dependency interfaces. This lets a module expand `deriving` without merging
/// dependency implementation ASTs into its body.
///
/// # Errors
/// Fails on malformed sugar, reported as a type error.
pub fn desugar_with_scope(
    prog: Program,
    external_classes: &BTreeMap<String, String>,
    external_values: &BTreeMap<String, String>,
) -> Result<Program<Core>, TypeError> {
    desugar_seeded(
        prog,
        external_classes,
        external_values,
        &TypecheckSeed::default(),
    )
}

pub(crate) fn desugar_seeded(
    prog: Program,
    external_classes: &BTreeMap<String, String>,
    external_values: &BTreeMap<String, String>,
    seed: &TypecheckSeed,
) -> Result<Program<Core>, TypeError> {
    lower_program(prog, external_classes, external_values, seed).map(|(program, _)| program)
}

/// The implicit handler installed on a resolved entry point, before inference.
///
/// # Errors
/// Returns the same lowering errors as [`desugar`].
pub fn entry_handler(prog: Program) -> Result<Option<&'static str>, TypeError> {
    if !prog.fns.iter().any(|f| f.name == names::ENTRY_POINT) {
        return Ok(None);
    }
    lower_program(
        prog,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &TypecheckSeed::default(),
    )
    .map(|(_, handler)| handler)
}

fn lower_program(
    mut prog: Program,
    external_classes: &BTreeMap<String, String>,
    external_values: &BTreeMap<String, String>,
    seed: &TypecheckSeed,
) -> Result<(Program<Core>, Option<&'static str>), TypeError> {
    for (_, inject) in INJECTIONS {
        inject(&mut prog);
    }
    // Sequenced rather than manifested: it hands back the error-name set the
    // rest of desugaring carries in `Cx`, so it does not fit the pass shape.
    // Errors lower here, before the surface passes, so their synthesized
    // throw-effects and throw-ops take part in `check_effect_dups`.
    let errors = lower_errors(&mut prog);
    for (_, pass) in SURFACE_PASSES {
        pass.run(&mut prog, seed)?;
    }
    // Sequenced rather than manifested: it reads the imported class and helper
    // names, which are arguments to this function and not program state. It
    // runs after every entry in `SURFACE_PASSES`, in particular after
    // `expand_stable`, whose rungs derive their codecs here.
    derive_instances(&mut prog, external_classes, external_values)?;
    let ctors: BTreeSet<String> = prog
        .types
        .iter()
        .flat_map(|d| d.ctors.iter().map(|c| c.name.clone()))
        .collect();
    let ctor_shapes: BTreeMap<String, (usize, Vec<String>)> = prog
        .types
        .iter()
        .flat_map(|d| &d.ctors)
        .map(|c| {
            let fields = c
                .fields
                .as_ref()
                .map_or_default(|fs| fs.iter().map(|(n, _)| n.clone()).collect());
            (c.name.clone(), (c.args.len(), fields))
        })
        .collect();
    let ctor_total: BTreeMap<String, usize> = prog
        .types
        .iter()
        .flat_map(|d| d.ctors.iter().map(move |c| (c.name.clone(), d.ctors.len())))
        .collect();
    let patterns = lower_patterns(&mut prog, &ctors)?;
    let op_sigs = prog
        .effects
        .iter()
        .flat_map(|e| {
            e.ops.iter().map(|op| {
                (
                    op.name.clone(),
                    (e.name.clone(), e.params.clone(), op.clone()),
                )
            })
        })
        .collect();
    let fn_sigs = prog
        .fns
        .iter()
        .map(|d| {
            let ps = d
                .params
                .iter()
                .map(|p| (p.name.clone(), p.default.clone()))
                .collect();
            (d.name.clone(), ps)
        })
        .collect();
    let mut cx = Cx {
        prelude_range: prog
            .fns
            .iter()
            .rev()
            .find(|d| d.name == names::SRANGE)
            .is_some_and(|d| d.span.start < prog.prelude_end),
        next: Fresh::new(),
        ctors,
        ctor_shapes,
        ctor_total,
        effects: Vec::new(),
        op_sigs,
        errors,
        patterns,
        fn_sigs,
    };
    let mut fns = Vec::with_capacity(prog.fns.len());
    for mut d in mem::take(&mut prog.fns) {
        fold_wheres(&mut d);
        fns.push(core_decl(d, &mut cx)?);
    }
    let handler = wrap_main_world(&mut fns);
    let mut instances = Vec::with_capacity(prog.instances.len());
    for i in prog.instances {
        let mut methods = Vec::with_capacity(i.methods.len());
        for mut m in i.methods {
            fold_wheres(&mut m);
            methods.push(core_decl(m, &mut cx)?);
        }
        instances.push(InstanceDecl {
            name: i.name,
            class: i.class,
            head: i.head,
            context: i.context,
            methods,
            module: i.module,
            span: i.span,
        });
    }
    prog.effects.append(&mut cx.effects);
    let mut out = Program {
        types: prog.types,
        effects: prog.effects,
        errors: prog.errors,
        aliases: prog.aliases,
        synonyms: prog.synonyms,
        classes: prog.classes,
        instances,
        // Consumed by `expand_stable` above into ordinary types/fns/instances.
        stable: Vec::new(),
        canonicals: prog.canonicals,
        patterns: Vec::new(),
        fns,
        // Surface-only proof declarations: never lowered, dropped at `Core`.
        logic_fns: Vec::new(),
        imports: prog.imports,
        exports: prog.exports,
        opaques: prog.opaques,
        deprecated: prog.deprecated,
        prelude_captures: prog.prelude_captures,
        prelude_end: prog.prelude_end,
    };
    assign_ids(&mut out);
    effects::check_noescape_contracts(&out)?;
    Ok((out, handler))
}

// Wrap `main` in the default world handler `run_io` so top-level capability IO
// works without the user installing a handler. Only applied when the program
// defines `run_io` (the prelude does) and `main` reaches a capability wrapper, so
// pure programs and the prelude-free corpus stay untouched and pay nothing.
// Wrapping only on demand also keeps the fused world handler clear of programs
// whose body reifies an inner handler, where a wrap-over-reified-handler would
// otherwise surface a backend divergence.
//
// The trigger is the surface wrappers (`names::CAP_WRAPPERS`), not the raw
// capability operations, so a program that performs a capability directly and
// installs its own handler (`run_io(\() -> rng_rand())`) is left unwrapped. The
// wrapper names and the Replay/output names are single-sourced in `names`/
// `builtins`, and a drift guard test checks each to its prelude definition.
fn wrap_main_world(fns: &mut [Decl<Core>]) -> Option<&'static str> {
    let names: BTreeSet<&str> = fns.iter().map(|d| d.name.as_str()).collect();
    if !names.contains(names::RUN_IO) || !names.contains(names::ENTRY_POINT) {
        return None;
    }
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for d in fns.iter() {
        edges.insert(d.name.clone(), effects::referenced_names(&d.body));
    }
    let mut reachable: BTreeSet<String> = BTreeSet::new();
    let mut queue = vec![names::ENTRY_POINT.to_string()];
    while let Some(n) = queue.pop() {
        if !reachable.insert(n.clone()) {
            continue;
        }
        if let Some(refs) = edges.get(&n) {
            queue.extend(refs.iter().filter(|r| names.contains(r.as_str())).cloned());
        }
    }
    let reaches_cap = names::CAP_WRAPPERS.iter().any(|w| reachable.contains(*w));
    // `print`/`println` route through `Output` only when the Replay machinery is
    // imported (see `elaborate`); only then does a printing `main` need the world
    // handler to discharge the output ops. Without it, output lowers directly and
    // wrapping a reified-handler body in `run_io` would diverge on the backend.
    let uses_replay = names::REPLAY_DRIVERS.iter().any(|f| names.contains(*f))
        || names::INCR_REPLAY_DRIVERS
            .iter()
            .any(|f| names.contains(*f));
    let reaches_output = uses_replay
        && reachable.iter().any(|n| {
            edges
                .get(n)
                .is_some_and(|refs| OUTPUT_BUILTINS.iter().any(|o| refs.contains(*o)))
        });
    if !reaches_cap && !reaches_output {
        return None;
    }
    if let Some(d) = fns.iter_mut().find(|d| d.name == names::ENTRY_POINT) {
        let span = d.body.span;
        let body = mem::replace(&mut d.body, sp(Expr::Unit, span));
        let action = lam1(names::UNIT_ARG, body, span);
        d.body = call(evar(names::RUN_IO, span), vec![action], span);
        return Some(names::RUN_IO);
    }
    None
}

// Retarget the policy-neutral `run_cooperative` to a concrete scheduler chosen by
// the `--scheduler` flag. `run_cooperative(main) = run_async(main)` by definition;
// this rebuilds its body to forward to `target` instead, so a program calling
// `run_cooperative` follows the deployment's default without any source change.
// `run_async`/`run_lifo` callers are untouched: only this one entry is neutral. A
// no-op when the program does not import `Concurrent`.
pub fn retarget_cooperative(prog: &mut Program<Core>, target: &str) {
    if let Some(d) = prog
        .fns
        .iter_mut()
        .find(|d| d.name == names::RUN_COOPERATIVE)
    {
        let span = d.body.span;
        let args = d.params.iter().map(|p| evar(&p.name, span)).collect();
        d.body = call(evar(target, span), args, span);
    }
}

// Rewrite a surface `Decl` into a core one: its body loses all sugar via `rw`,
// `where`s are already folded, and parameter defaults (consumed by the call
// rewrite) drop, so no surface expression survives.
fn core_decl(d: Decl, cx: &mut Cx) -> Result<Decl<Core>, TypeError> {
    // A `return` in the body desugars to a perform discharged by a handler wrapped
    // here, at the function boundary, so the early exit cannot leak past the fn.
    let src = wrap_param_pats(&d.params, wrap_return(d.body, cx));
    let body = rw(&src, &seed(&d.params), cx)?;
    let params = d
        .params
        .into_iter()
        .map(|p| Param {
            name: p.name,
            ty: p.ty,
            borrow: p.borrow,
            pat: None,
            default: None,
        })
        .collect();
    Ok(Decl {
        name: d.name,
        params,
        ret: d.ret,
        eff: d.eff,
        eff_tail: d.eff_tail,
        constraints: d.constraints,
        body,
        wheres: Vec::new(),
        // Contracts and the `decreases` measure are surface-only proof data: they
        // carry no runtime meaning and are dropped here at the `Core` boundary, so
        // an edit touching only a `requires`/`ensures`/`decreases` clause leaves
        // executable Core byte-identical.
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        konst: d.konst,
        // Test membership survives to Core: the test lane's discovery reads it
        // off the checked program. Neutral because production mode strips test
        // declarations before desugar, and `test` never enters the Core hash.
        test: d.test,
        total: Total::No,
        fip: d.fip,
        replayable: d.replayable,
        no_alloc: d.no_alloc,
        bounded_stack: d.bounded_stack,
        linear: d.linear,
        span: d.span,
    })
}

/// # Errors
/// Fails on malformed sugar, reported as a type error.
pub fn desugar_expr(e: &S<Expr>) -> Result<S<Expr<Core>>, TypeError> {
    let mut cx = Cx {
        prelude_range: false,
        next: Fresh::new(),
        ctors: BTreeSet::new(),
        ctor_shapes: BTreeMap::new(),
        ctor_total: BTreeMap::new(),
        effects: Vec::new(),
        op_sigs: BTreeMap::new(),
        errors: BTreeSet::new(),
        patterns: PatMap::new(),
        fn_sigs: BTreeMap::new(),
    };
    let mut out = rw(e, &Vars::new(), &mut cx)?;
    ids::assign_expr_ids(&mut out);
    Ok(out)
}

// A parameter written as a pattern is matched against its own binder around the
// body: `fn area(Circle(r)) = e` becomes `fn area(arg@0) = match arg@0 of
// Circle(r) => e`. The leftmost parameter's match is outermost, so a later
// pattern's binders cannot capture an earlier one's. The wrapper is an ordinary
// surface match, so alternation and nesting inside a parameter pattern are
// expanded by the same path as any other pattern and nothing new reaches Core.
// The argument is already a value when the body runs, so introducing the match
// forces nothing that was not forced before.
pub(super) fn wrap_param_pats(params: &[Param], body: S<Expr>) -> S<Expr> {
    params.iter().rev().fold(body, |acc, p| {
        let Some(pat) = &p.pat else { return acc };
        let span = pat.span;
        let arm = Arm {
            pat: pat.clone(),
            guard: None,
            body: acc,
            alt: false,
        };
        sp(Expr::Match(Box::new(evar(&p.name, span)), vec![arm]), span)
    })
}

// A function body's initial scope: its parameters, so a call of a global fn
// they shadow bypasses the named/default-argument rewrite.
fn seed(params: &[Param]) -> Vars {
    params
        .iter()
        .map(|p| (p.name.clone(), Binding::Local))
        .collect()
}

pub(super) const fn spat(node: Pattern, span: Span) -> S<Pattern> {
    Spanned {
        id: NodeId::DUMMY,
        synth: false,
        node,
        span,
    }
}

pub(super) fn eint<P: Phase>(i: usize, span: Span) -> S<Expr<P>> {
    sp(
        Expr::Int(IntLit {
            value: BigInt::from(i),
            suffix: Suffix::None,
        }),
        span,
    )
}

pub(crate) use prism_syntax::ast::{call, evar, sp};

pub(super) fn lam1<P: Phase>(p: &str, body: S<Expr<P>>, span: Span) -> S<Expr<P>> {
    let param = Param {
        name: p.into(),
        ty: None,
        borrow: false,
        pat: None,
        default: None,
    };
    sp(Expr::Lam(vec![param], Box::new(body)), span)
}

// Even args are segments, odd args are holes: each hole renders through the
// type-directed `show` (identity on String) and the pieces fold into
// right-nested concat, so holes evaluate left to right.
pub(in crate::syntax::desugar) fn expand_interp(
    args: impl Iterator<Item = S<Expr<Core>>>,
    span: Span,
) -> Result<S<Expr<Core>>, TypeError> {
    let mut pieces = Vec::new();
    for (i, h) in args.enumerate() {
        if i % 2 == 0 {
            if !matches!(&h.node, Expr::Str(s) if s.is_empty()) {
                pieces.push(h);
            }
        } else {
            let z = Span::empty(h.span.end);
            pieces.push(call(evar(names::DISPLAY_FN, z), vec![h], z));
        }
    }
    let Some(last) = pieces.pop() else {
        return Err(ErrKind::EmptyInterpolation.at(span));
    };
    // Zero-width concat machinery, then stamp the literal's span on the
    // outermost node alone: the whole interpolation hovers as one String (or,
    // for a lone hole, its display call does), and each hole keeps its own
    // honest range.
    let anchor = Span::empty(span.start);
    let mut out = pieces.into_iter().rev().fold(last, |acc, p| {
        call(evar("concat", anchor), vec![p, acc], anchor)
    });
    out.span = span;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{INJECTIONS, SURFACE_PASSES};

    // The desugar order is a contract carried by the manifests above, not by the
    // order of statements in `desugar_with_scope`. Pinning both sequences here
    // makes a reordering a visible diff rather than a silent behavior change.
    // Two lists, not one: `lower_errors` runs between them and `derive_instances`
    // after them, neither of which fits the pass shape.
    #[test]
    fn desugar_pass_order() {
        let injections: Vec<&str> = INJECTIONS.iter().map(|(n, _)| *n).collect();
        assert_eq!(
            injections,
            [
                "shadow_fns",
                "inject_fail",
                "inject_loop_effects",
                "inject_return_effect",
            ]
        );
        let passes: Vec<&str> = SURFACE_PASSES.iter().map(|(n, _)| *n).collect();
        assert_eq!(
            passes,
            [
                "check_effect_dups",
                "expand_stable",
                "reject_coeffect_tys",
                "check_once_linearity",
                "check_portable_captures",
                "expand_synonyms",
                "expand_aliases",
            ]
        );
    }
}
