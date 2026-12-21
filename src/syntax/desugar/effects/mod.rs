//! Scope-directed effect rewrite: var cells, named handlers, view patterns.
//!
//! `mod.rs` holds the shared scope types and the orchestrating tree-walker
//! (`rw`/`rw_sugar`); each cohesive transform lives in a sibling module:
//! [`vars`] (`var` cells), [`handlers`] (arm sugar + named instances),
//! [`views`] (view patterns), [`defaults`] (named-arg/default filling).

use std::collections::BTreeMap;

use marginalia::Span;

use super::orpat::{expand_arms, pat_vars};
use super::{call, evar, lam1, sp, wrap_param_pats, Cx};
use super::{eint, expand_interp};
use crate::error::{ErrKind, TypeError};
use crate::names::{self, COMPOSE, RET, UNIT_ARG};
use crate::syntax::ast::{
    BinOp, Core, Expr, HandlerArm, HandlerMode, Marker, Param, Qualifier, Sugar, SugarArm, Surface,
    Ty, S,
};

mod contracts;
mod defaults;
mod escape;
mod handlers;
mod paths;
mod vars;
mod views;

pub(in crate::syntax::desugar) use contracts::check_noescape_contracts;

pub(crate) use escape::referenced_names;
use handlers::wrap_vals;

use views::{check_views, rw_view_match};

// Lambda parameters carry no defaults in source (only top-level `fn`s do), so a
// surface lambda param maps to a core one unchanged but for the dropped slot.
fn core_param(p: &Param) -> Param<Core> {
    Param {
        name: p.name.clone(),
        ty: p.ty.clone(),
        borrow: p.borrow,
        pat: None,
        default: None,
    }
}

// What a desugar-scoped name stands for: a `var`'s get/put ops, a named handler
// instance's map from user op names to its private mangled ops, or an ordinary
// local that shadows any top-level fn of the same name (so its calls bypass the
// named/default-argument rewrite).
#[derive(Clone)]
pub(super) struct VarOps {
    pub get: String,
    pub put: String,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct SurfaceOpName(String);

#[derive(Clone)]
struct PrivateOpName(String);

#[derive(Clone)]
pub(super) struct InstanceOps(BTreeMap<SurfaceOpName, PrivateOpName>);

impl InstanceOps {
    fn from_names(ops: &BTreeMap<String, String>) -> Self {
        Self(
            ops.iter()
                .map(|(surface, private)| {
                    (
                        SurfaceOpName(surface.clone()),
                        PrivateOpName(private.clone()),
                    )
                })
                .collect(),
        )
    }

    fn get(&self, name: &str) -> Option<&str> {
        self.0
            .get(&SurfaceOpName(name.to_string()))
            .map(|name| name.0.as_str())
    }
}

#[derive(Clone)]
pub(super) enum Binding {
    Var(VarOps),
    Instance(InstanceOps),
    Local,
}

// Lexical children need a snapshot, including bindings shadowed by the
// child. Share unchanged paths instead of copying all earlier lets.
pub(super) type Vars<T = Binding> = imbl::OrdMap<String, T>;

fn bind_local<T: Clone>(env: &Vars<T>, name: String, binding: T) -> Vars<T> {
    let mut child = env.clone();
    child.insert(name, binding);
    child
}

mod walk;
pub(super) use walk::rw;

fn expand(e: &S<Expr>, env: &Vars, cx: &Cx) -> Result<S<Expr<Core>>, TypeError> {
    let span = e.span;
    let node: Expr<Core> = match &e.node {
        Expr::Marker(Marker::With) => {
            return Err(ErrKind::WithNotLast.at(span));
        }
        // `Try`/`Interp` markers only ever appear as a call head, handled by the
        // `Call` arms below; a bare one is unreachable, but surface an error
        // rather than crash if a malformed marker reaches here.
        Expr::Marker(Marker::Try | Marker::Interp) => {
            return Err(TypeError::InternalInvariant {
                msg: "stray interpolation or `?` marker".into(),
            });
        }
        Expr::Var(x) => match env.get(x) {
            Some(Binding::Var(ops)) => {
                // Tooltip discipline: the synthesized `get` callee and unit
                // argument are zero-width (position-anchored for diagnostics),
                // so the get call is the one node carrying the occurrence's
                // span and the occurrence hovers as the cell's value type.
                let anchor = Span::empty(span.start);
                return Ok(call(
                    evar(&ops.get, anchor),
                    vec![sp(Expr::Unit, anchor)],
                    span,
                ));
            }
            Some(Binding::Instance(_)) => {
                return Err(ErrKind::InstanceNotValue { name: x.clone() }.at(span));
            }
            Some(Binding::Local) => Expr::Var(x.clone()),
            None => {
                if cx.patterns.contains_key(x) {
                    return Err(ErrKind::PatternNotValue { name: x.clone() }.at(span));
                }
                Expr::Var(x.clone())
            }
        },
        Expr::Hole(name) => Expr::Hole(name.clone()),
        Expr::Int(i) => Expr::Int(i.clone()),
        Expr::Float(x) => Expr::Float(*x),
        Expr::Char(c) => Expr::Char(*c),
        Expr::Bool(b) => Expr::Bool(*b),
        Expr::Unit => Expr::Unit,
        Expr::Str(s) => Expr::Str(s.clone()),
        _ => unreachable!("structural node reached surface expansion"),
    };
    Ok(sp(node, span))
}

// Each surface-only form rebuilds a sugar-free surface tree (a handler, a
// stream, a field access) and re-runs `rw` on it, except `var`/named-handler
// which have their own driver; nothing here returns sugar.
// Evaluate each receiver and key in source order, then rebuild inside out.
// The formatter still sees the surface read-back until this point.
fn index_to_var_set(
    mut recv: &S<Expr>,
    key: &S<Expr>,
    mut value: S<Expr>,
    span: Span,
    cx: &mut Cx,
) -> Result<S<Expr>, TypeError> {
    let mut keys = vec![key];
    while let Expr::Index(inner, key) = &recv.node {
        keys.push(key);
        recv = inner;
    }
    let Expr::Var(name) = &recv.node else {
        return Err(ErrKind::IndexAssignBaseNotVar.at(recv.span));
    };
    let compound = value.synth
        && matches!(&value.node, Expr::Bin(_, lhs, _) if lhs.synth && matches!(lhs.node, Expr::Index(..)));
    let mut bindings = Vec::new();
    let mut updates = Vec::new();
    let mut base = recv.clone();
    while let Some(key) = keys.pop() {
        let mut index = key.clone();
        if !keys.is_empty() || compound {
            base = paths::bind_once(base, &mut bindings, cx);
            index = paths::bind_once(index, &mut bindings, cx);
        }
        let read = || {
            sp(
                Expr::Index(Box::new(base.clone()), Box::new(index.clone())),
                span,
            )
        };
        if keys.is_empty() && compound {
            if let Expr::Bin(_, lhs, _) = &mut value.node {
                **lhs = read();
            }
        }
        let next = (!keys.is_empty()).then(read);
        updates.push((base, index));
        let Some(child) = next else { break };
        base = child;
    }
    for (base, key) in updates.into_iter().rev() {
        value = sp(
            Expr::IndexSet(Box::new(base), Box::new(key), Box::new(value)),
            span,
        );
    }
    let value = paths::with_bindings(bindings, value, span);
    Ok(sp(
        Expr::Sugar(Sugar::Assign(name.clone(), Box::new(value))),
        span,
    ))
}

fn rw_sugar(s: &Sugar<Surface>, span: Span, env: &Vars, cx: &mut Cx) -> Result<S<Expr>, TypeError> {
    match s {
        Sugar::NamedHandle(..) | Sugar::VarDecl(..) | Sugar::Assign(..) | Sugar::Throw(..) => {
            unreachable!("handled in the scope walker")
        }
        Sugar::ReadPath(base, steps) => paths::read_path(base, steps, cx, span),
        // `recv[key] := value` rebinds the root `var`; recover the equivalent
        // `root := index_set(..)` surface form and rewrite that, so var-read
        // rewriting and the `put` emission go through the `Assign` path above.
        Sugar::IndexAssign(recv, key, value) => {
            index_to_var_set(recv, key, (**value).clone(), span, cx)
        }
        // One nested handle per catch arm, first arm innermost. Each level is
        // a `never` clause for that error's throw op plus an identity
        // return; the rebuilt tree goes back through rw so the Final
        // machinery (resume rejection, CONT rewrite) applies.
        Sugar::TryCatch(body, arms) => {
            let mut acc = (**body).clone();
            for a in arms {
                if !cx.errors.contains(&a.name) {
                    return Err(ErrKind::NotDeclaredError {
                        name: a.name.clone(),
                    }
                    .at(a.span));
                }
                let arity = cx.op_sigs[&names::throw_op(&a.name)].2.params.len();
                if a.binders.len() != arity {
                    return Err(ErrKind::CatchArmArity {
                        name: a.name.clone(),
                        arity,
                        got: a.binders.len(),
                    }
                    .at(a.span));
                }
                let harms = final_handler(
                    names::throw_op(&a.name),
                    a.binders.clone(),
                    a.body.clone(),
                    a.span,
                );
                acc = sp(
                    Expr::Handle(Box::new(acc), harms, HandlerMode::Exhaustive),
                    a.span,
                );
            }
            Ok(acc)
        }
        // `for x in s, <quals> do body`: install a consumer handler over the
        // producer, run the qualifier-folded body per element via a tail-
        // resumptive emit clause, result Unit. `break`/`continue` retrofit the
        // same way as `while`: a `continue` handler wraps each element's body so
        // the emit clause resumes to the next element, and a `break` handler wraps
        // the whole consumer so it abandons the producer (its suspended
        // continuation drops the same way a `??`/`fail` escape does).
        Sugar::For(x, s, quals, body) => {
            // `break`/`continue` may appear in a qualifier guard/bind, not only the
            // body; those must be caught by this loop, so scan the qualifiers too.
            let (mut has_break, mut has_continue) = loop_ctl_used(body);
            for q in quals {
                let (b, c) = match q {
                    Qualifier::Guard(g) | Qualifier::Bind(_, g) => loop_ctl_used(g),
                };
                has_break = has_break || b;
                has_continue = has_continue || c;
            }
            // Introducing a counter cell costs more interpreter work than
            // Emit when there is no mutable state to promote with it.
            if quals.is_empty()
                && !has_continue
                && env
                    .values()
                    .any(|binding| matches!(binding, Binding::Var(_)))
                && cx.prelude_range
                && !env.contains_key(names::SRANGE)
            {
                if let Some(range) = counted_loop(x, s, body, span, cx) {
                    return Ok(range);
                }
            }
            let inner = fold_quals(quals, (**body).clone(), span, cx);
            let inner = wrap_if(has_continue, names::CONTINUE_OP, inner, span);
            let run = call((**s).clone(), vec![sp(Expr::Unit, s.span)], s.span);
            let arms = vec![
                HandlerArm::Sugar(SugarArm::Once("emit".into(), vec![x.clone()], inner)),
                HandlerArm::Return(RET.into(), sp(Expr::Unit, span)),
            ];
            let consumer = sp(
                Expr::Handle(Box::new(run), arms, HandlerMode::Exhaustive),
                span,
            );
            let full = wrap_if(has_break, names::BREAK_OP, consumer, span);
            Ok(full)
        }
        Sugar::While(cond, body) => Ok(rw_while(cond.as_deref(), body, span, cx)),
        // `break` / `continue`: non-resumable performs of the internal loop-control
        // effects, caught by the handlers `rw_while` installs around the loop.
        Sugar::Break => Ok(call(evar(names::BREAK_OP, span), Vec::new(), span)),
        Sugar::Continue => Ok(call(evar(names::CONTINUE_OP, span), Vec::new(), span)),
        // `return e`: perform the internal `Return` op carrying `e`, caught by the
        // handler `wrap_return` installs around the enclosing function body.
        Sugar::Return(e) => Ok(call(
            evar(names::RETURN_OP, span),
            vec![(**e).clone()],
            span,
        )),
        // `[ head for x in s ]` with no qualifiers is exactly a mapped stream, so
        // lower it to `scollect(smap(s, \x -> head))`: the head map is a stream
        // combinator that fuses with the collecting fold. The general form below
        // hands `scollect` a first-class effectful thunk (the qualifier-folded
        // for-consumer), which cannot fuse and reifies into the free monad, one
        // eff-op cell per element. Both paths evaluate `s` once, in emission order,
        // and produce the identical list; this one just stays on the fused tier.
        Sugar::Comp(head, x, s, quals) if quals.is_empty() => {
            // Zero-width machinery: the collecting call alone carries the
            // comprehension's span, so `[h for x in s]` hovers as its list
            // type; `h` and `s` keep their own honest spans.
            let anchor = Span::empty(span.start);
            let f = lam1(x, (**head).clone(), Span::empty(head.span.start));
            let mapped = call(evar(names::SMAP_FN, anchor), vec![(**s).clone(), f], anchor);
            Ok(call(evar(names::SCOLLECT_FN, anchor), vec![mapped], span))
        }
        // `[ head for x in s, <quals> ]`: re-emit the head from a thunk-stream
        // and collect the emits into a list with `scollect`. The guards and binds
        // fold around the head inside the for-consumer, so this path keeps them.
        Sugar::Comp(head, x, s, quals) => {
            let emit_head = call(
                evar(names::EMIT_OP, head.span),
                vec![(**head).clone()],
                head.span,
            );
            let body = sp(
                Expr::Sugar(Sugar::For(
                    x.clone(),
                    s.clone(),
                    quals.clone(),
                    Box::new(emit_head),
                )),
                span,
            );
            let thunk = lam1(UNIT_ARG, body, span);
            Ok(call(evar(names::SCOLLECT_FN, span), vec![thunk], span))
        }
        // `a ?? b`: a `Fail`-discarding handler over `a` that returns `b` on
        // failure; a `Fail` raised by `b` itself escapes to the outer context.
        Sugar::Default(a, b) => {
            let arms = final_handler(names::FAIL_OP.into(), Vec::new(), (**b).clone(), span);
            Ok(sp(
                Expr::Handle(a.clone(), arms, HandlerMode::Exhaustive),
                span,
            ))
        }
        // `transact body else fallback`: snapshot every live `var` with its get
        // op, run body in a `Fail`-discarding handler, and on failure restore
        // each var with its put op before yielding `fallback`. The restoring puts
        // and the snapshots hit the outer var handlers, so a failed body's
        // mutations drop with the continuation and pre-transaction values are
        // re-established. Vars declared inside body are not in `env` here, so they
        // are correctly left untouched.
        Sugar::Transact(body, fallback) => {
            let vars: Vec<(String, String)> = env
                .values()
                .filter_map(|b| match b {
                    Binding::Var(ops) => Some((ops.get.clone(), ops.put.clone())),
                    _ => None,
                })
                .collect();
            let snaps: Vec<String> = vars
                .iter()
                .map(|_| names::snapshot(cx.next.bump()))
                .collect();
            let mut restore = (**fallback).clone();
            for ((_, put), snap) in vars.iter().zip(&snaps).rev() {
                let put_call = call(evar(put, span), vec![evar(snap, span)], span);
                restore = sp(
                    Expr::Let(UNIT_ARG.into(), Box::new(put_call), Box::new(restore)),
                    span,
                );
            }
            let arms = final_handler(names::FAIL_OP.into(), Vec::new(), restore, span);
            let mut handled = sp(
                Expr::Handle(body.clone(), arms, HandlerMode::Exhaustive),
                span,
            );
            for ((get, _), snap) in vars.iter().zip(&snaps).rev() {
                let get_call = call(evar(get, span), vec![sp(Expr::Unit, span)], span);
                handled = sp(
                    Expr::Let(snap.clone(), Box::new(get_call), Box::new(handled)),
                    span,
                );
            }
            Ok(handled)
        }
        // A quotation is spliced into a string literal against its own unit's
        // text, before name resolution. One reaching here means the unit was
        // parsed with the pure surface entry rather than the compilation one.
        Sugar::Reflect(kind, name) => Err(TypeError::InternalInvariant {
            msg: format!("unspliced quotation of `{} {name}`", kind.as_str()),
        }),
        Sugar::Probe(name, body) => {
            validate_probe_name(name, span)?;
            let gate = call(
                evar("probe_enabled", span),
                vec![sp(Expr::Str(name.clone()), span)],
                span,
            );
            let branch = sp(
                Expr::If(
                    Box::new(gate),
                    Box::new((**body).clone()),
                    Box::new(sp(Expr::Unit, span)),
                ),
                span,
            );
            Ok(branch)
        }
        // `a?.b` is `force(a).b`: a `None` makes `force` raise `Fail`, so the
        // access is failable and chains short-circuit to the nearest handler.
        // The synthesized `force` machinery is zero-width so the field access
        // alone carries the segment's span: hovering `a?.b` reads as the field.
        Sugar::OptChain(a, field) => {
            let anchor = Span::empty(span.start);
            let forced = call(evar(names::FORCE_FN, anchor), vec![(**a).clone()], anchor);
            let access = sp(Expr::FieldAccess(Box::new(forced), field.clone()), span);
            Ok(access)
        }
        Sugar::Cons(..) | Sugar::PathJoin(..) => {
            unreachable!("binary operators scheduled as calls")
        }
        // `[a..z]` / `[a, b..z]`: the prefix sets the start, and its first two
        // (when present) the step; the rest of the prefix is redundant.
        Sugar::Range(pre, hi) => {
            let (f, mut args) = if pre.len() >= 2 {
                ("enum_from_then_to", vec![pre[0].clone(), pre[1].clone()])
            } else {
                ("enum_from_to", vec![pre[0].clone()])
            };
            args.push((**hi).clone());
            // Zero-width callee: the enum call alone carries the range's span,
            // so `[a..z]` hovers as its list type.
            Ok(call(evar(f, Span::empty(span.start)), args, span))
        }
        // `f >> g` lowers to `\x -> g(f(x))`, `f << g` to `\x -> f(g(x))`. The
        // bound name is unforgeable, so the synthesized lambda cannot capture.
        Sugar::Compose(forward, f, g) => {
            let (outer, inner) = if *forward { (g, f) } else { (f, g) };
            // Zero-width internals: the lambda alone carries the composition's
            // span, so `f >> g` hovers as the composed function type.
            let anchor = Span::empty(span.start);
            let xv = evar(COMPOSE, anchor);
            let inner_call = call((**inner).clone(), vec![xv], anchor);
            let body = call((**outer).clone(), vec![inner_call], anchor);
            let param = Param {
                name: COMPOSE.into(),
                ty: None,
                borrow: false,
                pat: None,
                default: None,
            };
            Ok(sp(Expr::Lam(vec![param], Box::new(body)), span))
        }
    }
}

fn validate_probe_name(name: &str, span: Span) -> Result<(), TypeError> {
    let valid = !name.is_empty()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b':' | b'-'));
    if valid {
        return Ok(());
    }
    Err(ErrKind::InvalidProbeName.at(span))
}

// Nested Emit consumers can retain one continuation per iteration. Fuse
// the prelude producer with its consumer before constructing those handlers.
// Bounds run under Emit in the general translation, so only move expressions
// that cannot emit. Evaluate each once, before binding the iteration variable.
fn counted_loop(
    x: &str,
    seq: &S<Expr>,
    body: &S<Expr>,
    span: Span,
    cx: &mut Cx,
) -> Option<S<Expr>> {
    fn plain(e: &S<Expr>) -> bool {
        let mut work = vec![e];
        while let Some(node) = work.pop() {
            match &node.node {
                Expr::Int(_) | Expr::Var(_) => {}
                Expr::Bin(BinOp::Add | BinOp::Sub, a, b) => work.extend([a.as_ref(), b.as_ref()]),
                _ => return false,
            }
        }
        true
    }
    let Expr::Call(f, args) = &seq.node else {
        return None;
    };
    let [lo, hi] = args.as_slice() else {
        return None;
    };
    if !matches!(&f.node, Expr::Var(n) if n == names::SRANGE) || !plain(lo) || !plain(hi) {
        return None;
    }
    let fresh = cx.next.bump();
    let index = format!("index@{fresh}");
    let limit = format!("limit@{fresh}");
    let read = || Box::new(evar(&index, span));
    let bound = |e: &S<Expr>| Box::new(sp(Expr::Ann(Box::new(e.clone()), Ty::Int), e.span));
    let cond = sp(
        Expr::Bin(BinOp::Lt, read(), Box::new(evar(&limit, span))),
        span,
    );
    let next = sp(Expr::Bin(BinOp::Add, read(), Box::new(eint(1, span))), span);
    let step = sp(
        Expr::Sugar(Sugar::Assign(index.clone(), Box::new(next))),
        span,
    );
    let action = sp(Expr::Ann(Box::new(body.clone()), Ty::Unit), body.span);
    let block = sp(
        Expr::Let(UNIT_ARG.into(), Box::new(action), Box::new(step)),
        span,
    );
    let iteration = sp(Expr::Let(x.into(), read(), Box::new(block)), span);
    let driver = sp(
        Expr::Sugar(Sugar::While(Some(Box::new(cond)), Box::new(iteration))),
        span,
    );
    let loop_body = sp(Expr::Let(limit, bound(hi), Box::new(driver)), span);
    Some(sp(
        Expr::Sugar(Sugar::VarDecl(index, bound(lo), Box::new(loop_body))),
        span,
    ))
}

// `while cond do body` / `loop body` desugar to the tail-recursive prelude
// `while_loop(cond, body)`. The condition and body are each wrapped in a thunk so
// they re-run per iteration; the thunks close over the ambient `var` State effect,
// so mutations thread through the enclosing var handlers, and `loop` passes a
// constant-`true` condition. `while_loop`'s self-call is in tail position, so the
// loop runs in constant stack with no per-iteration allocation, and because
// `while_loop` is unconstrained and effect-polymorphic, a break/continue-free loop
// adds no effect of its own (pay-as-you-go). The call head is a synthesized node,
// keyed for dispatch by its own `NodeId`, so it never aliases a real dispatch site.
fn rw_while(cond: Option<&S<Expr>>, body: &S<Expr>, span: Span, cx: &mut Cx) -> S<Expr> {
    // Pay-as-you-go: a loop adds a control handler only for the keyword it uses.
    // `continue` ends the current iteration, so its handler wraps each body run;
    // `break` exits the loop, so its handler wraps the whole driver call. `break`
    // performed in the body forwards through the continue handler (a different
    // effect) out to the break handler. Both are `never`, so neither label
    // surfaces. A nested loop captures its own break/continue, so the scan stops
    // at one.
    let (has_break, has_continue) = loop_ctl_used(body);
    let body = wrap_if(has_continue, names::CONTINUE_OP, body.clone(), span);
    let body_thunk = sp(Expr::Lam(Vec::new(), Box::new(body)), span);
    // An unconditional `loop` that cannot `break` never returns, so it lowers to
    // the bottom-typed `forever` and can stand as the body of a function of any
    // result type whose only exits are early `return`s. Every other loop can fall
    // through (a false `while` condition, or a `break`), so it lowers to the
    // Unit-typed `repeat_while`.
    let driver = if cond.is_none() && !has_break {
        let head = evar(names::FOREVER, synth_span(cx));
        call(head, vec![body_thunk], span)
    } else {
        let cond_expr = cond.cloned().unwrap_or_else(|| sp(Expr::Bool(true), span));
        let cond_thunk = sp(Expr::Lam(Vec::new(), Box::new(cond_expr)), span);
        let head = evar(names::REPEAT_WHILE, synth_span(cx));
        call(head, vec![cond_thunk, body_thunk], span)
    };
    wrap_if(has_break, names::BREAK_OP, driver, span)
}

// A `never` handler that catches one loop-control op and yields `()`: as a
// final clause the continuation is dropped, so catching `break` abandons the loop
// and catching `continue` abandons the current iteration. The return arm also
// yields `()`, so the handled block has type Unit either way (the driver ignores
// the body's value and the loop itself yields Unit).
fn loop_ctl_handler(op: &str, body: S<Expr>, span: Span) -> S<Expr> {
    let arms = vec![
        HandlerArm::Sugar(SugarArm::Never(op.into(), Vec::new(), sp(Expr::Unit, span))),
        HandlerArm::Return(RET.into(), sp(Expr::Unit, span)),
    ];
    sp(
        Expr::Handle(Box::new(body), arms, HandlerMode::Exhaustive),
        span,
    )
}

// Wrap `body` in `loop_ctl_handler` for `op` only when the loop actually uses
// that control keyword (pay-as-you-go); otherwise return `body` untouched.
fn wrap_if(used: bool, op: &str, body: S<Expr>, span: Span) -> S<Expr> {
    if used {
        loop_ctl_handler(op, body, span)
    } else {
        body
    }
}

// A `never` handler that catches one op, binds its carried values and yields
// the clause body, with an identity return arm (the handled block keeps its
// normal result). The twin of `loop_ctl_handler`, which instead yields Unit.
fn final_handler(op: String, binders: Vec<String>, body: S<Expr>, span: Span) -> Vec<HandlerArm> {
    vec![
        HandlerArm::Sugar(SugarArm::Never(op, binders, body)),
        HandlerArm::Return(RET.into(), evar(RET, span)),
    ]
}

// Wrap a function body in a `never` handler for the internal `Return` effect
// when it uses `return`, so `return e` exits the function with `e`. The op arm
// binds the carried value and yields it; the return arm passes the normal result
// through. Both have the function's result type, the effect is fully discharged,
// and a return-free body is returned untouched (pay-as-you-go).
pub(super) fn wrap_return(body: S<Expr>, cx: &mut Cx) -> S<Expr> {
    if !CtlScan::returns(&body) {
        return body;
    }
    let span = body.span;
    let v = format!("{}{}", names::VAL, cx.next.bump());
    let arms = final_handler(
        names::RETURN_OP.into(),
        vec![v.clone()],
        evar(&v, span),
        span,
    );
    sp(
        Expr::Handle(Box::new(body), arms, HandlerMode::Exhaustive),
        span,
    )
}

// Loop-control keywords a body performs at this loop's level: `(break, continue)`.
fn loop_ctl_used(e: &S<Expr>) -> (bool, bool) {
    let f = CtlScan::scan(e, false, true);
    (f.0, f.1)
}

// Read-only scan for the control keywords a body performs at its own level.
// `descend_loops`/`descend_lambdas` set the boundaries: loop control
// (`break`/`continue`) stops at a nested loop but enters lambdas, while `return`
// stops at a nested lambda (a new function) but enters loops. Everything else (the
// other sugar, `if`, `match`, handler arms) is always entered, matching the
// dynamic scope of the handler the desugar installs.
struct CtlScan;

impl CtlScan {
    fn scan(e: &S<Expr>, descend_loops: bool, descend_lambdas: bool) -> (bool, bool, bool) {
        let mut found = (false, false, false);
        let mut work = vec![e];
        while let Some(node) = work.pop() {
            match &node.node {
                Expr::Lam(..) if !descend_lambdas => continue,
                Expr::Sugar(Sugar::While(..) | Sugar::For(..) | Sugar::Comp(..))
                    if !descend_loops =>
                {
                    continue
                }
                Expr::Sugar(Sugar::Break) => found.0 = true,
                Expr::Sugar(Sugar::Continue) => found.1 = true,
                Expr::Sugar(Sugar::Return(_)) => found.2 = true,
                _ => {}
            }
            node.node.each_child(&mut |child| work.push(child));
        }
        found
    }

    fn returns(e: &S<Expr>) -> bool {
        Self::scan(e, true, false).2
    }
}

// A span for a synthesized node. Dispatch identity is the node's `NodeId`
// (assigned after desugar), not its span, so a synthesized call head can no
// longer alias a real dispatch site by reusing a source span -- the source of
// the old "or it crashes monadification" hazard. The span is now purely a
// diagnostic, and a synthesized node has no source location, so it collapses to
// the empty span. The fresh id is still consumed (it is shared with generated
// variable names) to keep that numbering stable.
const fn synth_span(cx: &mut Cx) -> Span {
    let _ = cx.next.bump();
    Span::empty(0)
}

// Fold a comprehension's qualifiers inside-out around its body. A `Guard` keeps
// the element only when `g` both succeeds and holds: `guard(g)` fails on a false
// condition, and `succeeds` reifies that (plus any `Fail` raised computing `g`)
// back to a `Bool`, so the element is pruned rather than the failure escaping.
// Pure and failable guards share this rule, since `succeeds` discharges the
// `Fail` either way. A `Bind` becomes `let y = e in acc`.
fn fold_quals(quals: &[Qualifier], body: S<Expr>, span: Span, cx: &mut Cx) -> S<Expr> {
    // Builds a sugar-free surface tree that `rw` consumes; phase stays Surface.
    let mut acc = body;
    for q in quals.iter().rev() {
        acc = match q {
            Qualifier::Guard(g) => {
                let guarded = call(
                    evar(names::GUARD_FN, synth_span(cx)),
                    vec![g.clone()],
                    g.span,
                );
                let thunk = sp(Expr::Lam(Vec::new(), Box::new(guarded)), g.span);
                let test = call(
                    evar(names::SUCCEEDS_FN, synth_span(cx)),
                    vec![thunk],
                    g.span,
                );
                sp(
                    Expr::If(
                        Box::new(test),
                        Box::new(acc),
                        Box::new(sp(Expr::Unit, span)),
                    ),
                    g.span,
                )
            }
            Qualifier::Bind(y, e) => sp(
                Expr::Let(y.clone(), Box::new(e.clone()), Box::new(acc)),
                e.span,
            ),
        };
    }
    acc
}

#[cfg(test)]
mod scope_tests {
    use std::cell::Cell;

    use super::{bind_local, Vars};

    const BINDINGS: usize = 4_000;
    // Allow path copying in the persistent tree, but never a full scope
    // copy per let (nearly eight million binding copies on this probe).
    const MAX_COPIES_PER_LET: usize = 256;

    struct Counted<'a>(&'a Cell<usize>);

    impl Clone for Counted<'_> {
        fn clone(&self) -> Self {
            self.0.set(self.0.get() + 1);
            Self(self.0)
        }
    }

    #[test]
    fn sequential_let_scope_copy_budget() {
        let copies = Cell::new(0);
        let mut scope = Vars::new();
        for i in 0..BINDINGS {
            let child = bind_local(&scope, format!("x{i}"), Counted(&copies));
            assert_eq!(scope.len(), i);
            scope = child;
        }
        assert_eq!(scope.len(), BINDINGS);
        assert!(
            copies.get() <= MAX_COPIES_PER_LET * BINDINGS,
            "{} copies",
            copies.get()
        );
    }
}
