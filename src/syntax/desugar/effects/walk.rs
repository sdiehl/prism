//! Scope-directed surface rewrite. Schedule children in source order and
//! retain a scope only where a handler needs it after its body.
use super::defaults::{Arguments, Input};
use super::{
    call, check_views, evar, expand_arms, expand_interp, handlers, names, rw_sugar, rw_view_match,
    synth_span, vars, wrap_param_pats,
};
use marginalia::Span;
use prism_common::worklist;
use std::cell::OnceCell;
use std::collections::BTreeSet;
use typed_arena::Arena;

use super::handlers::Clauses;
use super::{bind_local, core_param, expand, pat_vars, paths, wrap_vals, Binding, Cx, Vars};
use crate::error::{ErrKind, TypeError};
use crate::syntax::ast::{
    sp, Arm, BinOp, Core, Expr, HandlerArm, Marker, PathOp, PathStep, Pattern, Sugar, S,
};

type Term = S<Expr<Core>>;
// Synthesized syntax lives for this walk. Ordinary expressions need no arena.
#[derive(Default)]
struct Generated {
    terms: OnceCell<Arena<S<Expr>>>,
    clauses: OnceCell<Arena<Vec<HandlerArm>>>,
}

impl Generated {
    fn term(&self, e: S<Expr>) -> &S<Expr> {
        self.terms.get_or_init(Arena::new).alloc(e)
    }
}

struct Named<'a> {
    name: &'a str,
    body: &'a S<Expr>,
    span: Span,
    outer: Vars,
    inner: Vars,
    ops: BTreeSet<String>,
    clauses: Clauses<'a>,
}

enum Task<'a> {
    Direct(String, Span, Span, usize),
    Call(Span, usize),
    Interp(Span, usize),
    Args(Box<Arguments<'a>>),
    Declare(&'a S<Expr>, Vars),
    Cell(&'a str, u32, Span),
    Assign(&'a str, Span, Vars),
    Named(Box<Named<'a>>, bool),
    FinishNamed(Box<Named<'a>>),
    Visit(&'a S<Expr>, Vars),
    Finish(&'a S<Expr>, usize),
    Handler(&'a S<Expr>, Vars, Option<Box<Clauses<'a>>>),
}

pub(in crate::syntax::desugar) fn rw(
    e: &S<Expr>,
    env: &Vars,
    cx: &mut Cx,
) -> Result<Term, TypeError> {
    let generated = Generated::default();
    let mut active_defaults = BTreeSet::new();
    let mut results = worklist::try_run(Task::Visit(e, env.clone()), |task, tasks, results| {
        match task {
            Task::Args(mut call) => {
                if let Some(input) = call.advance(results, &mut active_defaults)? {
                    let (arg, scope) = match input {
                        Input::Explicit(arg, scope) => (arg, scope),
                        Input::Default(arg) => (generated.term(arg), Vars::new()),
                    };
                    tasks.push(Task::Args(call));
                    tasks.push(Task::Visit(arg, scope));
                } else {
                    results.push(call.finish());
                }
            }
            Task::Call(span, mark) => {
                let mut children = results.drain(mark..);
                let head = children.next().expect("call head");
                let out = call(head, children.collect(), span);
                results.push(out);
            }
            Task::Direct(name, head, span, mark) => {
                let args = results.drain(mark..).collect();
                results.push(call(evar(&name, head), args, span));
            }
            Task::Interp(span, mark) => {
                let out = expand_interp(results.drain(mark..), span)?;
                results.push(out);
            }
            Task::Declare(e, scope) => {
                let Expr::Sugar(Sugar::VarDecl(name, init, rest)) = &e.node else {
                    unreachable!("variable declaration")
                };
                let (n, inner) = vars::declare(name, init, e.span, &scope, cx);
                tasks.push(Task::Cell(name, n, e.span));
                tasks.push(Task::Visit(rest, inner));
            }
            Task::Cell(name, n, span) => {
                let rest = results.pop().expect("cell body");
                let init = results.pop().expect("initializer");
                results.push(vars::finish(name, n, span, init, rest, cx)?);
            }
            Task::Assign(name, span, scope) => {
                let Some(Binding::Var(ops)) = scope.get(name) else {
                    return Err(ErrKind::CannotAssign {
                        name: name.to_string(),
                    }
                    .at(span));
                };
                let rhs = results.pop().expect("assignment value");
                results.push(call(
                    evar(&ops.put, Span::empty(span.start)),
                    vec![rhs],
                    span,
                ));
            }
            Task::Named(mut handler, accept) => {
                if accept {
                    handler
                        .clauses
                        .accept(results.pop().expect("named clause"), cx)?;
                }
                if let Some((source, scope)) = handler.clauses.next(&handler.outer, cx)? {
                    tasks.push(Task::Named(handler, true));
                    tasks.push(Task::Visit(source, scope));
                } else {
                    let visit = Task::Visit(handler.body, handler.inner.clone());
                    tasks.push(Task::FinishNamed(handler));
                    tasks.push(visit);
                }
            }
            Task::FinishNamed(handler) => {
                let body = results.pop().expect("named handler body");
                results.push(handlers::finish_named(
                    handler.name,
                    handler.span,
                    &handler.ops,
                    body,
                    handler.clauses,
                    cx,
                )?);
            }
            Task::Finish(expr, mark) => {
                let out = rebuild(expr, &mut results.drain(mark..));
                results.push(out);
            }
            Task::Handler(expr, scope, state) => {
                let Expr::Handle(_, arms, mode) = &expr.node else {
                    unreachable!("expected handler")
                };
                let clauses = if let Some(mut state) = state {
                    state.accept(results.pop().expect("clause body"), cx)?;
                    state
                } else {
                    Box::new(Clauses::new(arms))
                };
                if let Some((source, child_scope)) = clauses.next(&scope, cx)? {
                    tasks.push(Task::Handler(expr, scope, Some(clauses)));
                    tasks.push(Task::Visit(source, child_scope));
                } else {
                    let body = results.pop().expect("handler body");
                    let (arms, vals) = clauses.finish();
                    let handler = sp(Expr::Handle(Box::new(body), arms, *mode), expr.span);
                    results.push(wrap_vals(vals, handler, expr.span));
                }
            }
            Task::Visit(expr, scope) => visit(expr, scope, cx, tasks, results, &generated)?,
        }
        Ok::<_, TypeError>(())
    })?;
    Ok(results.pop().expect("one desugared root"))
}

fn visit<'a>(
    e: &'a S<Expr>,
    mut scope: Vars,
    cx: &mut Cx,
    tasks: &mut Vec<Task<'a>>,
    results: &mut Vec<Term>,
    generated: &'a Generated,
) -> Result<(), TypeError> {
    match &e.node {
        Expr::Let(name, rhs, rest) => {
            tasks.push(Task::Finish(e, results.len()));
            tasks.push(Task::Visit(
                rest,
                bind_local(&scope, name.clone(), Binding::Local),
            ));
            tasks.push(Task::Visit(rhs, scope));
            return Ok(());
        }
        Expr::Handle(body, ..) => {
            tasks.push(Task::Handler(e, scope.clone(), None));
            tasks.push(Task::Visit(body, scope));
            return Ok(());
        }
        Expr::Lam(params, body) if params.iter().all(|p| p.pat.is_none()) => {
            for p in params {
                scope.insert(p.name.clone(), Binding::Local);
            }
            tasks.push(Task::Finish(e, results.len()));
            tasks.push(Task::Visit(body, scope));
            return Ok(());
        }
        Expr::Call(head, args) => {
            return schedule_call(head, args.iter(), e.span, scope, cx, tasks, results.len())
        }
        Expr::Bin(BinOp::Pow, a, b) | Expr::Sugar(Sugar::Cons(a, b) | Sugar::PathJoin(a, b)) => {
            // Only the callee is synthetic. Keep both operands borrowed, even
            // for a long right-associated chain of operators.
            let (name, span) = match &e.node {
                Expr::Bin(..) => (names::POW_METHOD, synth_span(cx)),
                Expr::Sugar(Sugar::Cons(..)) => (names::CONS, Span::empty(e.span.start)),
                _ => (names::PATH_APPEND_METHOD, Span::empty(e.span.start)),
            };
            let head = generated.term(evar(name, span));
            return schedule_call(
                head,
                [a.as_ref(), b.as_ref()].into_iter(),
                e.span,
                scope,
                cx,
                tasks,
                results.len(),
            );
        }
        Expr::RecordUpdatePath(_, paths) if !paths::has_optic(paths) => {}
        Expr::Match(scrutinee, arms)
            if !arms.iter().any(|a| {
                Pattern::walk(&a.pat).any(|p| match &p.node {
                    Pattern::Ctor(n, _) => cx.patterns.contains_key(n),
                    Pattern::Or(_) => true,
                    _ => false,
                })
            }) =>
        {
            tasks.push(Task::Finish(e, results.len()));
            for arm in arms.iter().rev() {
                let mut bound = BTreeSet::new();
                pat_vars(&arm.pat, &mut bound);
                let mut locals = scope.clone();
                for n in bound {
                    locals.insert(n, Binding::Local);
                }
                tasks.push(Task::Visit(&arm.body, locals.clone()));
                if let Some(guard) = &arm.guard {
                    tasks.push(Task::Visit(guard, locals));
                }
            }
            tasks.push(Task::Visit(scrutinee, scope));
            return Ok(());
        }
        Expr::Match(scrutinee, arms) => {
            for arm in arms {
                check_views(&arm.pat, cx)?;
            }
            let expanded = expand_arms(arms)?;
            let rebuilt = if let Some(i) = expanded.iter().position(
                |a| matches!(&a.pat.node,Pattern::Ctor(n,_) if cx.patterns.contains_key(n)),
            ) {
                rw_view_match(scrutinee, &expanded, i, e.span, cx)?
            } else {
                sp(
                    Expr::Match(scrutinee.clone(), expanded.into_owned()),
                    e.span,
                )
            };
            tasks.push(Task::Visit(generated.term(rebuilt), scope));
            return Ok(());
        }
        Expr::Lam(params, body) => {
            for p in params {
                scope.insert(p.name.clone(), Binding::Local);
            }
            tasks.push(Task::Finish(e, results.len()));
            tasks.push(Task::Visit(
                generated.term(wrap_param_pats(params, (**body).clone())),
                scope,
            ));
            return Ok(());
        }
        Expr::Sugar(Sugar::VarDecl(_, init, _)) => {
            tasks.push(Task::Declare(e, scope.clone()));
            tasks.push(Task::Visit(init, scope));
            return Ok(());
        }
        Expr::Sugar(Sugar::Assign(name, rhs)) => {
            tasks.push(Task::Assign(name, e.span, scope.clone()));
            tasks.push(Task::Visit(rhs, scope));
            return Ok(());
        }
        Expr::Sugar(Sugar::Throw(name, args)) => {
            if !cx.errors.contains(name) {
                return Err(ErrKind::NotDeclaredError { name: name.clone() }.at(e.span));
            }
            tasks.push(Task::Direct(
                names::throw_op(name),
                e.span,
                e.span,
                results.len(),
            ));
            tasks.extend(args.iter().rev().map(|a| Task::Visit(a, scope.clone())));
            return Ok(());
        }
        Expr::Sugar(Sugar::NamedHandle(name, body, arms)) => {
            let state = handlers::named(name, arms, e.span, &scope, cx)?;
            let renamed = generated
                .clauses
                .get_or_init(Arena::new)
                .alloc(state.renamed);
            tasks.push(Task::Named(
                Box::new(Named {
                    name,
                    body,
                    span: e.span,
                    outer: scope,
                    inner: state.scope,
                    ops: state.ops,
                    clauses: Clauses::new(renamed),
                }),
                false,
            ));
            return Ok(());
        }
        Expr::Sugar(s) => {
            let rebuilt = rw_sugar(s, e.span, &scope, cx)?;
            tasks.push(Task::Visit(generated.term(rebuilt), scope));
            return Ok(());
        }
        Expr::RecordUpdatePath(b, ups) => {
            let rebuilt = paths::lower_optics(b, ups, cx, e.span)?;
            tasks.push(Task::Visit(generated.term(rebuilt), scope));
            return Ok(());
        }
        Expr::Marker(_)
        | Expr::Var(_)
        | Expr::Hole(_)
        | Expr::Int(_)
        | Expr::Float(_)
        | Expr::Str(_)
        | Expr::Char(_)
        | Expr::Bool(_)
        | Expr::Unit => {
            results.push(expand(e, &scope, cx)?);
            return Ok(());
        }
        Expr::Bin(..)
        | Expr::Neg(_)
        | Expr::If(..)
        | Expr::List(_)
        | Expr::Tuple(_)
        | Expr::FieldAccess(..)
        | Expr::UnboxedField(..)
        | Expr::UnboxedRecord(_)
        | Expr::UnboxedTuple(_)
        | Expr::Pipe(..)
        | Expr::RecordCreate(..)
        | Expr::RecordUpdate(..)
        | Expr::Inst(..)
        | Expr::Index(..)
        | Expr::IndexSet(..)
        | Expr::Ann(..)
        | Expr::Mask(..) => {}
    }
    tasks.push(Task::Finish(e, results.len()));
    let start = tasks.len();
    e.node
        .each_child(&mut |child| tasks.push(Task::Visit(child, scope.clone())));
    tasks[start..].reverse();
    Ok(())
}

fn schedule_call<'a>(
    head: &'a S<Expr>,
    args: impl DoubleEndedIterator<Item = &'a S<Expr>> + ExactSizeIterator + Clone,
    span: Span,
    scope: Vars,
    cx: &Cx,
    tasks: &mut Vec<Task<'a>>,
    mark: usize,
) -> Result<(), TypeError> {
    let mut direct = None;
    let mut inputs = args.clone();
    match &head.node {
        Expr::Marker(Marker::Interp) => {
            tasks.push(Task::Interp(span, mark));
            tasks.extend(args.rev().map(|arg| Task::Visit(arg, scope.clone())));
            return Ok(());
        }
        Expr::Marker(Marker::Try) => return Err(ErrKind::TryNotWholeStatement.at(span)),
        Expr::Var(name) => {
            if let Some(&(arity, has_make)) = cx.patterns.get(name) {
                if !has_make {
                    return Err(ErrKind::PatternNoMake { name: name.clone() }.at(span));
                }
                if args.len() != arity {
                    return Err(ErrKind::PatternArity {
                        name: name.clone(),
                        arity,
                        got: args.len(),
                    }
                    .at(span));
                }
                direct = Some(names::pat_make(name));
            } else if let Some(Expr::Var(receiver)) = args.clone().next().map(|a| &a.node) {
                if let Some(Binding::Instance(ops)) = scope.get(receiver) {
                    let Some(private) = ops.get(name) else {
                        return Err(ErrKind::InstanceNoOp {
                            instance: receiver.clone(),
                            op: name.clone(),
                        }
                        .at(span));
                    };
                    inputs.next();
                    direct = Some(private.to_owned());
                }
            }
            if direct.is_none() && !scope.contains_key(name) {
                if let Some(sig) = cx.fn_sigs.get(name) {
                    if args.len() < sig.len()
                        || args
                            .clone()
                            .any(|a| matches!(a.node, Expr::Sugar(Sugar::Assign(..))))
                    {
                        tasks.push(Task::Args(Box::new(Arguments::new(
                            name,
                            head.span,
                            span,
                            scope,
                            sig.clone(),
                            args.collect(),
                        ))));
                        return Ok(());
                    }
                }
            }
        }
        _ => {}
    }
    if let Some(name) = direct {
        tasks.push(Task::Direct(name, head.span, span, mark));
        tasks.extend(inputs.rev().map(|arg| Task::Visit(arg, scope.clone())));
        return Ok(());
    }

    tasks.push(Task::Call(span, mark));
    tasks.extend(inputs.rev().map(|arg| Task::Visit(arg, scope.clone())));
    tasks.push(Task::Visit(head, scope));
    Ok(())
}

fn rebuild(e: &S<Expr>, children: &mut std::vec::Drain<'_, Term>) -> Term {
    let mut child = || children.next().expect("one result for each child");
    let node = match &e.node {
        Expr::Match(_, arms) => Expr::Match(
            Box::new(child()),
            arms.iter()
                .map(|a| Arm {
                    pat: a.pat.clone(),
                    guard: a.guard.as_ref().map(|_| child()),
                    body: child(),
                    alt: a.alt,
                })
                .collect(),
        ),
        Expr::Let(name, ..) => Expr::Let(name.clone(), Box::new(child()), Box::new(child())),
        Expr::Lam(params, _) => {
            Expr::Lam(params.iter().map(core_param).collect(), Box::new(child()))
        }
        Expr::Bin(op, ..) => Expr::Bin(*op, Box::new(child()), Box::new(child())),
        Expr::Neg(_) => Expr::Neg(Box::new(child())),
        Expr::If(..) => Expr::If(Box::new(child()), Box::new(child()), Box::new(child())),
        Expr::Pipe(..) => Expr::Pipe(Box::new(child()), Box::new(child())),
        Expr::Tuple(_) => Expr::Tuple(children.collect()),
        Expr::List(_) => Expr::List(children.collect()),
        Expr::UnboxedTuple(_) => Expr::UnboxedTuple(children.collect()),
        Expr::FieldAccess(_, f) => Expr::FieldAccess(Box::new(child()), f.clone()),
        Expr::UnboxedField(_, f) => Expr::UnboxedField(Box::new(child()), f.clone()),
        Expr::UnboxedRecord(fs) => {
            Expr::UnboxedRecord(fs.iter().map(|(n, _)| (n.clone(), child())).collect())
        }
        Expr::RecordCreate(n, fs) => Expr::RecordCreate(
            n.clone(),
            fs.iter().map(|(n, _)| (n.clone(), child())).collect(),
        ),
        Expr::RecordUpdate(_, n, fs) => Expr::RecordUpdate(
            Box::new(child()),
            n.clone(),
            fs.iter().map(|(n, _)| (n.clone(), child())).collect(),
        ),
        Expr::RecordUpdatePath(_, ups) => Expr::RecordUpdatePath(
            Box::new(child()),
            ups.iter()
                .map(|(path, op)| {
                    let steps = path
                        .iter()
                        .map(|step| match step {
                            PathStep::Field(name) => PathStep::Field(name.clone()),
                            _ => unreachable!("optics expand separately"),
                        })
                        .collect();
                    let op = match op {
                        PathOp::Set(_) => PathOp::Set(child()),
                        PathOp::Modify(_) => PathOp::Modify(child()),
                    };
                    (steps, op)
                })
                .collect(),
        ),
        Expr::Index(..) => Expr::Index(Box::new(child()), Box::new(child())),
        Expr::IndexSet(..) => {
            Expr::IndexSet(Box::new(child()), Box::new(child()), Box::new(child()))
        }
        Expr::Inst(_, ns) => Expr::Inst(Box::new(child()), ns.clone()),
        Expr::Ann(_, ty) => Expr::Ann(Box::new(child()), ty.clone()),
        Expr::Mask(name, _) => Expr::Mask(name.clone(), Box::new(child())),
        _ => unreachable!("only structural forms need reconstruction"),
    };
    debug_assert_eq!(children.len(), 0);
    sp(node, e.span)
}
