//! Resume- and effect-escape analysis over surface and core expressions.
//!
//! Two read-only tree-walks the effect rewrite relies on: [`free_resume`] finds
//! the first free `resume` in a `never` body (scope-aware), and [`escapes`]
//! flags a handled block whose value would carry a scoped operation (a var's
//! get/put, a named handler's private ops) out of scope.

use std::collections::{BTreeMap, BTreeSet};

use marginalia::Span;

use super::contracts::{clause, noescape_domains, Binding, Locals};
use super::pat_vars;
use crate::names;
use crate::syntax::ast::{Core, Decl, Expr, HandlerArm, Pattern, Sugar, SugarArm, Surface, S};

const RESUME: &str = "resume";

// First free occurrence of `resume` in a never body. Scope-aware: any
// binder named resume (let, lambda, match pattern, var, handler arm) shadows
// it, and a shadowed subtree cannot contain a free use, so it prunes early.
pub(super) fn free_resume(e: &S<Expr>, sh: bool) -> Option<Span> {
    if sh {
        return None;
    }
    let fr = |x: &S<Expr>| free_resume(x, false);
    match &e.node {
        Expr::Var(x) if x == RESUME => Some(e.span),
        Expr::Let(x, v, b) => fr(v).or_else(|| free_resume(b, x == RESUME)),
        Expr::Lam(ps, b) => free_resume(b, ps.iter().any(|p| p.name == RESUME)),
        Expr::Match(s, arms) => fr(s).or_else(|| {
            arms.iter().find_map(|a| {
                let mut bound = BTreeSet::new();
                pat_vars(&a.pat, &mut bound);
                let sh2 = bound.contains(RESUME);
                (a.guard.as_ref().and_then(|g| free_resume(g, sh2)))
                    .or_else(|| free_resume(&a.body, sh2))
            })
        }),
        Expr::Handle(b, arms, _) => fr(b).or_else(|| arms.iter().find_map(free_resume_arm)),
        Expr::Sugar(s) => free_resume_sugar(s),
        _ => {
            let mut found = None;
            e.node.each_child(&mut |child| {
                if found.is_none() {
                    found = fr(child);
                }
            });
            found
        }
    }
}

fn free_resume_arm(a: &HandlerArm) -> Option<Span> {
    match a {
        HandlerArm::Return(x, body) => free_resume(body, x == RESUME),
        HandlerArm::Op(_, ps, k, body) => {
            free_resume(body, k == RESUME || ps.iter().any(|p| p == RESUME))
        }
        HandlerArm::Sugar(SugarArm::Once(_, ps, body) | SugarArm::Never(_, ps, body)) => {
            free_resume(body, ps.iter().any(|p| p == RESUME))
        }
        HandlerArm::Sugar(SugarArm::Val(_, body)) | HandlerArm::Finally(body) => {
            free_resume(body, false)
        }
    }
}

fn free_resume_sugar(s: &Sugar<Surface>) -> Option<Span> {
    let fr = |x: &S<Expr>| free_resume(x, false);
    match s {
        Sugar::VarDecl(x, v, b) => fr(v).or_else(|| free_resume(b, x == RESUME)),
        Sugar::NamedHandle(_, b, arms) => fr(b).or_else(|| arms.iter().find_map(free_resume_arm)),
        Sugar::Assign(_, b) | Sugar::OptChain(b, _) | Sugar::Probe(_, b) => fr(b),
        Sugar::IndexAssign(recv, key, v) => fr(recv).or_else(|| fr(key)).or_else(|| fr(v)),
        Sugar::Default(a, b)
        | Sugar::Transact(a, b)
        | Sugar::Compose(_, a, b)
        | Sugar::Cons(a, b)
        | Sugar::PathJoin(a, b) => fr(a).or_else(|| fr(b)),
        Sugar::Throw(_, args) => args.iter().find_map(fr),
        Sugar::TryCatch(b, arms) => fr(b).or_else(|| {
            arms.iter()
                .find_map(|a| free_resume(&a.body, a.binders.iter().any(|p| p == RESUME)))
        }),
        Sugar::For(_, s, _, b) => fr(s).or_else(|| fr(b)),
        Sugar::Comp(h, _, s, _) => fr(h).or_else(|| fr(s)),
        Sugar::Range(pre, hi) => pre.iter().find_map(fr).or_else(|| fr(hi)),
        Sugar::While(cond, b) => cond.as_deref().and_then(fr).or_else(|| fr(b)),
        Sugar::Break | Sugar::Continue | Sugar::Reflect(..) => None,
        Sugar::Return(e) => fr(e),
        Sugar::ReadPath(b, steps) => {
            fr(b).or_else(|| steps.iter().find_map(|s| s.sub_expr().and_then(fr)))
        }
    }
}

// True if `e` mentions any of the scoped operations (a var's get/put, or a
// named handler instance's private ops) anywhere.
fn mentions(e: &S<Expr<Core>>, ops: &BTreeSet<String>) -> bool {
    let mut found = false;
    walk(e, &mut |x| {
        if let Expr::Var(n) = &x.node {
            if ops.contains(n) {
                found = true;
            }
        }
    });
    found
}

// True if `e` contains a lambda that captures the scoped operations, or
// refers to a name already known to hold such a closure.
fn taints(e: &S<Expr<Core>>, ops: &BTreeSet<String>, tainted: &BTreeSet<String>) -> bool {
    let mut found = false;
    walk(e, &mut |x| match &x.node {
        Expr::Lam(_, b) if mentions(b, ops) => found = true,
        Expr::Var(n) if tainted.contains(n) => found = true,
        _ => {}
    });
    found
}

// Every name referenced anywhere in `e`, for the entry-point world-handler
// call-graph scan in the parent desugar module and the checker's question of
// whether a handler clause re-performs what it handles.
pub(crate) fn referenced_names(e: &S<Expr<Core>>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    walk(e, &mut |x| {
        if let Expr::Var(n) = &x.node {
            out.insert(n.clone());
        }
    });
    out
}

fn walk(e: &S<Expr<Core>>, f: &mut impl FnMut(&S<Expr<Core>>)) {
    f(e);
    e.node.each_child(&mut |child| walk(child, f));
}

// Walk the statement spine of the handled block and flag a block value that
// would carry the scoped operations out of scope: a closure performing one, a
// name bound to one, or a data value embedding one (tuple, list, ctor call,
// record create/update, projection from a tainted base, Ann/Inst wrappers).
// Runs on the post-rw body, so Assign/VarDecl/NamedHandle never appear; Bin
// yields a scalar and literals carry nothing. Residual hole: a non-ctor Call or
// Pipe result is opaque, since without types we cannot tell a call that consumes
// a tainted closure from one that returns it, and flagging every tainted
// argument would reject valid code. This check is therefore a friendlier early
// diagnostic, not the soundness boundary: a closure that does slip out this way
// still carries the var's private effect on its arrow row, so principal effect
// inference rejects it as an unhandled effect before the in-place `var` lowering
// runs (see tests/cases/var_escape_through_call.pr).
pub(super) fn escapes(
    e: &S<Expr<Core>>,
    ops: &BTreeSet<String>,
    ctors: &BTreeSet<String>,
    tainted: &mut BTreeSet<String>,
) -> Option<Span> {
    match &e.node {
        Expr::Let(x, v, b) => {
            if let (Expr::Handle(hb, _, _), Expr::Call(h, _)) = (&v.node, &b.node) {
                if names::is_var_runner(x) && matches!(&h.node, Expr::Var(n) if n == x) {
                    return escapes(hb, ops, ctors, tainted);
                }
            }
            if taints(v, ops, tainted) {
                tainted.insert(x.clone());
            } else {
                tainted.remove(x);
            }
            escapes(b, ops, ctors, tainted)
        }
        Expr::Lam(_, b) if mentions(b, ops) => Some(e.span),
        Expr::Var(n) if tainted.contains(n) => Some(e.span),
        Expr::If(_, t, f) => {
            escapes(t, ops, ctors, tainted).or_else(|| escapes(f, ops, ctors, &mut tainted.clone()))
        }
        Expr::Match(_, arms) => arms.iter().find_map(|a| {
            let mut t2 = tainted.clone();
            let mut bound = BTreeSet::new();
            pat_vars(&a.pat, &mut bound);
            for n in &bound {
                t2.remove(n);
            }
            escapes(&a.body, ops, ctors, &mut t2)
        }),
        Expr::Tuple(es) | Expr::List(es) => es
            .iter()
            .find_map(|v| escapes(v, ops, ctors, &mut tainted.clone())),
        Expr::Call(h, args) => match &h.node {
            Expr::Var(n) if ctors.contains(n) => args
                .iter()
                .find_map(|v| escapes(v, ops, ctors, &mut tainted.clone())),
            _ => None,
        },
        Expr::Pipe(v, h) => match &h.node {
            Expr::Var(n) if ctors.contains(n) => escapes(v, ops, ctors, tainted),
            _ => None,
        },
        Expr::RecordCreate(_, fs) => fs
            .iter()
            .find_map(|(_, v)| escapes(v, ops, ctors, &mut tainted.clone())),
        Expr::RecordUpdate(b, _, fs) => {
            escapes(b, ops, ctors, &mut tainted.clone()).or_else(|| {
                fs.iter()
                    .find_map(|(_, v)| escapes(v, ops, ctors, &mut tainted.clone()))
            })
        }
        Expr::RecordUpdatePath(b, ups) => {
            escapes(b, ops, ctors, &mut tainted.clone()).or_else(|| {
                ups.iter().find_map(|(steps, op)| {
                    steps
                        .iter()
                        .find_map(|s| {
                            s.sub_expr()
                                .and_then(|e| escapes(e, ops, ctors, &mut tainted.clone()))
                        })
                        .or_else(|| escapes(op.expr(), ops, ctors, &mut tainted.clone()))
                })
            })
        }
        Expr::IndexSet(recv, key, val) => escapes(recv, ops, ctors, &mut tainted.clone())
            .or_else(|| escapes(key, ops, ctors, &mut tainted.clone()))
            .or_else(|| escapes(val, ops, ctors, &mut tainted.clone())),
        Expr::Handle(b, _, _)
        | Expr::FieldAccess(b, _)
        | Expr::Ann(b, _)
        | Expr::Inst(b, _)
        | Expr::Mask(_, b)
        | Expr::Neg(b) => escapes(b, ops, ctors, tainted),
        Expr::Index(recv, key) => escapes(recv, ops, ctors, &mut tainted.clone())
            .or_else(|| escapes(key, ops, ctors, &mut tainted.clone())),
        _ => None,
    }
}

// Whether `token` occurs free in `e`: a bare occurrence not bound by an
// enclosing lambda parameter, `let`, or match-arm pattern. The shadow tracking
// is what `mentions` (hygienic op names, unshadowable) does not need.
fn token_free_in(e: &S<Expr<Core>>, token: &str) -> bool {
    match &e.node {
        Expr::Var(n) => n == token,
        Expr::Lam(ps, b) => !ps.iter().any(|p| p.name == token) && token_free_in(b, token),
        Expr::Let(x, v, b) => token_free_in(v, token) || (x != token && token_free_in(b, token)),
        Expr::Match(s, arms) => {
            token_free_in(s, token)
                || arms.iter().any(|a| {
                    let mut bound = BTreeSet::new();
                    pat_vars(&a.pat, &mut bound);
                    !bound.contains(token)
                        && (a.guard.as_ref().is_some_and(|g| token_free_in(g, token))
                            || token_free_in(&a.body, token))
                })
        }
        _ => {
            let mut found = false;
            e.node
                .each_child(&mut |c| found = found || token_free_in(c, token));
            found
        }
    }
}

// Each entry relates one helper input to its result. A branch may discard
// the input, so Discarded is the bottom of the may-flow lattice.
#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
enum Relation {
    #[default]
    Discarded,
    Alias,
    // A checked callback or resumption can be called inside its scope.
    // The callable itself still carries the captured token.
    ScopedCallable,
    Contains,
    Unknown,
}

impl Relation {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Discarded, r) | (r, Self::Discarded) => r,
            (a, b) if a == b => a,
            _ => Self::Unknown,
        }
    }

    fn live(self) -> bool {
        self != Self::Discarded
    }
}

// Diagnostic witnesses never participate in the recursive relation lattice.
// Keep the first live branch in source order and truncate long local chains.
const MAX_STEPS: usize = 5;
const CHILD_OPERATION: &str = "Concurrent.fork";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Cause {
    Alias,
    Wrapped,
    Child,
    Saved,
    Unknown,
}

impl Cause {
    pub(super) const fn advice(self) -> (&'static str, &'static str) {
        match self {
            Self::Alias => (
                "the callback returns the scoped value or an alias",
                "Consume the value inside the callback and return the result.",
            ),
            Self::Wrapped => (
                "the callback result can carry the scoped value in data or a closure",
                "Return ordinary data and finish using the scoped value before the callback exits.",
            ),
            Self::Child => (
                "a child fiber captures the scoped value and can outlive the callback",
                "Open the resource inside the child or send it ordinary data instead.",
            ),
            Self::Saved => (
                "a saved resumption can use the scoped value after cleanup",
                "Resume directly inside the callback or keep the owner outside the scheduler.",
            ),
            Self::Unknown => (
                "the checker cannot prove that this use keeps the value in scope",
                "Use a known consuming helper or forward a callback with the same contract.",
            ),
        }
    }
}

pub(super) struct Escape {
    pub span: Span,
    pub cause: Cause,
    pub steps: Vec<String>,
}

#[derive(Clone, Default)]
struct Tracked {
    relation: Relation,
    span: Span,
    saved: bool,
    steps: Vec<String>,
}

impl Tracked {
    fn new(relation: Relation) -> Self {
        Self {
            relation,
            ..Self::default()
        }
    }

    fn join(mut self, other: Self) -> Self {
        if !self.relation.live() {
            return other;
        }
        self.relation = self.relation.join(other.relation);
        self
    }

    fn through(mut self, step: String, span: Span) -> Self {
        self.span = span;
        if self.steps.len() < MAX_STEPS {
            self.steps.push(step);
        } else if self.steps.len() == MAX_STEPS {
            self.steps.push("…".into());
        }
        self
    }

    fn escape(self, cause: Cause) -> Escape {
        Escape {
            span: self.span,
            cause: if self.saved { Cause::Saved } else { cause },
            steps: self.steps,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Summary {
    result: Relation,
    retained: Option<Cause>,
}

// Distinguish matching the token itself (which consumes its brand) from
// matching a wrapper containing the token (which can recover the token).
type Input<'a> = (&'a str, usize, Relation);

#[derive(Clone, Default)]
struct Scope<'a> {
    values: BTreeMap<String, Tracked>,
    helpers: BTreeMap<String, (&'a str, usize)>,
}

impl Scope<'_> {
    fn capture(&self, e: &S<Expr<Core>>) -> Option<Tracked> {
        self.values.iter().find_map(|(name, flow)| {
            (flow.relation.live() && token_free_in(e, name)).then(|| flow.clone())
        })
    }

    fn bind(&mut self, name: &str, value: Tracked) {
        self.helpers.remove(name);
        self.values.insert(name.to_owned(), value);
    }
}

pub(super) fn token_escapes<'a>(
    e: &S<Expr<Core>>,
    token: &str,
    ctors: &BTreeSet<String>,
    fns: &BTreeMap<&'a str, &'a Decl<Core>>,
    locals: &Locals<'a>,
) -> Option<Escape> {
    let mut flow = TokenFlow {
        ctors,
        fns,
        summaries: BTreeMap::new(),
        retained: None,
    };
    let mut root = Scope::default();
    for (name, binding) in locals {
        root.bind(name, Tracked::default());
        if let Binding::Known(d, offset) = binding {
            root.helpers.insert(name.clone(), (&d.name, *offset));
        }
    }
    root.bind(token, Tracked::new(Relation::Alias));
    // Discover only reachable input positions. Recursive calls read the
    // previous approximation. Each result can grow at most twice, and its
    // retention bit once, independent of call depth or recursion order.
    loop {
        flow.retained = None;
        let result = flow.analyze(e, &root);
        let escape = flow.retained.take().or_else(|| {
            let cause = match result.relation {
                Relation::Discarded => return None,
                Relation::Alias => Cause::Alias,
                Relation::Contains => Cause::Wrapped,
                Relation::ScopedCallable => Cause::Saved,
                Relation::Unknown => Cause::Unknown,
            };
            let mut escape = result.escape(cause);
            escape.steps.push("callback result".into());
            Some(escape)
        });
        let inputs: Vec<_> = flow.summaries.keys().copied().collect();
        let mut changed = false;
        for &(name, index, input) in &inputs {
            let decl = fns[name];
            let mut scope = Scope::default();
            for (i, param) in decl.params.iter().enumerate() {
                scope.bind(
                    &param.name,
                    Tracked::new(if i == index {
                        input
                    } else {
                        Relation::Discarded
                    }),
                );
            }
            flow.retained = None;
            let result = flow.analyze(&decl.body, &scope);
            let summary = flow.summaries.entry((name, index, input)).or_default();
            let previous = *summary;
            summary.result = summary.result.join(result.relation);
            summary.retained = summary
                .retained
                .or_else(|| flow.retained.as_ref().map(|e| e.cause));
            changed |= *summary != previous;
        }
        if !changed && inputs.len() == flow.summaries.len() {
            return escape;
        }
    }
}

struct TokenFlow<'a> {
    ctors: &'a BTreeSet<String>,
    fns: &'a BTreeMap<&'a str, &'a Decl<Core>>,
    summaries: BTreeMap<Input<'a>, Summary>,
    retained: Option<Escape>,
}

impl<'a> TokenFlow<'a> {
    fn target(&self, e: &S<Expr<Core>>, scope: &Scope<'a>) -> Option<(&'a str, usize)> {
        match &e.node {
            Expr::Var(name) if scope.values.contains_key(name) => scope.helpers.get(name).copied(),
            Expr::Var(name) => self.fns.get(name.as_str()).map(|d| (d.name.as_str(), 0)),
            Expr::Call(head, args) => {
                let (name, offset) = self.target(head, scope)?;
                let supplied = offset + args.len();
                (supplied < self.fns[name].params.len()).then_some((name, supplied))
            }
            Expr::Ann(inner, _) | Expr::Inst(inner, _) => self.target(inner, scope),
            _ => None,
        }
    }

    fn analyze(&mut self, e: &S<Expr<Core>>, scope: &Scope<'a>) -> Tracked {
        match &e.node {
            Expr::Var(name) => {
                let Some(flow) = scope.values.get(name).filter(|f| f.relation.live()) else {
                    return Tracked::default();
                };
                flow.clone().through(name.clone(), e.span)
            }
            Expr::Lam(..) => {
                let Some(mut input) = scope.capture(e) else {
                    return Tracked::default();
                };
                input.relation = Relation::Contains;
                input.through("closure".into(), e.span)
            }
            Expr::Let(name, value, body) => {
                let mut inner = scope.clone();
                let result = self.analyze(value, scope);
                let live = result.relation.live();
                inner.bind(name, result);
                if !live {
                    if let Some(target) = self.target(value, scope) {
                        inner.helpers.insert(name.clone(), target);
                    }
                }
                self.analyze(body, &inner)
            }
            Expr::If(cond, yes, no) => {
                self.analyze(cond, scope);
                self.analyze(yes, scope).join(self.analyze(no, scope))
            }
            Expr::Match(scrutinee, arms) => {
                let input = self.analyze(scrutinee, scope);
                let mut returned = Tracked::default();
                for arm in arms {
                    let mut names = BTreeSet::new();
                    pat_vars(&arm.pat, &mut names);
                    let mut inner = scope.clone();
                    let field = match (&arm.pat.node, input.relation) {
                        (Pattern::Var(_), _) => input.relation,
                        (_, Relation::Contains | Relation::Unknown) => Relation::Unknown,
                        _ => Relation::Discarded,
                    };
                    for name in names {
                        inner.bind(
                            &name,
                            Tracked {
                                relation: field,
                                ..input.clone()
                            },
                        );
                    }
                    if let Some(guard) = &arm.guard {
                        self.analyze(guard, &inner);
                    }
                    returned = returned.join(self.analyze(&arm.body, &inner));
                }
                returned
            }
            Expr::Handle(body, arms, _) => {
                let input = self.analyze(body, scope);
                // The result of a computation may be a scalar even when
                // its suspended suffix still needs a borrowed value.
                let captures = arms
                    .iter()
                    .find(|a| matches!(a, HandlerArm::Op(..)))
                    .and_then(|_| scope.capture(body));
                let mut result = Tracked::default();
                for arm in arms {
                    let mut inner = scope.clone();
                    let bound = if matches!(arm, HandlerArm::Return(..)) {
                        input.clone()
                    } else {
                        Tracked::default()
                    };
                    let body = clause(arm, |name| inner.bind(name, bound.clone()));
                    if let HandlerArm::Op(_, _, k, _) = arm {
                        if let Some(capture) = &captures {
                            inner.bind(
                                k,
                                Tracked {
                                    relation: Relation::ScopedCallable,
                                    saved: true,
                                    ..capture
                                        .clone()
                                        .through(format!("resumption {k}"), body.span)
                                },
                            );
                        }
                    }
                    let answer = self.analyze(body, &inner);
                    if !matches!(arm, HandlerArm::Finally(_)) {
                        result = result.join(answer);
                    }
                }
                result
            }
            Expr::Call(head, args) => self.call(head, args, scope, e.span),
            Expr::Pipe(value, head) => self.call(head, std::slice::from_ref(value), scope, e.span),
            Expr::Ann(inner, _) | Expr::Inst(inner, _) | Expr::Mask(_, inner) => {
                self.analyze(inner, scope)
            }
            _ => {
                let mut result = Tracked::default();
                e.node.each_child(&mut |child| {
                    let input = self.analyze(child, scope);
                    if input.relation.live() && !result.relation.live() {
                        result = Tracked {
                            relation: Relation::Contains,
                            span: e.span,
                            ..input
                        };
                    }
                });
                result
            }
        }
    }

    fn call(
        &mut self,
        head: &S<Expr<Core>>,
        args: &[S<Expr<Core>>],
        scope: &Scope<'a>,
        span: Span,
    ) -> Tracked {
        let function = self.analyze(head, scope);
        let mut returned = match function.relation {
            Relation::Discarded | Relation::ScopedCallable => Tracked::default(),
            _ => {
                self.retained
                    .get_or_insert_with(|| function.escape(Cause::Unknown));
                Tracked::new(Relation::Unknown)
            }
        };
        let target = self.target(head, scope);
        for (i, arg) in args.iter().enumerate() {
            let mut input = self.analyze(arg, scope);
            if !input.relation.live() {
                continue;
            }
            let label = match &head.node {
                Expr::Var(n) => n.as_str(),
                _ => "call",
            };
            let argument =
                if args.len() == 1 && input.steps.len() == 1 && matches!(arg.node, Expr::Var(_)) {
                    input.steps[0].as_str()
                } else {
                    "..."
                };
            let step = format!("{}({argument})", names::bare_name(label));
            input = input.through(step, span);
            if !scope.values.contains_key(label)
                && self.ctors.contains(label)
                && matches!(head.node, Expr::Var(_))
            {
                input.relation = Relation::Contains;
                returned = returned.join(input);
                continue;
            }
            let Some((name, offset)) = target else {
                let cause = if label == CHILD_OPERATION && !scope.values.contains_key(label) {
                    Cause::Child
                } else {
                    Cause::Unknown
                };
                self.retained.get_or_insert_with(|| input.escape(cause));
                returned = Tracked::new(Relation::Unknown);
                continue;
            };
            let decl = self.fns[name];
            if offset + args.len() < decl.params.len() {
                // The partial application closes over all supplied arguments.
                input.relation = Relation::Contains;
                returned = returned.join(input);
                continue;
            }
            let position = offset + i;
            let Some(param) = decl.params.get(position) else {
                self.retained
                    .get_or_insert_with(|| input.escape(Cause::Unknown));
                returned = Tracked::new(Relation::Unknown);
                continue;
            };
            if !noescape_domains(param).is_empty() {
                if let Expr::Lam(params, body) = &arg.node {
                    let mut inner = scope.clone();
                    for param in params {
                        inner.bind(&param.name, Tracked::default());
                    }
                    returned = returned.join(self.analyze(body, &inner));
                    // The domain restricts the callback's own token. It
                    // says nothing about a captured outer token, so also
                    // check whether the helper retains the callback.
                    input.relation = Relation::ScopedCallable;
                }
            }
            let summary = self
                .summaries
                .entry((name, position, input.relation))
                .or_default();
            if let Some(cause) = summary.retained {
                self.retained
                    .get_or_insert_with(|| input.clone().escape(cause));
            }
            input.relation = summary.result;
            returned = returned.join(input);
        }
        returned
    }
}
