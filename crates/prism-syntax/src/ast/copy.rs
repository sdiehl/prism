//! Copy syntax in child order. Preserve spans, synthetic origins and node
//! identities, including those on arguments embedded in surface sugar.

use super::{
    Arm, CatchArm, EffLabel, Expr, HandlerArm, Param, PathOp, PathStep, Phase, Qualifier, Row,
    Spanned, Sugar, SugarArm, Surface, Ty, S,
};

type Term<P> = S<Expr<P>>;
enum Task<'a, P: Phase> {
    Visit(&'a Term<P>),
    Finish(&'a Term<P>, usize),
}

impl<P: Phase> Expr<P> {
    // Lambda parameter defaults are owned by the syntax tree even though
    // the ordinary expression walk only visits the lambda body.
    fn copy_children<'a>(&'a self, tasks: &mut Vec<Task<'a, P>>) {
        let mark = tasks.len();
        if let Self::Lam(params, _) = self {
            tasks.extend(
                params
                    .iter()
                    .filter_map(|p| p.default.as_ref())
                    .map(Task::Visit),
            );
        }
        self.each_child(&mut |e| tasks.push(Task::Visit(e)));
        tasks[mark..].reverse();
    }

    fn copy_node(&self, next: &mut impl FnMut() -> Term<P>) -> Self {
        match self {
            Self::Int(x) => Self::Int(x.clone()),
            Self::Float(x) => Self::Float(*x),
            Self::Char(x) => Self::Char(*x),
            Self::Bool(x) => Self::Bool(*x),
            Self::Unit => Self::Unit,
            Self::Str(s) => Self::Str(s.clone()),
            Self::Var(s) => Self::Var(s.clone()),
            Self::Hole(s) => Self::Hole(s.clone()),
            Self::Marker(m) => Self::Marker(m.clone()),
            Self::Sugar(s) => Self::Sugar(P::copy_sugar(s, next)),
            Self::Bin(op, ..) => Self::Bin(*op, Box::new(next()), Box::new(next())),
            Self::Neg(_) => Self::Neg(Box::new(next())),
            Self::If(..) => Self::If(Box::new(next()), Box::new(next()), Box::new(next())),
            Self::Let(n, ..) => Self::Let(n.clone(), Box::new(next()), Box::new(next())),
            Self::Lam(ps, _) => Self::Lam(
                ps.iter()
                    .map(|p| Param {
                        name: p.name.clone(),
                        ty: p.ty.clone(),
                        borrow: p.borrow,
                        pat: p.pat.clone(),
                        default: p.default.as_ref().map(|_| next()),
                    })
                    .collect(),
                Box::new(next()),
            ),
            Self::Call(_, args) => {
                Self::Call(Box::new(next()), args.iter().map(|_| next()).collect())
            }
            Self::Pipe(..) => Self::Pipe(Box::new(next()), Box::new(next())),
            Self::Match(_, arms) => Self::Match(
                Box::new(next()),
                arms.iter()
                    .map(|a| Arm {
                        pat: a.pat.clone(),
                        guard: a.guard.as_ref().map(|_| next()),
                        body: next(),
                        alt: a.alt,
                    })
                    .collect(),
            ),
            Self::List(xs) => Self::List(xs.iter().map(|_| next()).collect()),
            Self::Tuple(xs) => Self::Tuple(xs.iter().map(|_| next()).collect()),
            Self::UnboxedTuple(xs) => Self::UnboxedTuple(xs.iter().map(|_| next()).collect()),
            Self::FieldAccess(_, n) => Self::FieldAccess(Box::new(next()), n.clone()),
            Self::UnboxedField(_, n) => Self::UnboxedField(Box::new(next()), n.clone()),
            Self::UnboxedRecord(fs) => Self::UnboxedRecord(fields(fs, next)),
            Self::RecordCreate(n, fs) => Self::RecordCreate(n.clone(), fields(fs, next)),
            Self::RecordUpdate(_, n, fs) => {
                Self::RecordUpdate(Box::new(next()), n.clone(), fields(fs, next))
            }
            Self::RecordUpdatePath(_, ups) => Self::RecordUpdatePath(
                Box::new(next()),
                ups.iter()
                    .map(|(steps, op)| {
                        let path = path(steps, next);
                        let op = match op {
                            PathOp::Set(_) => PathOp::Set(next()),
                            PathOp::Modify(_) => PathOp::Modify(next()),
                        };
                        (path, op)
                    })
                    .collect(),
            ),
            Self::Handle(_, arms, mode) => {
                Self::Handle(Box::new(next()), handlers(arms, next), *mode)
            }
            Self::Mask(n, _) => Self::Mask(n.clone(), Box::new(next())),
            Self::Inst(_, tys) => Self::Inst(Box::new(next()), tys.clone()),
            Self::Index(..) => Self::Index(Box::new(next()), Box::new(next())),
            Self::IndexSet(..) => {
                Self::IndexSet(Box::new(next()), Box::new(next()), Box::new(next()))
            }
            Self::Ann(_, ty) => Self::Ann(Box::new(next()), ty.clone()),
        }
    }
}

impl<P: Phase> Clone for Expr<P> {
    fn clone(&self) -> Self {
        let mut tasks = Vec::new();
        self.copy_children(&mut tasks);
        let mut out = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(e) => {
                    tasks.push(Task::Finish(e, out.len()));
                    e.node.copy_children(&mut tasks);
                }
                Task::Finish(e, mark) => {
                    let node = {
                        let mut children = out.drain(mark..);
                        let copy = e
                            .node
                            .copy_node(&mut || children.next().expect("expression child"));
                        debug_assert_eq!(children.len(), 0);
                        copy
                    };
                    out.push(Spanned {
                        node,
                        span: e.span,
                        id: e.id,
                        synth: e.synth,
                    });
                }
            }
        }
        let mut children = out.into_iter();
        self.copy_node(&mut || children.next().expect("expression child"))
    }
}

fn fields<P: Phase>(
    fields: &[(String, Term<P>)],
    next: &mut impl FnMut() -> Term<P>,
) -> Vec<(String, Term<P>)> {
    fields.iter().map(|(n, _)| (n.clone(), next())).collect()
}

fn path<P: Phase>(steps: &[PathStep<P>], next: &mut impl FnMut() -> Term<P>) -> Vec<PathStep<P>> {
    steps
        .iter()
        .map(|step| match step {
            PathStep::Field(n) => PathStep::Field(n.clone()),
            PathStep::Each => PathStep::Each,
            PathStep::Case(n) => PathStep::Case(n.clone()),
            PathStep::Index(_) => PathStep::Index(next()),
            PathStep::Where(_) => PathStep::Where(next()),
        })
        .collect()
}

fn handlers<P: Phase>(
    arms: &[HandlerArm<P>],
    next: &mut impl FnMut() -> Term<P>,
) -> Vec<HandlerArm<P>> {
    arms.iter()
        .map(|arm| match arm {
            HandlerArm::Return(n, _) => HandlerArm::Return(n.clone(), next()),
            HandlerArm::Op(n, ps, k, _) => HandlerArm::Op(n.clone(), ps.clone(), k.clone(), next()),
            HandlerArm::Finally(_) => HandlerArm::Finally(next()),
            HandlerArm::Sugar(s) => HandlerArm::Sugar(P::copy_arm(s, next)),
        })
        .collect()
}

fn quals(qs: &[Qualifier], next: &mut impl FnMut() -> Term<Surface>) -> Vec<Qualifier> {
    qs.iter()
        .map(|q| match q {
            Qualifier::Guard(_) => Qualifier::Guard(next()),
            Qualifier::Bind(n, _) => Qualifier::Bind(n.clone(), next()),
        })
        .collect()
}

pub(super) fn arm(s: &SugarArm<Surface>, body: Term<Surface>) -> SugarArm<Surface> {
    match s {
        SugarArm::Once(n, ps, _) => SugarArm::Once(n.clone(), ps.clone(), body),
        SugarArm::Never(n, ps, _) => SugarArm::Never(n.clone(), ps.clone(), body),
        SugarArm::Val(n, _) => SugarArm::Val(n.clone(), body),
    }
}

pub(super) fn sugar(
    s: &Sugar<Surface>,
    next: &mut impl FnMut() -> Term<Surface>,
) -> Sugar<Surface> {
    match s {
        Sugar::NamedHandle(n, _, arms) => {
            Sugar::NamedHandle(n.clone(), Box::new(next()), handlers(arms, next))
        }
        Sugar::VarDecl(n, ..) => Sugar::VarDecl(n.clone(), Box::new(next()), Box::new(next())),
        Sugar::Assign(n, _) => Sugar::Assign(n.clone(), Box::new(next())),
        Sugar::IndexAssign(..) => {
            Sugar::IndexAssign(Box::new(next()), Box::new(next()), Box::new(next()))
        }
        Sugar::Throw(n, args) => Sugar::Throw(n.clone(), args.iter().map(|_| next()).collect()),
        Sugar::TryCatch(_, arms) => Sugar::TryCatch(
            Box::new(next()),
            arms.iter()
                .map(|a| CatchArm {
                    name: a.name.clone(),
                    binders: a.binders.clone(),
                    body: next(),
                    span: a.span,
                })
                .collect(),
        ),
        Sugar::For(n, _, qs, _) => Sugar::For(
            n.clone(),
            Box::new(next()),
            quals(qs, next),
            Box::new(next()),
        ),
        Sugar::While(c, _) => Sugar::While(c.as_ref().map(|_| Box::new(next())), Box::new(next())),
        Sugar::Break => Sugar::Break,
        Sugar::Continue => Sugar::Continue,
        Sugar::Return(_) => Sugar::Return(Box::new(next())),
        Sugar::Comp(_, n, _, qs) => Sugar::Comp(
            Box::new(next()),
            n.clone(),
            Box::new(next()),
            quals(qs, next),
        ),
        Sugar::Default(..) => Sugar::Default(Box::new(next()), Box::new(next())),
        Sugar::Transact(..) => Sugar::Transact(Box::new(next()), Box::new(next())),
        Sugar::Probe(n, _) => Sugar::Probe(n.clone(), Box::new(next())),
        Sugar::OptChain(_, n) => Sugar::OptChain(Box::new(next()), n.clone()),
        Sugar::Range(xs, _) => Sugar::Range(xs.iter().map(|_| next()).collect(), Box::new(next())),
        Sugar::Compose(dir, ..) => Sugar::Compose(*dir, Box::new(next()), Box::new(next())),
        Sugar::Cons(..) => Sugar::Cons(Box::new(next()), Box::new(next())),
        Sugar::PathJoin(..) => Sugar::PathJoin(Box::new(next()), Box::new(next())),
        Sugar::ReadPath(_, steps) => Sugar::ReadPath(Box::new(next()), path(steps, next)),
        Sugar::Reflect(k, n) => Sugar::Reflect(*k, n.clone()),
    }
}

impl Drop for Ty {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        let detach = |node: &mut Self, pending: &mut Vec<Self>| {
            node.each_child_mut(&mut |child| {
                if !matches!(child, Self::Unit) {
                    pending.push(std::mem::replace(child, Self::Unit));
                }
            });
        };
        detach(self, &mut pending);
        while let Some(mut node) = pending.pop() {
            detach(&mut node, &mut pending);
        }
    }
}

impl Clone for Ty {
    fn clone(&self) -> Self {
        enum Task<'a> {
            Visit(&'a Ty),
            Finish(&'a Ty, usize),
        }
        let mut pending = vec![Task::Visit(self)];
        let mut done = Vec::new();
        while let Some(task) = pending.pop() {
            let (node, mark) = match task {
                Task::Visit(node) => {
                    pending.push(Task::Finish(node, done.len()));
                    let start = pending.len();
                    node.each_child(&mut |t| pending.push(Task::Visit(t)));
                    pending[start..].reverse();
                    continue;
                }
                Task::Finish(node, mark) => (node, mark),
            };
            let mut children = done.drain(mark..);
            let copy = node.rebuild(&mut children);
            drop(children);
            done.push(copy);
        }
        done.pop().unwrap()
    }
}

impl Ty {
    fn rebuild(&self, children: &mut impl Iterator<Item = Self>) -> Self {
        let take = |ts: &[Self], it: &mut dyn Iterator<Item = Self>| it.take(ts.len()).collect();
        let row = |r: &Row, it: &mut dyn Iterator<Item = Self>| match r {
            Row::Empty => Row::Empty,
            Row::Cons(ls, tail) => Row::Cons(
                ls.iter()
                    .map(|l| EffLabel {
                        name: l.name.clone(),
                        span: l.span,
                        args: take(&l.args, it),
                    })
                    .collect(),
                tail.clone(),
            ),
        };
        match self {
            Self::Int => Self::Int,
            Self::I64 => Self::I64,
            Self::U64 => Self::U64,
            Self::Bool => Self::Bool,
            Self::Unit => Self::Unit,
            Self::Float => Self::Float,
            Self::Char => Self::Char,
            Self::Str => Self::Str,
            Self::Var(v) => Self::Var(v.clone()),
            Self::State(v) => Self::State(*v),
            Self::Nat(v) => Self::Nat(*v),
            Self::Con(n, ts) => Self::Con(n.clone(), take(ts, children)),
            Self::App(n, ts) => Self::App(n.clone(), take(ts, children)),
            Self::Tuple(ts) => Self::Tuple(take(ts, children)),
            Self::UnboxedTuple(ts) => Self::UnboxedTuple(take(ts, children)),
            Self::UnboxedRecord(fs) => Self::UnboxedRecord(
                fs.iter()
                    .map(|(n, _)| (n.clone(), children.next().unwrap()))
                    .collect(),
            ),
            Self::Shape(r) => Self::Shape(row(r, children)),
            Self::RowLit(r) => Self::RowLit(row(r, children)),
            Self::Forall(vs, _) => Self::Forall(vs.clone(), Box::new(children.next().unwrap())),
            Self::Coeffect(_, c) => Self::Coeffect(Box::new(children.next().unwrap()), c.clone()),
            Self::Fun(ps, r, _) => Self::Fun(
                take(ps, children),
                row(r, children),
                Box::new(children.next().unwrap()),
            ),
        }
    }
}

impl PartialEq for Ty {
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((a, b)) = pending.pop() {
            let row = |r: &Row, s: &Row| match (r, s) {
                (Row::Empty, Row::Empty) => true,
                (Row::Cons(ls, x), Row::Cons(rs, y)) => {
                    x == y
                        && ls.len() == rs.len()
                        && ls
                            .iter()
                            .zip(rs)
                            .all(|(l, r)| l.name == r.name && l.args.len() == r.args.len())
                }
                _ => false,
            };
            let same = match (a, b) {
                (Self::Con(x, ps), Self::Con(y, qs)) | (Self::App(x, ps), Self::App(y, qs)) => {
                    x == y && ps.len() == qs.len()
                }
                (Self::Var(x), Self::Var(y)) => x == y,
                (Self::Nat(x), Self::Nat(y)) => x == y,
                (Self::State(x), Self::State(y)) => x == y,
                (Self::Coeffect(_, x), Self::Coeffect(_, y)) => x == y,
                (Self::Forall(x, _), Self::Forall(y, _)) => x == y,
                (Self::Shape(x), Self::Shape(y)) | (Self::RowLit(x), Self::RowLit(y)) => row(x, y),
                (Self::Fun(ps, x, _), Self::Fun(qs, y, _)) => ps.len() == qs.len() && row(x, y),
                (Self::Tuple(ps), Self::Tuple(qs))
                | (Self::UnboxedTuple(ps), Self::UnboxedTuple(qs)) => ps.len() == qs.len(),
                (Self::UnboxedRecord(ps), Self::UnboxedRecord(qs)) => {
                    ps.iter().map(|p| &p.0).eq(qs.iter().map(|q| &q.0))
                }
                _ => std::mem::discriminant(a) == std::mem::discriminant(b),
            };
            if !same {
                return false;
            }
            let start = pending.len();
            a.each_child(&mut |child| pending.push((child, b)));
            let mut slots = pending[start..].iter_mut();
            b.each_child(&mut |child| slots.next().unwrap().1 = child);
        }
        true
    }
}
