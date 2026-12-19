// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

//! The lowered interpreter IR: Core compiled once into Rc-linked nodes, plus the
//! lowering from `core` values and computations into that graph.

use std::collections::BTreeMap;
use std::mem;
use std::rc::Rc;

use crate::core::builtins::{Builtin, FloatOp};
use crate::core::{Comp, CoreOp, CorePat, IoOp, NegLane, Value};
use crate::sym::Sym;
use prism_common::worklist::{self, Descend, Stack, Stk};

pub type Cmp = Rc<Node>;

// Core lowered once into Rc-linked nodes so the machine can hold subterms in
// heap frames without deep-cloning them on every step.
#[derive(Debug)]
pub enum Node {
    Return(Atom),
    Bind(Cmp, Sym, Cmp),
    Force(Atom),
    Lam(Rc<[Sym]>, Cmp),
    App(Cmp, Rc<[Atom]>),
    If(Atom, Cmp, Cmp),
    Prim(CoreOp, Atom, Atom),
    Call(Sym, Vec<Atom>),
    Print(Atom),
    PrintNl,
    ReadInt,
    ReadLine,
    Rand,
    Srand(Atom),
    Error(Atom),
    Case(Atom, Vec<(CorePat, Cmp)>),
    FloatBuiltin(FloatOp, Atom),
    Neg(NegLane, Atom),
    Do(Sym, Vec<Atom>),
    Handle(Rc<HandleInfo>),
    Mask(Rc<[Sym]>, Cmp),
    StrBuiltin(Builtin, Vec<Atom>),
    // Verification-only semantics for Core forms that exist after effect
    // lowering / RC / reuse. Ordinary source interpretation never constructs
    // these nodes; `lower_runtime` is the explicit opt-in seam.
    RcNoop(Atom),
    WithReuse { token: Sym, freed: Atom, body: Cmp },
    Reuse(Sym, Atom),
    InitAt(Atom, Atom),
    RefNew(Atom),
    RefGet(Atom),
    RefSet(Atom, Atom),
    Bump(Vec<Atom>),
    ArenaEnter,
    ArenaExit(Vec<Atom>),
    DriveEnter,
    DriveLeave(Vec<Atom>),
}

#[derive(Debug)]
pub enum Atom {
    Var(Sym),
    Int(i64),
    I64(i64),
    U64(u64),
    Float(f64),
    Bool(bool),
    Unit,
    Str(String),
    Thunk(Cmp),
    Ctor(Sym, Vec<Self>),
    Tuple(Vec<Self>),
}

#[derive(Debug)]
pub struct HandleInfo {
    pub(super) body: Cmp,
    pub(super) ops: BTreeMap<Sym, (Vec<Sym>, Sym, Cmp)>,
    pub(super) return_var: Option<Sym>,
    pub(super) return_body: Option<Cmp>,
    pub(super) finally_body: Option<Cmp>,
}

// The subterms a dying node or atom still owns alone. They are moved here
// before their owner is freed, so releasing a lowered program of any depth is a
// loop over this list rather than nested drop glue. A subterm another owner
// still holds stays in place; its last owner's drop comes back through here.
#[derive(Default)]
struct Teardown {
    nodes: Vec<Node>,
    atoms: Vec<Atom>,
}

impl Teardown {
    fn node(&mut self, c: &mut Cmp) {
        if let Some(node) = Rc::get_mut(c) {
            if !node.is_leaf() {
                self.nodes.push(mem::replace(node, Node::PrintNl));
            }
        }
    }

    fn atom(&mut self, a: &mut Atom) {
        match a {
            Atom::Thunk(c) => self.node(c),
            Atom::Ctor(_, fields) | Atom::Tuple(fields) => self.atoms.append(fields),
            _ => {}
        }
    }

    fn atoms(&mut self, atoms: &mut [Atom]) {
        for a in atoms {
            self.atom(a);
        }
    }

    fn handle(&mut self, info: &mut HandleInfo) {
        self.node(&mut info.body);
        for (_, _, clause) in info.ops.values_mut() {
            self.node(clause);
        }
        for clause in info.return_body.iter_mut().chain(&mut info.finally_body) {
            self.node(clause);
        }
    }

    fn finish(mut self) {
        loop {
            if let Some(mut node) = self.nodes.pop() {
                node.detach(&mut self);
            } else if let Some(mut atom) = self.atoms.pop() {
                self.atom(&mut atom);
            } else {
                return;
            }
        }
    }
}

impl Node {
    // Owns no subterm, so freeing it is already shallow.
    const fn is_leaf(&self) -> bool {
        matches!(
            self,
            Self::PrintNl
                | Self::ReadInt
                | Self::ReadLine
                | Self::Rand
                | Self::ArenaEnter
                | Self::DriveEnter
        )
    }

    fn detach(&mut self, out: &mut Teardown) {
        match self {
            Self::PrintNl
            | Self::ReadInt
            | Self::ReadLine
            | Self::Rand
            | Self::ArenaEnter
            | Self::DriveEnter => {}
            Self::Return(a)
            | Self::Force(a)
            | Self::Print(a)
            | Self::Srand(a)
            | Self::Error(a)
            | Self::FloatBuiltin(_, a)
            | Self::Neg(_, a)
            | Self::RcNoop(a)
            | Self::Reuse(_, a)
            | Self::RefNew(a)
            | Self::RefGet(a) => out.atom(a),
            Self::Prim(_, a, b) | Self::InitAt(a, b) | Self::RefSet(a, b) => {
                out.atom(a);
                out.atom(b);
            }
            Self::Call(_, args)
            | Self::Do(_, args)
            | Self::StrBuiltin(_, args)
            | Self::Bump(args)
            | Self::ArenaExit(args)
            | Self::DriveLeave(args) => out.atoms(args),
            Self::Bind(m, _, n) => {
                out.node(m);
                out.node(n);
            }
            Self::Lam(_, body) | Self::Mask(_, body) => out.node(body),
            Self::App(f, args) => {
                out.node(f);
                if let Some(args) = Rc::get_mut(args) {
                    out.atoms(args);
                }
            }
            Self::If(a, t, e) => {
                out.atom(a);
                out.node(t);
                out.node(e);
            }
            Self::Case(a, arms) => {
                out.atom(a);
                for (_, arm) in arms {
                    out.node(arm);
                }
            }
            Self::Handle(info) => {
                if let Some(info) = Rc::get_mut(info) {
                    out.handle(info);
                }
            }
            Self::WithReuse { freed, body, .. } => {
                out.atom(freed);
                out.node(body);
            }
        }
    }
}

impl Drop for Node {
    fn drop(&mut self) {
        if self.is_leaf() {
            return;
        }
        let mut out = Teardown::default();
        self.detach(&mut out);
        out.finish();
    }
}

impl Drop for Atom {
    fn drop(&mut self) {
        if matches!(self, Self::Thunk(_) | Self::Ctor(..) | Self::Tuple(_)) {
            let mut out = Teardown::default();
            out.atom(self);
            out.finish();
        }
    }
}

impl Drop for HandleInfo {
    fn drop(&mut self) {
        let mut out = Teardown::default();
        out.handle(self);
        out.finish();
    }
}

pub(super) fn lower(c: &Comp) -> Cmp {
    lower_on_heap(c, false)
}

/// Lower Core for the verification-only post-lowering evaluator.
pub(super) fn lower_runtime(c: &Comp) -> Cmp {
    lower_on_heap(c, true)
}

// Subterms lower as separate heap tasks, so a deep term never nests on the
// native stack.
fn lower_on_heap(c: &Comp, runtime: bool) -> Cmp {
    Stack::new()
        .enter(|stk| lower_with_runtime(stk, c, runtime))
        .finish()
}

async fn child(stk: &mut Stk, c: &Comp, runtime: bool) -> Cmp {
    stk.descend(|stk| lower_with_runtime(stk, c, runtime)).await
}

async fn atoms(stk: &mut Stk, values: &[Value], runtime: bool) -> Vec<Atom> {
    worklist::map(values, async |value| atom_of(stk, value, runtime).await).await
}

async fn lower_with_runtime(stk: &mut Stk, c: &Comp, runtime: bool) -> Cmp {
    let mut binds = Vec::new();
    let mut cur = c;
    while let Comp::Bind(m, x, n) = cur {
        binds.push((child(stk, m, runtime).await, *x));
        cur = n;
    }
    let mut acc = Rc::new(node(stk, cur, runtime).await);
    for (m, x) in binds.into_iter().rev() {
        acc = Rc::new(Node::Bind(m, x, acc));
    }
    acc
}

async fn node(stk: &mut Stk, c: &Comp, runtime: bool) -> Node {
    match c {
        Comp::Return(v) => Node::Return(atom_of(stk, v, runtime).await),
        Comp::Bind(m, x, n) => Node::Bind(
            child(stk, m, runtime).await,
            *x,
            child(stk, n, runtime).await,
        ),
        Comp::Force(v) => Node::Force(atom_of(stk, v, runtime).await),
        Comp::Lam(ps, b) => Node::Lam(Rc::from(ps.as_slice()), child(stk, b, runtime).await),
        Comp::App(m, args) => Node::App(
            child(stk, m, runtime).await,
            atoms(stk, args, runtime).await.into(),
        ),
        Comp::If(v, t, e) => Node::If(
            atom_of(stk, v, runtime).await,
            child(stk, t, runtime).await,
            child(stk, e, runtime).await,
        ),
        Comp::Prim(op, a, b) => Node::Prim(
            *op,
            atom_of(stk, a, runtime).await,
            atom_of(stk, b, runtime).await,
        ),
        Comp::Call(n, args) => Node::Call(*n, atoms(stk, args, runtime).await),
        Comp::Io(op, args) => match op {
            IoOp::Print | IoOp::PrintF | IoOp::PrintS => {
                Node::Print(atom_of(stk, &args[0], runtime).await)
            }
            IoOp::PrintNl => Node::PrintNl,
            IoOp::ReadInt => Node::ReadInt,
            IoOp::ReadLine => Node::ReadLine,
            IoOp::Rand => Node::Rand,
            IoOp::Srand => Node::Srand(atom_of(stk, &args[0], runtime).await),
        },
        Comp::Error(v) => Node::Error(atom_of(stk, v, runtime).await),
        Comp::Case(v, arms) => Node::Case(
            atom_of(stk, v, runtime).await,
            worklist::map(arms, async |(pattern, body)| {
                (pattern.clone(), child(stk, body, runtime).await)
            })
            .await,
        ),
        Comp::FloatBuiltin(n, v) => Node::FloatBuiltin(*n, atom_of(stk, v, runtime).await),
        Comp::Neg(l, v) => Node::Neg(*l, atom_of(stk, v, runtime).await),
        Comp::UnboxedProject(_, _) => unreachable!("unboxed record projection is not lowered yet"),
        Comp::Do(op, args) => Node::Do(*op, atoms(stk, args, runtime).await),
        Comp::Handle {
            body,
            return_var,
            return_body,
            finally_body,
            ops,
        } => {
            let body = child(stk, body, runtime).await;
            let mut clauses = BTreeMap::new();
            for op in ops {
                let clause = child(stk, &op.body, runtime).await;
                clauses.insert(op.name, (op.params.clone(), op.resume, clause));
            }
            Node::Handle(Rc::new(HandleInfo {
                body,
                ops: clauses,
                return_var: *return_var,
                return_body: match return_body {
                    Some(body) => Some(child(stk, body, runtime).await),
                    None => None,
                },
                finally_body: match finally_body {
                    Some(body) => Some(child(stk, body, runtime).await),
                    None => None,
                },
            }))
        }
        Comp::Mask(ops, b) => Node::Mask(Rc::from(ops.as_slice()), child(stk, b, runtime).await),
        Comp::StrBuiltin(Builtin::Bump, args) if runtime => {
            Node::Bump(atoms(stk, args, runtime).await)
        }
        // The region brackets the arena pass emits around a `with_arena`
        // activation. The verifier has no regions (values are Rust data), so
        // enter yields a placeholder token and exit passes the result through;
        // both are unobservable, exactly the native contract.
        Comp::StrBuiltin(Builtin::ArenaEnter, _) if runtime => Node::ArenaEnter,
        Comp::StrBuiltin(Builtin::ArenaExit, args) if runtime => {
            Node::ArenaExit(atoms(stk, args, runtime).await)
        }
        // The stack-budget brackets the effect trampoline emits around a tail
        // hop the native code cannot make a tail call. The verifier's frames
        // live on the heap, so it has no budget to spend: enter always grants
        // a unit and leave passes the hop's result through, both unobservable.
        Comp::StrBuiltin(Builtin::DriveEnter, _) if runtime => Node::DriveEnter,
        Comp::StrBuiltin(Builtin::DriveLeave, args) if runtime => {
            Node::DriveLeave(atoms(stk, args, runtime).await)
        }
        Comp::StrBuiltin(n, args) => Node::StrBuiltin(*n, atoms(stk, args, runtime).await),
        // The interpreter runs un-lowered core; Dup/Drop/WithReuse/Reuse and the
        // mutable-cell Ref ops are injected only by codegen-side lowering (RC
        // reuse, var erasure) and must never reach here. Masking them to a silent
        // sink would hide the invariant breaking.
        Comp::Dup(value) | Comp::Drop(value) if runtime => {
            Node::RcNoop(atom_of(stk, value, runtime).await)
        }
        Comp::WithReuse { token, freed, body } if runtime => Node::WithReuse {
            token: *token,
            freed: atom_of(stk, freed, runtime).await,
            body: child(stk, body, runtime).await,
        },
        Comp::Reuse(token, value) if runtime => {
            Node::Reuse(*token, atom_of(stk, value, runtime).await)
        }
        Comp::InitAt(cell, value) if runtime => Node::InitAt(
            atom_of(stk, cell, runtime).await,
            atom_of(stk, value, runtime).await,
        ),
        Comp::RefNew(value) if runtime => Node::RefNew(atom_of(stk, value, runtime).await),
        Comp::RefGet(value) if runtime => Node::RefGet(atom_of(stk, value, runtime).await),
        Comp::RefSet(cell, value) if runtime => Node::RefSet(
            atom_of(stk, cell, runtime).await,
            atom_of(stk, value, runtime).await,
        ),
        Comp::Dup(_)
        | Comp::Drop(_)
        | Comp::WithReuse { .. }
        | Comp::Reuse(..)
        | Comp::InitAt(..)
        | Comp::RefNew(_)
        | Comp::RefGet(_)
        | Comp::RefSet(..) => unreachable!(
            "lowering-only node reached the interpreter; use the explicit lowered verifier"
        ),
    }
}

// A value with no subterms lowers without scheduling anything.
fn leaf(v: &Value) -> Option<Atom> {
    Some(match v {
        Value::Var(x) => Atom::Var(*x),
        Value::Int(n) => Atom::Int(*n),
        Value::I64(n) => Atom::I64(*n),
        Value::U64(n) => Atom::U64(*n),
        Value::Float(f) => Atom::Float(*f),
        Value::Bool(b) => Atom::Bool(*b),
        Value::Unit => Atom::Unit,
        Value::Str(s) => Atom::Str(s.clone()),
        Value::Thunk(_)
        | Value::Ctor(..)
        | Value::Tuple(_)
        | Value::UnboxedTuple(_)
        | Value::UnboxedRecord(_) => return None,
    })
}

async fn atom_of(stk: &mut Stk, v: &Value, runtime: bool) -> Atom {
    if let Some(atom) = leaf(v) {
        return atom;
    }
    match v {
        Value::Thunk(c) => Atom::Thunk(child(stk, c, runtime).await),
        Value::Ctor(n, _, vs) => Atom::Ctor(*n, fields(stk, vs, runtime).await),
        // An unboxed tuple is a tuple to the interpreter: the reference semantics
        // are identical; only native code generation realizes the heap-cell-free
        // layout.
        Value::Tuple(vs) | Value::UnboxedTuple(vs) => Atom::Tuple(fields(stk, vs, runtime).await),
        // Unboxed records and their projection are not lowered past elaboration
        // yet (elaboration rejects them), so no such Core value reaches the
        // interpreter.
        Value::UnboxedRecord(_) => unreachable!("unboxed records are not lowered yet"),
        _ => unreachable!("leaves lower before the match"),
    }
}

// Constructor and tuple fields. A leaf lowers in place; a nested field is its
// own heap task.
async fn fields(stk: &mut Stk, values: &[Value], runtime: bool) -> Vec<Atom> {
    worklist::map(values, async |value| match leaf(value) {
        Some(atom) => atom,
        None => stk.descend(|stk| atom_of(stk, value, runtime)).await,
    })
    .await
}
