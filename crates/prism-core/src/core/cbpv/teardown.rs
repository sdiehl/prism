//! Terms and thunks can alternate without bound. Detach their recursive
//! edges together, leaving only leaves for Rust's field destructors.
use super::{Comp, Value};
use prism_common::worklist;
use std::mem;

enum Node {
    C(Comp),
    V(Value),
}
impl Node {
    fn drain(mut work: Vec<Self>) {
        while let Some(mut next) = work.pop() {
            match &mut next {
                Self::C(c) => c.detach(&mut work),
                Self::V(v) => v.detach(&mut work),
            }
        }
    }
}

impl Value {
    #[must_use]
    pub const fn take(&mut self) -> Self {
        mem::replace(self, Self::Unit)
    }

    fn detach(&mut self, work: &mut Vec<Node>) {
        match self {
            Self::Thunk(body) => body.enqueue(work),
            Self::Ctor(_, _, fields) | Self::Tuple(fields) | Self::UnboxedTuple(fields) => {
                work.extend(fields.drain(..).map(Node::V));
            }
            Self::UnboxedRecord(fields) => work.extend(fields.drain(..).map(|(_, v)| Node::V(v))),
            Self::Var(_)
            | Self::Int(_)
            | Self::I64(_)
            | Self::U64(_)
            | Self::Float(_)
            | Self::Bool(_)
            | Self::Unit
            | Self::Str(_) => {}
        }
    }
}
impl Comp {
    #[must_use]
    pub const fn take(&mut self) -> Self {
        mem::replace(self, Self::Return(Value::Unit))
    }

    fn enqueue(&mut self, work: &mut Vec<Node>) {
        if !matches!(self, Self::Return(Value::Unit)) {
            work.push(Node::C(self.take()));
        }
    }
    fn detach(&mut self, work: &mut Vec<Node>) {
        match self {
            Self::Return(v)
            | Self::Force(v)
            | Self::Error(v)
            | Self::FloatBuiltin(_, v)
            | Self::Neg(_, v)
            | Self::UnboxedProject(v, _)
            | Self::Dup(v)
            | Self::Drop(v)
            | Self::Reuse(_, v)
            | Self::RefNew(v)
            | Self::RefGet(v) => v.detach(work),
            Self::Bind(a, _, b) => {
                a.enqueue(work);
                b.enqueue(work);
            }
            Self::Lam(_, body) | Self::Mask(_, body) => body.enqueue(work),
            Self::App(callee, args) => {
                callee.enqueue(work);
                work.extend(args.drain(..).map(Node::V));
            }
            Self::If(v, a, b) => {
                v.detach(work);
                a.enqueue(work);
                b.enqueue(work);
            }
            Self::Prim(_, a, b) | Self::InitAt(a, b) | Self::RefSet(a, b) => {
                a.detach(work);
                b.detach(work);
            }
            Self::Call(_, args)
            | Self::Io(_, args)
            | Self::Do(_, args)
            | Self::StrBuiltin(_, args) => work.extend(args.drain(..).map(Node::V)),
            Self::Case(v, arms) => {
                v.detach(work);
                work.extend(arms.drain(..).map(|(_, c)| Node::C(c)));
            }
            Self::Handle {
                body,
                return_body,
                finally_body,
                ops,
                ..
            } => {
                body.enqueue(work);
                for child in return_body.iter_mut().chain(finally_body) {
                    child.enqueue(work);
                }
                for arm in &mut ops.arms {
                    arm.body.enqueue(work);
                }
            }
            Self::WithReuse { freed, body, .. } => {
                freed.detach(work);
                body.enqueue(work);
            }
        }
    }
}

impl Value {
    const fn is_flat(&self) -> bool {
        !matches!(
            self,
            Self::Thunk(_)
                | Self::Ctor(..)
                | Self::Tuple(_)
                | Self::UnboxedTuple(_)
                | Self::UnboxedRecord(_)
        )
    }
}

impl Drop for Comp {
    fn drop(&mut self) {
        let flat = matches!(self, Self::Return(value) if value.is_flat());
        if !flat && !worklist::drops_in_place() && !worklist::drops_rooted(self, Self::take) {
            let mut work = Vec::new();
            self.detach(&mut work);
            Node::drain(work);
        }
    }
}
impl Drop for Value {
    fn drop(&mut self) {
        if !self.is_flat()
            && !worklist::drops_in_place()
            && !worklist::drops_rooted(self, Self::take)
        {
            let mut work = Vec::new();
            self.detach(&mut work);
            Node::drain(work);
        }
    }
}
