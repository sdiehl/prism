//! Expand shared nodes at each use under that use's lexical environment.
//! Delayed scope entry preserves fresh-symbol order across sibling bodies.

use prism_common::worklist;

use super::{Builder, CodecError, Node, RawPat};
use crate::core::{CheckedHandler, Comp, CorePat, HandleOp, Value};
use crate::sym::Sym;

enum Task<'a> {
    Read(u32),
    Finish(&'a Node, usize),
    Scope(u64, Option<u32>),
    Arm(&'a RawPat, u32),
    Exit(usize),
}

enum Part {
    Computation(Comp),
    Value(Value),
    Binders(Vec<Sym>),
    Pattern(CorePat),
}

impl Part {
    fn comp(self) -> Result<Comp, CodecError> {
        match self {
            Self::Computation(c) => Ok(c),
            _ => Err(CodecError::Malformed),
        }
    }

    fn value(self) -> Result<Value, CodecError> {
        match self {
            Self::Value(v) => Ok(v),
            _ => Err(CodecError::Malformed),
        }
    }
}

struct Children<'a>(std::vec::Drain<'a, Part>);

impl Children<'_> {
    fn next(&mut self) -> Result<Part, CodecError> {
        self.0.next().ok_or(CodecError::Malformed)
    }
    fn value(&mut self) -> Result<Value, CodecError> {
        self.next()?.value()
    }
    fn values(self) -> Result<Vec<Value>, CodecError> {
        self.0.map(Part::value).collect()
    }
    fn comp(&mut self) -> Result<Box<Comp>, CodecError> {
        self.next()?.comp().map(Box::new)
    }
    fn names(&mut self) -> Result<Vec<Sym>, CodecError> {
        match self.next()? {
            Part::Binders(names) => Ok(names),
            _ => Err(CodecError::Malformed),
        }
    }
    fn binder(&mut self) -> Result<Sym, CodecError> {
        self.names()?.pop().ok_or(CodecError::Malformed)
    }
}

impl Node {
    fn schedule<'a>(&'a self, tasks: &mut Vec<Task<'a>>) -> Result<(), CodecError> {
        match self {
            Self::Var(_)
            | Self::Int(_)
            | Self::I64(_)
            | Self::U64(_)
            | Self::Float(_)
            | Self::Bool(_)
            | Self::Unit
            | Self::Str(_) => {}
            Self::Thunk(n)
            | Self::Return(n)
            | Self::Force(n)
            | Self::Error(n)
            | Self::Dup(n)
            | Self::Drop(n)
            | Self::RefNew(n)
            | Self::RefGet(n)
            | Self::FloatOp(_, n)
            | Self::Neg(_, n)
            | Self::UnboxedProject(n, _)
            | Self::Mask(_, n)
            | Self::Reuse(_, n) => tasks.push(Task::Read(*n)),
            Self::Ctor(_, _, args)
            | Self::Tuple(args)
            | Self::UnboxedTuple(args)
            | Self::Call(_, args)
            | Self::Io(_, args)
            | Self::Do(_, args)
            | Self::StrOp(_, args) => tasks.extend(args.iter().rev().copied().map(Task::Read)),
            Self::UnboxedRecord(fields) => {
                tasks.extend(fields.iter().rev().map(|(_, i)| Task::Read(*i)));
            }
            Self::App(f, args) => {
                tasks.extend(args.iter().rev().copied().map(Task::Read));
                tasks.push(Task::Read(*f));
            }
            Self::RefSet(a, b) | Self::Prim(_, a, b) => {
                tasks.extend([Task::Read(*b), Task::Read(*a)]);
            }
            Self::Bind(a, b) | Self::WithReuse(a, b) => {
                tasks.extend([Task::Scope(1, Some(*b)), Task::Read(*a)]);
            }
            Self::Lam(n, body) => tasks.push(Task::Scope(*n, Some(*body))),
            Self::If(v, t, e) => tasks.extend([Task::Read(*e), Task::Read(*t), Task::Read(*v)]),
            Self::Case(v, arms) => {
                tasks.extend(arms.iter().rev().map(|(p, i)| Task::Arm(p, *i)));
                tasks.push(Task::Read(*v));
            }
            Self::Handle {
                body,
                ret_var,
                ret_body,
                ops,
                fin_body,
            } => {
                for (_, n, i) in ops.iter().rev() {
                    let count = n.checked_add(1).ok_or(CodecError::Malformed)?;
                    tasks.push(Task::Scope(count, Some(*i)));
                }
                tasks.push(Task::Scope(u64::from(*ret_var), *ret_body));
                tasks.extend(fin_body.map(Task::Read));
                tasks.push(Task::Read(*body));
            }
        }
        Ok(())
    }
}

impl Builder<'_> {
    pub(super) fn comp(&mut self, root: u32, binders: &mut Vec<Sym>) -> Result<Comp, CodecError> {
        let nodes = self.nodes;
        let mut results = worklist::try_run(Task::Read(root), |task, tasks, parts| {
            match task {
                Task::Read(i) => {
                    self.descend()?;
                    let node = nodes.get(i as usize).ok_or(CodecError::BadReference)?;
                    tasks.push(Task::Finish(node, parts.len()));
                    node.schedule(tasks)?;
                }
                Task::Finish(node, mark) => {
                    let part = self.assemble(node, Children(parts.drain(mark..)), binders)?;
                    parts.push(part);
                    self.depth -= 1;
                }
                Task::Scope(n, body) => {
                    let count = self.binder_count(n)?;
                    self.budget -= count;
                    let fresh: Vec<_> = (0..count).map(|_| Sym::fresh()).collect();
                    tasks.push(Task::Exit(binders.len()));
                    binders.extend_from_slice(&fresh);
                    parts.push(Part::Binders(fresh));
                    tasks.extend(body.map(Task::Read));
                }
                Task::Arm(pattern, body) => {
                    let (pat, names) = Self::build_pat(pattern);
                    tasks.extend([Task::Exit(binders.len()), Task::Read(body)]);
                    binders.extend(names);
                    parts.push(Part::Pattern(pat));
                }
                Task::Exit(base) => binders.truncate(base),
            }
            Ok::<_, CodecError>(())
        })?;
        results.pop().ok_or(CodecError::Malformed)?.comp()
    }

    fn assemble(
        &self,
        node: &Node,
        mut children: Children<'_>,
        binders: &[Sym],
    ) -> Result<Part, CodecError> {
        Ok(Part::Computation(match node {
            Node::Var(r) => return Ok(Part::Value(Value::Var(self.resolve(r, binders)?))),
            Node::Int(n) => return Ok(Part::Value(Value::Int(*n))),
            Node::I64(n) => return Ok(Part::Value(Value::I64(*n))),
            Node::U64(n) => return Ok(Part::Value(Value::U64(*n))),
            Node::Float(n) => return Ok(Part::Value(Value::Float(*n))),
            Node::Bool(n) => return Ok(Part::Value(Value::Bool(*n))),
            Node::Unit => return Ok(Part::Value(Value::Unit)),
            Node::Str(s) => return Ok(Part::Value(Value::Str(s.clone()))),
            Node::Thunk(_) => return Ok(Part::Value(Value::Thunk(children.comp()?))),
            Node::Ctor(n, t, _) => {
                return Ok(Part::Value(Value::Ctor(
                    Sym::new(n),
                    usize::try_from(*t).map_err(|_| CodecError::Malformed)?,
                    children.values()?,
                )))
            }
            Node::Tuple(_) => return Ok(Part::Value(Value::Tuple(children.values()?))),
            Node::UnboxedTuple(_) => {
                return Ok(Part::Value(Value::UnboxedTuple(children.values()?)))
            }
            Node::UnboxedRecord(fields) => {
                let mut out = Vec::with_capacity(fields.len());
                for (name, _) in fields {
                    out.push((Sym::new(name), children.value()?));
                }
                return Ok(Part::Value(Value::UnboxedRecord(out)));
            }
            Node::Return(_) => Comp::Return(children.value()?),
            Node::Force(_) => Comp::Force(children.value()?),
            Node::Error(_) => Comp::Error(children.value()?),
            Node::Dup(_) => Comp::Dup(children.value()?),
            Node::Drop(_) => Comp::Drop(children.value()?),
            Node::RefNew(_) => Comp::RefNew(children.value()?),
            Node::RefGet(_) => Comp::RefGet(children.value()?),
            Node::RefSet(..) => Comp::RefSet(children.value()?, children.value()?),
            Node::Bind(..) => Comp::Bind(children.comp()?, children.binder()?, children.comp()?),
            Node::Lam(..) => Comp::Lam(children.names()?, children.comp()?),
            Node::App(..) => Comp::App(children.comp()?, children.values()?),
            Node::If(..) => Comp::If(children.value()?, children.comp()?, children.comp()?),
            Node::Prim(op, ..) => Comp::Prim(*op, children.value()?, children.value()?),
            Node::Call(head, _) => Comp::Call(self.resolve(head, binders)?, children.values()?),
            Node::Io(op, _) => Comp::Io(*op, children.values()?),
            Node::FloatOp(op, _) => Comp::FloatBuiltin(*op, children.value()?),
            Node::Neg(lane, _) => Comp::Neg(*lane, children.value()?),
            Node::UnboxedProject(_, field) => {
                Comp::UnboxedProject(children.value()?, Sym::new(field))
            }
            Node::Do(op, _) => Comp::Do(Sym::new(op), children.values()?),
            Node::StrOp(b, _) => Comp::StrBuiltin(*b, children.values()?),
            Node::Case(_, arms) => {
                let scrutinee = children.value()?;
                let mut out = Vec::with_capacity(arms.len());
                for _ in arms {
                    let Part::Pattern(pat) = children.next()? else {
                        return Err(CodecError::Malformed);
                    };
                    out.push((pat, children.next()?.comp()?));
                }
                Comp::Case(scrutinee, out)
            }
            Node::Handle {
                ret_body,
                ops,
                fin_body,
                ..
            } => {
                let body = children.comp()?;
                let finally_body = fin_body.map(|_| children.comp()).transpose()?;
                let return_var = children.names()?.pop();
                let return_body = ret_body.map(|_| children.comp()).transpose()?;
                let mut arms = Vec::with_capacity(ops.len());
                for (name, _, _) in ops {
                    let mut params = children.names()?;
                    let resume = params.pop().ok_or(CodecError::Malformed)?;
                    arms.push(HandleOp {
                        name: Sym::new(name),
                        params,
                        resume,
                        body: children.next()?.comp()?,
                    });
                }
                Comp::Handle {
                    body,
                    finally_body,
                    return_var,
                    return_body,
                    ops: CheckedHandler::new(arms).map_err(|_| CodecError::Malformed)?,
                }
            }
            Node::Mask(names, _) => Comp::Mask(
                names.iter().map(|name| Sym::new(name)).collect(),
                children.comp()?,
            ),
            Node::WithReuse(..) => Comp::WithReuse {
                freed: children.value()?,
                token: children.binder()?,
                body: children.comp()?,
            },
            Node::Reuse(token, _) => Comp::Reuse(self.resolve(token, binders)?, children.value()?),
        }))
    }
}
