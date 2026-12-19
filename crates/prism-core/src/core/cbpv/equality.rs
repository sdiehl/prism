//! Paired traversal compares all stored fields, including float bits
//! and the cached resume classification, without invoking a compiler pass.
use super::{Comp, Value};

enum Pair<'a> {
    Term(&'a Comp, &'a Comp),
    Data(&'a Value, &'a Value),
}

impl PartialEq for Comp {
    fn eq(&self, other: &Self) -> bool {
        Pair::Term(self, other).equal()
    }
}
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        Pair::Data(self, other).equal()
    }
}
impl<'a> Pair<'a> {
    fn equal(self) -> bool {
        let mut pending = Vec::new();
        let mut pair = self;
        loop {
            let same = match pair {
                Self::Term(a, b) => Self::term(a, b, &mut pending),
                Self::Data(a, b) => Self::data(a, b, &mut pending),
            };
            if !same {
                return false;
            }
            let Some(next) = pending.pop() else {
                return true;
            };
            pair = next;
        }
    }

    fn fields(a: &'a [Value], b: &'a [Value], pending: &mut Vec<Self>) -> bool {
        if a.len() != b.len() {
            return false;
        }
        pending.extend(a.iter().zip(b).rev().map(|(x, y)| Self::Data(x, y)));
        true
    }

    fn data(a: &'a Value, b: &'a Value, pending: &mut Vec<Self>) -> bool {
        match (a, b) {
            (Value::Var(a), Value::Var(b)) => a == b,
            (Value::Int(a), Value::Int(b)) | (Value::I64(a), Value::I64(b)) => a == b,
            (Value::U64(a), Value::U64(b)) => a == b,
            (Value::Float(a), Value::Float(b)) => a.to_bits() == b.to_bits(),
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Unit, Value::Unit) => true,
            (Value::Str(a), Value::Str(b)) => a == b,
            (Value::Thunk(a), Value::Thunk(b)) => {
                pending.push(Self::Term(a, b));
                true
            }
            (Value::Ctor(an, aa, avs), Value::Ctor(bn, ba, bvs)) => {
                an == bn && aa == ba && Self::fields(avs, bvs, pending)
            }
            (Value::Tuple(a), Value::Tuple(b))
            | (Value::UnboxedTuple(a), Value::UnboxedTuple(b)) => Self::fields(a, b, pending),
            (Value::UnboxedRecord(a), Value::UnboxedRecord(b)) => {
                a.len() == b.len()
                    && a.iter().zip(b).all(|((n, x), (m, y))| {
                        pending.push(Self::Data(x, y));
                        n == m
                    })
            }
            _ => false,
        }
    }

    fn term(a: &'a Comp, b: &'a Comp, pending: &mut Vec<Self>) -> bool {
        match (a, b) {
            (Comp::Return(x), Comp::Return(y))
            | (Comp::Force(x), Comp::Force(y))
            | (Comp::Error(x), Comp::Error(y))
            | (Comp::Dup(x), Comp::Dup(y))
            | (Comp::Drop(x), Comp::Drop(y))
            | (Comp::RefNew(x), Comp::RefNew(y))
            | (Comp::RefGet(x), Comp::RefGet(y)) => pending.push(Self::Data(x, y)),
            (Comp::Bind(x, n, u), Comp::Bind(y, m, v)) if n == m => {
                pending.extend([Self::Term(u, v), Self::Term(x, y)]);
            }
            (Comp::Lam(ns, x), Comp::Lam(ms, y)) | (Comp::Mask(ns, x), Comp::Mask(ms, y))
                if ns == ms =>
            {
                pending.push(Self::Term(x, y));
            }
            (Comp::App(x, xs), Comp::App(y, ys)) => {
                pending.push(Self::Term(x, y));
                return Self::fields(xs, ys, pending);
            }
            (Comp::If(c, x, u), Comp::If(d, y, v)) => {
                pending.extend([Self::Term(u, v), Self::Term(x, y), Self::Data(c, d)]);
            }
            (Comp::Prim(op, x, u), Comp::Prim(other, y, v)) if op == other => {
                pending.extend([Self::Data(u, v), Self::Data(x, y)]);
            }
            (Comp::InitAt(x, u), Comp::InitAt(y, v)) | (Comp::RefSet(x, u), Comp::RefSet(y, v)) => {
                pending.extend([Self::Data(u, v), Self::Data(x, y)]);
            }
            (Comp::Call(n, x), Comp::Call(m, y)) | (Comp::Do(n, x), Comp::Do(m, y)) => {
                return n == m && Self::fields(x, y, pending)
            }
            (Comp::Io(n, x), Comp::Io(m, y)) => return n == m && Self::fields(x, y, pending),
            (Comp::StrBuiltin(n, x), Comp::StrBuiltin(m, y)) => {
                return n == m && Self::fields(x, y, pending)
            }
            (Comp::Case(x, xs), Comp::Case(y, ys)) if xs.len() == ys.len() => {
                for ((p, u), (q, v)) in xs.iter().zip(ys) {
                    if p != q {
                        return false;
                    }
                    pending.push(Self::Term(u, v));
                }
                pending.push(Self::Data(x, y));
            }
            (Comp::FloatBuiltin(n, x), Comp::FloatBuiltin(m, y)) if n == m => {
                pending.push(Self::Data(x, y));
            }
            (Comp::Neg(n, x), Comp::Neg(m, y)) if n == m => pending.push(Self::Data(x, y)),
            (Comp::UnboxedProject(x, n), Comp::UnboxedProject(y, m))
            | (Comp::Reuse(n, x), Comp::Reuse(m, y))
                if n == m =>
            {
                pending.push(Self::Data(x, y));
            }
            (
                Comp::WithReuse {
                    token: n,
                    freed: x,
                    body: u,
                },
                Comp::WithReuse {
                    token: m,
                    freed: y,
                    body: v,
                },
            ) if n == m => pending.extend([Self::Term(u, v), Self::Data(x, y)]),
            (
                Comp::Handle {
                    body: x,
                    return_var: n,
                    return_body: r,
                    finally_body: f,
                    ops: xs,
                },
                Comp::Handle {
                    body: y,
                    return_var: m,
                    return_body: s,
                    finally_body: g,
                    ops: ys,
                },
            ) if n == m && xs.uses == ys.uses && xs.len() == ys.len() => {
                for (left, right) in [(r, s), (f, g)] {
                    match (left, right) {
                        (Some(u), Some(v)) => pending.push(Self::Term(u, v)),
                        (None, None) => {}
                        _ => return false,
                    }
                }
                for (left, right) in xs.iter().zip(ys) {
                    if left.name != right.name
                        || left.params != right.params
                        || left.resume != right.resume
                    {
                        return false;
                    }
                    pending.push(Self::Term(&left.body, &right.body));
                }
                pending.push(Self::Term(x, y));
            }
            _ => return false,
        }
        true
    }
}
