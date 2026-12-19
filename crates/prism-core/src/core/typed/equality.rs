//! Structural equality includes all witnesses and keeps Rust's float equality.
use super::{TypedComp, TypedCompKind as C, TypedValue, TypedValueKind as V};

enum Pair<'a> {
    Comp(&'a TypedComp, &'a TypedComp),
    Value(&'a TypedValue, &'a TypedValue),
}

impl PartialEq for TypedComp {
    fn eq(&self, other: &Self) -> bool {
        Pair::Comp(self, other).equal()
    }
}

impl PartialEq for TypedValue {
    fn eq(&self, other: &Self) -> bool {
        Pair::Value(self, other).equal()
    }
}

impl<'a> Pair<'a> {
    fn equal(self) -> bool {
        let mut pending = Vec::new();
        let mut pair = self;
        loop {
            let same = match pair {
                Self::Comp(a, b) => a.sig == b.sig && Self::comp(&a.kind, &b.kind, &mut pending),
                Self::Value(a, b) => a.ty == b.ty && Self::value(&a.kind, &b.kind, &mut pending),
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

    fn fields(a: &'a [TypedValue], b: &'a [TypedValue], pending: &mut Vec<Self>) -> bool {
        if a.len() != b.len() {
            return false;
        }
        pending.extend(a.iter().zip(b).rev().map(|(x, y)| Self::Value(x, y)));
        true
    }

    // Float literals compare exactly, as the derived comparison does.
    #[allow(clippy::float_cmp)]
    fn value(a: &'a V, b: &'a V, pending: &mut Vec<Self>) -> bool {
        match (a, b) {
            (V::Thunk(x), V::Thunk(y)) => pending.push(Self::Comp(x, y)),
            (V::Reinterpret(x), V::Reinterpret(y)) => pending.push(Self::Value(x, y)),
            (V::LoweredRepr { value: x, proof: p }, V::LoweredRepr { value: y, proof: q })
                if p == q =>
            {
                pending.push(Self::Value(x, y));
            }
            (
                V::NewtypeRepr {
                    constructor: c,
                    instantiation: i,
                    value: x,
                },
                V::NewtypeRepr {
                    constructor: d,
                    instantiation: j,
                    value: y,
                },
            ) if c == d && i == j => pending.push(Self::Value(x, y)),
            (
                V::Ctor {
                    name: c,
                    tag: t,
                    instantiation: i,
                    fields: x,
                },
                V::Ctor {
                    name: d,
                    tag: u,
                    instantiation: j,
                    fields: y,
                },
            ) if c == d && t == u && i == j => return Self::fields(x, y, pending),
            (V::Tuple(x), V::Tuple(y)) | (V::UnboxedTuple(x), V::UnboxedTuple(y)) => {
                return Self::fields(x, y, pending)
            }
            (V::UnboxedRecord(x), V::UnboxedRecord(y)) if x.len() == y.len() => {
                for ((k, x), (l, y)) in x.iter().zip(y) {
                    if k != l {
                        return false;
                    }
                    pending.push(Self::Value(x, y));
                }
            }
            // Leaves compare field by field here: the derived comparison of a
            // value kind would re-enter this walk through its boxed children.
            (
                V::Var {
                    name: x,
                    instantiation: i,
                },
                V::Var {
                    name: y,
                    instantiation: j,
                },
            ) => return x == y && i == j,
            (V::Unit, V::Unit) => {}
            (V::I64(x), V::I64(y)) | (V::Int(x), V::Int(y)) => return x == y,
            (V::U64(x), V::U64(y)) => return x == y,
            (V::Bool(x), V::Bool(y)) => return x == y,
            (V::Float(x), V::Float(y)) => return x == y,
            (V::Str(x), V::Str(y)) => return x == y,
            _ => return false,
        }
        true
    }

    fn comp(a: &'a C, b: &'a C, pending: &mut Vec<Self>) -> bool {
        match (a, b) {
            (C::Return(x), C::Return(y))
            | (C::Force(x), C::Force(y))
            | (C::Error(x), C::Error(y))
            | (C::Dup(x), C::Dup(y))
            | (C::Drop(x), C::Drop(y))
            | (C::RefNew(x), C::RefNew(y))
            | (C::RefGet(x), C::RefGet(y)) => pending.push(Self::Value(x, y)),
            (C::Bind(f, k, x), C::Bind(g, l, y)) if k == l => {
                pending.extend([Self::Comp(x, y), Self::Comp(f, g)]);
            }
            (C::Lam(p, x), C::Lam(q, y)) if p == q => pending.push(Self::Comp(x, y)),
            (
                C::App {
                    callee: f,
                    instantiation: i,
                    args: x,
                },
                C::App {
                    callee: g,
                    instantiation: j,
                    args: y,
                },
            ) if i == j => {
                pending.push(Self::Comp(f, g));
                return Self::fields(x, y, pending);
            }
            (C::If(v, f, x), C::If(w, g, y)) => {
                pending.extend([Self::Comp(x, y), Self::Comp(f, g), Self::Value(v, w)]);
            }
            (C::Prim(p, v, x), C::Prim(q, w, y)) if p == q => {
                pending.extend([Self::Value(x, y), Self::Value(v, w)]);
            }
            (C::InitAt(v, x), C::InitAt(w, y)) | (C::RefSet(v, x), C::RefSet(w, y)) => {
                pending.extend([Self::Value(x, y), Self::Value(v, w)]);
            }
            (
                C::Call {
                    callee: f,
                    instantiation: i,
                    args: x,
                },
                C::Call {
                    callee: g,
                    instantiation: j,
                    args: y,
                },
            )
            | (
                C::Do {
                    operation: f,
                    instantiation: i,
                    args: x,
                },
                C::Do {
                    operation: g,
                    instantiation: j,
                    args: y,
                },
            ) if f == g && i == j => return Self::fields(x, y, pending),
            (
                C::StrBuiltin {
                    op: f,
                    instantiation: i,
                    args: x,
                },
                C::StrBuiltin {
                    op: g,
                    instantiation: j,
                    args: y,
                },
            ) if f == g && i == j => return Self::fields(x, y, pending),
            (C::Io(p, x), C::Io(q, y)) if p == q => return Self::fields(x, y, pending),
            (C::Case(v, x), C::Case(w, y)) if x.len() == y.len() => {
                pending.push(Self::Value(v, w));
                for ((p, x), (q, y)) in x.iter().zip(y) {
                    if p != q {
                        return false;
                    }
                    pending.push(Self::Comp(x, y));
                }
            }
            (C::FloatBuiltin(p, x), C::FloatBuiltin(q, y)) if p == q => {
                pending.push(Self::Value(x, y));
            }
            (C::Neg(p, x), C::Neg(q, y)) if p == q => pending.push(Self::Value(x, y)),
            (C::UnboxedProject(x, p), C::UnboxedProject(y, q)) if p == q => {
                pending.push(Self::Value(x, y));
            }
            (C::Mask(p, x), C::Mask(q, y)) if p == q => pending.push(Self::Comp(x, y)),
            (C::Reuse(p, x), C::Reuse(q, y)) if p == q => pending.push(Self::Value(x, y)),
            (
                C::WithReuse {
                    token: p,
                    freed: v,
                    body: x,
                },
                C::WithReuse {
                    token: q,
                    freed: w,
                    body: y,
                },
            ) if p == q => pending.extend([Self::Value(v, w), Self::Comp(x, y)]),
            (
                C::Handle {
                    body: x,
                    return_binder: p,
                    return_body: r,
                    finally_body: f,
                    ops: h,
                },
                C::Handle {
                    body: y,
                    return_binder: q,
                    return_body: s,
                    finally_body: g,
                    ops: k,
                },
            ) if p == q && h.forwarded == k.forwarded && h.arms.len() == k.arms.len() => {
                pending.push(Self::Comp(x, y));
                for (a, b) in [(r, s), (f, g)] {
                    match (a, b) {
                        (Some(x), Some(y)) => pending.push(Self::Comp(x, y)),
                        (None, None) => {}
                        _ => return false,
                    }
                }
                for (a, b) in h.arms.iter().zip(&k.arms) {
                    if a.name != b.name
                        || a.params != b.params
                        || a.instantiation != b.instantiation
                        || a.resume != b.resume
                    {
                        return false;
                    }
                    pending.push(Self::Comp(&a.body, &b.body));
                }
            }
            _ => return false,
        }
        true
    }
}
