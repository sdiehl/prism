//! Peel the first iteration of a linear buffer loop. Each owned store
//! either reuses its unique input or returns a private copy. The backedge
//! can therefore enter a store-only worker, even for a shared input.
//!
//! A zero-trip loop neither tests nor copies the buffer.
use super::{Builtin, Comp, CoreFn, Sym, Value};

#[derive(Clone, Copy)]
pub(super) enum Phase {
    First(Sym),
    Unique(Sym),
}

impl Phase {
    pub(super) const fn owner(self) -> Sym {
        match self {
            Self::First(f) | Self::Unique(f) => f,
        }
    }
}

fn atom(v: &Value) -> bool {
    matches!(v, Value::Var(_)) || v.literal_scalar_type().is_some()
}

fn simple(c: &Comp) -> bool {
    match c {
        Comp::Dup(v) | Comp::Drop(v) | Comp::Return(v) => atom(v),
        Comp::Prim(_, a, b) => atom(a) && atom(b),
        Comp::StrBuiltin(Builtin::TbufGet, args) => args.iter().all(atom),
        _ => false,
    }
}

fn prefix(mut c: &Comp) -> &Comp {
    while let Comp::Bind(head, _, rest) = c {
        if !simple(head) {
            break;
        }
        c = rest;
    }
    c
}

// All uses of a destination must form one linear chain of owned writes
// and moves, ending in the same argument position. A read-modify-write
// may borrow the old destination for scalar loads before the store.
pub(super) fn eligible(f: &CoreFn, body: &Comp) -> bool {
    let Comp::If(test, yes, no) = prefix(body) else {
        return false;
    };
    if !atom(test) {
        return false;
    }
    match prefix(no) {
        Comp::Return(v) if atom(v) => {}
        Comp::StrBuiltin(Builtin::TbufGet, args) if args.iter().all(atom) => {}
        Comp::Call(g, args) if *g != f.name && args.iter().all(atom) => {}
        _ => return false,
    }
    let mut step = yes.as_ref();
    let mut stores = Vec::new();
    while let Comp::Bind(head, _, rest) = step {
        if let Comp::StrBuiltin(Builtin::TbufSet, args) = head.as_ref() {
            let [Value::Var(x), i, v] = args.as_slice() else {
                return false;
            };
            if !atom(i) || !atom(v) || !f.params.contains(x) || stores.contains(x) {
                return false;
            }
            stores.push(*x);
        } else if !simple(head) {
            return false;
        }
        step = rest;
    }
    let Comp::Call(g, args) = step else {
        return false;
    };
    !stores.is_empty()
        && *g == f.name
        && args.len() == f.params.len()
        && args.iter().all(atom)
        && f.params
            .iter()
            .zip(args)
            .all(|(&x, arg)| !stores.contains(&x) || carried(x, body, args, arg))
}

fn carried(mut owner: Sym, mut c: &Comp, args: &[Value], arg: &Value) -> bool {
    let mut written = false;
    let mut loans = 0_usize;
    loop {
        let used = |v: &Value| matches!(v, Value::Var(x) if *x == owner);
        match c {
            Comp::Bind(head, name, rest) => {
                if *name == owner {
                    return false;
                }
                match head.as_ref() {
                    Comp::Dup(v) if !written && used(v) => {
                        if super::loan_distance(owner, rest).is_none() {
                            return false;
                        }
                        loans += 1;
                    }
                    Comp::StrBuiltin(Builtin::TbufGet, vs)
                        if !written && used(&vs[0]) && loans > 0 =>
                    {
                        loans -= 1;
                    }
                    Comp::StrBuiltin(Builtin::TbufSet, vs) if used(&vs[0]) && !written => {
                        // Every loan must end before the write. Offsets may
                        // differ: the first store detaches shared storage and
                        // LLVM checks loop-carried data dependencies separately.
                        if loans != 0 {
                            return false;
                        }
                        written = true;
                        owner = *name;
                    }
                    Comp::Return(v) if written && used(v) => owner = *name,
                    _ if super::fv::comp(head).contains(&owner) => return false,
                    _ => {}
                }
                c = rest;
            }
            Comp::If(v, yes, _) if !used(v) => c = yes,
            Comp::Call(..) => {
                return written && used(arg) && args.iter().filter(|v| used(v)).count() == 1
            }
            _ => return false,
        }
    }
}
