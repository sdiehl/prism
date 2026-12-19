//! Compare in declaration order. A sequence terminator sorts before every
//! element, so a common prefix compares just like a slice.
use super::{
    coeffect::CoeffectRow,
    ty::{EffRow, Type},
};
use prism_common::sym::Sym;
use std::cmp::Ordering;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Key<'a> {
    End,
    Unit,
    Int,
    I64,
    U64,
    Bool,
    Float,
    Char,
    Str,
    Var(Sym),
    Exist(u32),
    Forall(Sym),
    RowForall(Sym),
    Fun,
    Con(Sym),
    App,
    Tuple,
    UnboxedTuple,
    UnboxedRecord,
    OrNull,
    Row,
    Nat(u64),
    Coeffect,
    Empty,
    Extend(Sym),
    RowVar(Sym),
    RowExist(u32),
    Field(Sym),
    Annotation(&'a CoeffectRow),
}

enum Part<'a> {
    Ty(&'a Type),
    Row(&'a EffRow),
    Args(&'a [Type]),
    Fields(&'a [(Sym, Type)]),
    Annotation(&'a CoeffectRow),
}

impl<'a> Part<'a> {
    fn keys(self) -> impl Iterator<Item = Key<'a>> {
        let mut first = Some(self);
        let mut more = Vec::new();
        std::iter::from_fn(move || loop {
            let part = first.take().or_else(|| more.pop())?;
            return Some(match part {
                Self::Args([]) | Self::Fields([]) => Key::End,
                Self::Args([arg, rest @ ..]) => {
                    more.push(Self::Args(rest));
                    first = Some(Self::Ty(arg));
                    continue;
                }
                Self::Fields([(field, ty), rest @ ..]) => {
                    more.push(Self::Fields(rest));
                    more.push(Self::Ty(ty));
                    Key::Field(*field)
                }
                Self::Annotation(row) => Key::Annotation(row),
                Self::Row(row) => {
                    if let EffRow::Extend(label, rest) = row {
                        more.push(Self::Row(rest));
                        more.push(Self::Args(&label.args));
                    }
                    row_key(row)
                }
                Self::Ty(t) => {
                    match t {
                        Type::Forall(_, b) | Type::RowForall(_, b) | Type::OrNull(b) => {
                            more.push(Self::Ty(b));
                        }
                        Type::Fun(args, row, out) => {
                            more.push(Self::Ty(out));
                            more.push(Self::Row(row));
                            more.push(Self::Args(args));
                        }
                        Type::Con(_, args) | Type::Tuple(args) | Type::UnboxedTuple(args) => {
                            more.push(Self::Args(args));
                        }
                        Type::App(h, a) => {
                            more.push(Self::Ty(a));
                            more.push(Self::Ty(h));
                        }
                        Type::UnboxedRecord(fields) => more.push(Self::Fields(fields)),
                        Type::Row(row) => more.push(Self::Row(row)),
                        Type::Coeffect(inner, row) => {
                            more.push(Self::Annotation(row));
                            more.push(Self::Ty(inner));
                        }
                        _ => {}
                    }
                    type_key(t)
                }
            });
        })
    }
}

const fn type_key(ty: &Type) -> Key<'_> {
    match ty {
        Type::Unit => Key::Unit,
        Type::Int => Key::Int,
        Type::I64 => Key::I64,
        Type::U64 => Key::U64,
        Type::Bool => Key::Bool,
        Type::Float => Key::Float,
        Type::Char => Key::Char,
        Type::Str => Key::Str,
        Type::Var(v) => Key::Var(*v),
        Type::Exist(v) => Key::Exist(*v),
        Type::Nat(n) => Key::Nat(*n),
        Type::Forall(v, _) => Key::Forall(*v),
        Type::RowForall(v, _) => Key::RowForall(*v),
        Type::Fun(..) => Key::Fun,
        Type::Con(n, _) => Key::Con(*n),
        Type::App(..) => Key::App,
        Type::Tuple(_) => Key::Tuple,
        Type::UnboxedTuple(_) => Key::UnboxedTuple,
        Type::UnboxedRecord(_) => Key::UnboxedRecord,
        Type::OrNull(_) => Key::OrNull,
        Type::Row(_) => Key::Row,
        Type::Coeffect(..) => Key::Coeffect,
    }
}

const fn row_key(row: &EffRow) -> Key<'_> {
    match row {
        EffRow::Empty => Key::Empty,
        EffRow::Var(v) => Key::RowVar(*v),
        EffRow::Exist(v) => Key::RowExist(*v),
        EffRow::Extend(label, _) => Key::Extend(label.name),
    }
}

/// Native frames one comparison may nest before the rest of the pair is
/// compared through the heap-backed key streams. Types are shallow in
/// practice, so the common comparison allocates nothing.
const NATIVE_DEPTH: u32 = 24;

fn cmp_types(a: &Type, b: &Type, fuel: u32) -> Ordering {
    let Some(fuel) = fuel.checked_sub(1) else {
        return Part::Ty(a).keys().cmp(Part::Ty(b).keys());
    };
    let head = type_key(a).cmp(&type_key(b));
    if head.is_ne() {
        return head;
    }
    match (a, b) {
        (Type::Forall(_, a), Type::Forall(_, b))
        | (Type::RowForall(_, a), Type::RowForall(_, b))
        | (Type::OrNull(a), Type::OrNull(b)) => cmp_types(a, b, fuel),
        (Type::Fun(pa, ra, oa), Type::Fun(pb, rb, ob)) => cmp_args(pa, pb, fuel)
            .then_with(|| cmp_rows(ra, rb, fuel))
            .then_with(|| cmp_types(oa, ob, fuel)),
        (Type::Con(_, a), Type::Con(_, b))
        | (Type::Tuple(a), Type::Tuple(b))
        | (Type::UnboxedTuple(a), Type::UnboxedTuple(b)) => cmp_args(a, b, fuel),
        (Type::App(ha, aa), Type::App(hb, ab)) => {
            cmp_types(ha, hb, fuel).then_with(|| cmp_types(aa, ab, fuel))
        }
        (Type::UnboxedRecord(a), Type::UnboxedRecord(b)) => {
            for ((na, ta), (nb, tb)) in a.iter().zip(b) {
                let field = na.cmp(nb).then_with(|| cmp_types(ta, tb, fuel));
                if field.is_ne() {
                    return field;
                }
            }
            a.len().cmp(&b.len())
        }
        (Type::Row(a), Type::Row(b)) => cmp_rows(a, b, fuel),
        (Type::Coeffect(ia, ra), Type::Coeffect(ib, rb)) => {
            cmp_types(ia, ib, fuel).then_with(|| ra.cmp(rb))
        }
        _ => Ordering::Equal,
    }
}

fn cmp_args(a: &[Type], b: &[Type], fuel: u32) -> Ordering {
    for (a, b) in a.iter().zip(b) {
        let arg = cmp_types(a, b, fuel);
        if arg.is_ne() {
            return arg;
        }
    }
    a.len().cmp(&b.len())
}

fn cmp_rows(mut a: &EffRow, mut b: &EffRow, fuel: u32) -> Ordering {
    loop {
        let head = row_key(a).cmp(&row_key(b));
        if head.is_ne() {
            return head;
        }
        let (EffRow::Extend(la, ta), EffRow::Extend(lb, tb)) = (a, b) else {
            return Ordering::Equal;
        };
        let args = cmp_args(&la.args, &lb.args, fuel);
        if args.is_ne() {
            return args;
        }
        a = ta;
        b = tb;
    }
}

impl Ord for Type {
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_types(self, other, NATIVE_DEPTH)
    }
}
impl Ord for EffRow {
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_rows(self, other, NATIVE_DEPTH)
    }
}

macro_rules! structural_order {
    ($ty:ty) => {
        impl PartialOrd for $ty {
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                Some(self.cmp(other))
            }
        }
        impl PartialEq for $ty {
            fn eq(&self, other: &Self) -> bool {
                self.cmp(other).is_eq()
            }
        }
    };
}
structural_order!(Type);
structural_order!(EffRow);
