use std::collections::BTreeSet;

use crate::error::{ErrKind, TypeError};
use crate::sym::Sym;
use crate::syntax::ast::{Core, Decl};
use crate::types::ty::Type;

use super::super::env::fully_annotated;

pub(super) fn forall_ty_binders(mut ty: &Type, out: &mut BTreeSet<Sym>) {
    loop {
        match ty {
            Type::Forall(name, body) => {
                out.insert(*name);
                ty = body;
            }
            Type::RowForall(_, body) => ty = body,
            _ => return,
        }
    }
}

pub(super) fn poly_recursion_hint(error: TypeError, decl: &Decl<Core>) -> TypeError {
    if fully_annotated(decl) {
        return error;
    }
    match error {
        TypeError::TypeMismatch {
            span,
            expected,
            found,
        } => ErrKind::PolyRecursionMismatch {
            name: decl.name.clone(),
            expected,
            found,
        }
        .at(span),
        other => other,
    }
}
