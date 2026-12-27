// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

//! Builtin-signature parsing: the registry signature strings (`"(Float) ->
//! F32x4"`) lexed, parsed through the type-signature grammar, and converted
//! structurally into [`Type`].
//!
//! Pure and environment-free, so the typed-Core builder and verifier can parse
//! intrinsic signatures without the checker.

use std::collections::BTreeSet;

use prism_common::sym::Sym;
use prism_common::worklist::{Descend, Stack, Stk};
use prism_syntax::ast;
use prism_syntax::error::TypeError;
use prism_syntax::kw;
use prism_syntax::lex::{lex_raw, LexSpanned, Token};
use prism_syntax::names;
use prism_syntax::TypeSigParser;

use crate::types::ty::{EffRow, Label};
use crate::types::Type;

/// [`parse_sig`] returning only the type, the shape the typed-Core intrinsic
/// tables consume.
///
/// # Errors
/// Fails when the signature does not lex, parse, or convert.
pub fn parse_checked_signature(name: &str, signature: &str) -> Result<Type, TypeError> {
    parse_sig(name, signature).map(|(ty, _)| ty)
}

#[must_use]
pub fn convert_data(t: &ast::Ty) -> Type {
    convert_data_rp(t, &BTreeSet::new())
}

// The core of `convert_data`, aware of the current declaration's `Row`-kinded
// parameters `rp`. A variable named in `rp` is an effect row, so it lowers to
// `Type::Row(Var(..))` wherever it appears (notably as the argument at a
// `Row`-kinded position of a `Con`, `Cmd(a, e)`); every other name is a type
// variable, exactly as before. `rp` is empty for all non-data-field callers.
#[must_use]
pub fn convert_data_rp(t: &ast::Ty, rp: &BTreeSet<Sym>) -> Type {
    data_leaf(t, rp).unwrap_or_else(|| Stack::new().enter(|stk| data_node(stk, t, rp)).finish())
}

// A written type with no nested type, answered without a heap frame.
fn data_leaf(t: &ast::Ty, rp: &BTreeSet<Sym>) -> Option<Type> {
    Some(match t {
        ast::Ty::Int => Type::Int,
        ast::Ty::I64 => Type::I64,
        ast::Ty::U64 => Type::U64,
        ast::Ty::Bool => Type::Bool,
        ast::Ty::Unit => Type::Unit,
        ast::Ty::Float => Type::Float,
        ast::Ty::Char => Type::Char,
        ast::Ty::Str => Type::Str,
        ast::Ty::Var(n) => {
            let s = Sym::from(n);
            if rp.contains(&s) {
                Type::Row(EffRow::Var(s))
            } else {
                Type::Var(s)
            }
        }
        // A `var` state cell reuses the pinned existential id it was desugared to;
        // see the canonical note on `ast::Ty::State`.
        ast::Ty::State(n) => Type::Exist(*n),
        ast::Ty::Nat(v) => Type::Nat(*v),
        ast::Ty::Coeffect(..)
        | ast::Ty::Forall(..)
        | ast::Ty::Fun(..)
        | ast::Ty::Con(..)
        | ast::Ty::App(..)
        | ast::Ty::Tuple(_)
        | ast::Ty::UnboxedTuple(_)
        | ast::Ty::UnboxedRecord(_)
        | ast::Ty::Shape(_)
        | ast::Ty::RowLit(_) => return None,
    })
}

async fn data_ty(stk: &mut Stk, t: &ast::Ty, rp: &BTreeSet<Sym>) -> Type {
    match data_leaf(t, rp) {
        Some(leaf) => leaf,
        None => stk.descend(|stk| data_node(stk, t, rp)).await,
    }
}

async fn data_all(stk: &mut Stk, ts: &[ast::Ty], rp: &BTreeSet<Sym>) -> Vec<Type> {
    let mut out = Vec::with_capacity(ts.len());
    for t in ts {
        out.push(data_ty(stk, t, rp).await);
    }
    out
}

// A nested quantifier with the same spelling starts a new scope.
fn is_row_binder(body: &ast::Ty, name: &str) -> bool {
    let mut pending = vec![body];
    while let Some(ty) = pending.pop() {
        match ty {
            ast::Ty::Forall(names, _) if names.iter().any(|n| n == name) => continue,
            ast::Ty::Fun(_, row, _) | ast::Ty::RowLit(row) | ast::Ty::Shape(row) => {
                if let ast::Row::Cons(labels, tail) = row {
                    if tail.as_deref() == Some(name)
                        || labels.iter().any(|l| l.name == name && l.args.is_empty())
                    {
                        return true;
                    }
                }
            }
            _ => {}
        }
        ty.each_child(&mut |child| pending.push(child));
    }
    false
}

// One nested written type per heap frame.
async fn data_node(stk: &mut Stk, t: &ast::Ty, rp: &BTreeSet<Sym>) -> Type {
    match t {
        // A closure-usage row (`@ once`, `@ many`) survives desugar on function
        // types and is part of the checked signature, so a reparse must keep it:
        // dropping it here would erase the contract from every interface
        // round trip. The row carries no variables, so `rp` does not apply.
        ast::Ty::Coeffect(inner, row) => {
            Type::Coeffect(Box::new(data_ty(stk, inner, rp).await), row.clone())
        }
        ast::Ty::Forall(names, body) => {
            // Scheme display groups type and row binders together and
            // prints a tail alongside the labels. Recover its kind from
            // row positions before converting the quantified body.
            let mut rows = rp.clone();
            for name in names {
                let var = Sym::from(name);
                if is_row_binder(body, name) {
                    rows.insert(var);
                } else {
                    rows.remove(&var);
                }
            }
            let mut ty = data_ty(stk, body, &rows).await;
            for name in names.iter().rev().map(Sym::from) {
                ty = if rows.contains(&name) {
                    Type::RowForall(name, Box::new(ty))
                } else {
                    Type::Forall(name, Box::new(ty))
                };
            }
            ty
        }
        ast::Ty::Fun(ps, row, r) => {
            let params = data_all(stk, ps, rp).await;
            let row = data_row(stk, row, rp).await;
            Type::fun_eff(params, row, data_ty(stk, r, rp).await)
        }
        ast::Ty::Con(n, args) if n == kw::TY_OR_NULL && args.len() == 1 => {
            Type::OrNull(Box::new(data_ty(stk, &args[0], rp).await))
        }
        ast::Ty::Con(n, args) => Type::Con(Sym::from(n), data_all(stk, args, rp).await),
        ast::Ty::App(v, args) => Type::apps(Type::Var(Sym::from(v)), data_all(stk, args, rp).await),
        ast::Ty::Tuple(ts) => Type::Tuple(data_all(stk, ts, rp).await),
        ast::Ty::UnboxedTuple(ts) => Type::UnboxedTuple(data_all(stk, ts, rp).await),
        ast::Ty::UnboxedRecord(fs) => {
            let mut fields = Vec::with_capacity(fs.len());
            for (n, x) in fs {
                fields.push((Sym::from(n.as_str()), data_ty(stk, x, rp).await));
            }
            Type::UnboxedRecord(fields)
        }
        ast::Ty::Shape(row) | ast::Ty::RowLit(row) => Type::Row(data_row(stk, row, rp).await),
        // Leaves are answered by `data_leaf` before a frame is scheduled.
        leaf => data_leaf(leaf, rp).unwrap_or(Type::Unit),
    }
}

/// A builtin signature carries its latent effects on the arrow, and the env
/// type keeps that row.
///
/// A builtin is a function whose effects inference must attribute at every call
/// site, exactly like a surface function's inferred row. The returned label
/// list is the parsed row, checked by the signature-parsing tests.
///
/// # Errors
/// [`TypeError::InternalInvariant`] naming the builtin, when its signature text
/// does not lex or does not parse.
pub fn parse_sig(name: &str, sig: &str) -> Result<(Type, Vec<String>), TypeError> {
    let (tokens, _) = lex_raw(sig).map_err(|e| TypeError::InternalInvariant {
        msg: format!("builtin `{name}` signature `{sig}`: {e}"),
    })?;
    let tokens = if names::is_private(sig) {
        interface_names(&tokens)
    } else {
        tokens
    };
    let ty = TypeSigParser::new()
        .parse(tokens)
        .map_err(|e| TypeError::InternalInvariant {
            msg: format!("builtin `{name}` signature `{sig}`: {e:?}"),
        })?;
    let effs = sig_row(&ty);
    Ok((convert_data(&ty), effs))
}

// Interfaces can mention a module-private nominal without exporting its
// constructor. Recover the canonical symbol only in serialized signatures.
// Whitespace around a usage annotation keeps its @ a separate token.
fn interface_names(tokens: &[LexSpanned]) -> Vec<LexSpanned> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut rest = tokens;
    while let Some((token, tail)) = rest.split_first() {
        if let [(lo, Token::UIdent(module) | Token::QualName(module), end), (at, Token::At, after), (start, Token::UIdent(ty), hi), more @ ..] =
            rest
        {
            if end == at && after == start {
                out.push((*lo, Token::QualName(names::private(module, ty)), *hi));
                rest = more;
                continue;
            }
        }
        out.push(token.clone());
        rest = tail;
    }
    out
}

fn sig_row(mut t: &ast::Ty) -> Vec<String> {
    while let ast::Ty::Forall(_, body) = t {
        t = body;
    }
    match t {
        ast::Ty::Fun(_, ast::Row::Cons(ls, _), _) => ls.iter().map(|l| l.name.clone()).collect(),
        _ => vec![],
    }
}

#[must_use]
pub fn wrap_forall(params: &[Sym], body: Type) -> Type {
    let mut out = body;
    for p in params.iter().rev() {
        out = Type::Forall(*p, Box::new(out));
    }
    out
}

// Lower a data-field row, given the current declaration's `Row`-kinded
// parameters. A label whose name is one of those parameters is not a concrete
// effect but the row variable itself, so it moves to the tail: both `! {e}` and
// `! {IO | e}` yield a row ending in `Var(e)`. Concrete labels stay in the
// prefix, their args lowered with the same row-parameter awareness.
#[must_use]
pub fn data_row_rp(row: &ast::Row, rp: &BTreeSet<Sym>) -> EffRow {
    Stack::new().enter(|stk| data_row(stk, row, rp)).finish()
}

async fn data_row(stk: &mut Stk, row: &ast::Row, rp: &BTreeSet<Sym>) -> EffRow {
    let ast::Row::Cons(ls, tl) = row else {
        return EffRow::Empty;
    };
    let mut base = tl
        .as_ref()
        .map_or(EffRow::Empty, |v| EffRow::Var(Sym::from(v)));
    let mut concrete = Vec::new();
    for l in ls {
        let name = Sym::from(&l.name);
        if rp.contains(&name) {
            // A row parameter mentioned bare acts as the row tail.
            if base == EffRow::Empty {
                base = EffRow::Var(name);
            }
        } else {
            concrete.push(Label {
                name,
                args: data_all(stk, &l.args, rp).await,
            });
        }
    }
    EffRow::canonical(concrete, base)
}
