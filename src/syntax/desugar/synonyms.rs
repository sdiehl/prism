// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

//! Type synonym expansion.

use std::collections::BTreeMap;
use std::mem;

use marginalia::Span;

use crate::error::{ErrKind, TypeError};
use crate::syntax::ast::{Decl, Program, Ty};
use prism_common::worklist::{Descend, Stack, Stk};

// Type synonyms are purely syntactic: each names a parameterized type and is
// expanded (with its arguments substituted for its parameters) here, before
// checking, so the typechecker only ever sees the underlying types. Bodies are
// resolved transitively first, with a cycle check, then every type position in
// the program is rewritten against the resolved table.
type SynMap = BTreeMap<String, (Vec<String>, Ty, Span)>;

pub(super) fn expand_synonyms(prog: &mut Program) -> Result<(), TypeError> {
    if prog.synonyms.is_empty() {
        return Ok(());
    }
    let mut map = SynMap::new();
    let names: Vec<String> = prog.synonyms.iter().map(|s| s.name.clone()).collect();
    for n in &names {
        let mut path = Vec::new();
        Stack::new()
            .enter(|stk| resolve_synonym(stk, n, prog, &mut map, &mut path))
            .finish()?;
    }
    for d in &mut prog.fns {
        apply_syn_decl(d, &map)?;
    }
    for c in &mut prog.classes {
        for m in &mut c.methods {
            apply_syn(&mut m.ty, &map)?;
        }
    }
    for i in &mut prog.instances {
        apply_syn(&mut i.head, &map)?;
        for c in &mut i.context {
            apply_syn(&mut c.ty, &map)?;
        }
        for m in &mut i.methods {
            apply_syn_decl(m, &map)?;
        }
    }
    for ty in &mut prog.types {
        for c in &mut ty.ctors {
            for a in &mut c.args {
                apply_syn(a, &map)?;
            }
            if let Some(fs) = &mut c.fields {
                for (_, ft) in fs {
                    apply_syn(ft, &map)?;
                }
            }
        }
    }
    for e in &mut prog.effects {
        for op in &mut e.ops {
            for p in &mut op.params {
                apply_syn(p, &map)?;
            }
            apply_syn(&mut op.ret, &map)?;
        }
    }
    Ok(())
}

// Resolve one synonym's body to a fully expanded type, recursing through nested
// synonyms and detecting cycles along `path`.
async fn resolve_synonym(
    stk: &mut Stk,
    name: &str,
    prog: &Program,
    map: &mut SynMap,
    path: &mut Vec<String>,
) -> Result<(Vec<String>, Ty), TypeError> {
    if let Some((ps, t, _)) = map.get(name) {
        return Ok((ps.clone(), t.clone()));
    }
    let s = prog
        .synonyms
        .iter()
        .find(|s| s.name == name)
        .ok_or_else(|| ErrKind::UnknownSynonym { name: name.into() }.at(Span::empty(0)))?;
    if path.iter().any(|p| p == name) {
        return Err(ErrKind::DefCycle {
            kind: "type synonym".into(),
            path: format!("{} -> {name}", path.join(" -> ")),
        }
        .at(s.span));
    }
    path.push(name.into());
    let mut body = s.ty.clone();
    stk.descend(|stk| expand_syn_ty(stk, &mut body, prog, map, path))
        .await?;
    path.pop();
    map.insert(name.into(), (s.params.clone(), body.clone(), s.span));
    Ok((s.params.clone(), body))
}

// A type with no children and no synonym head has nothing to expand.
fn settled(t: &Ty, is_synonym: impl Fn(&str) -> bool) -> bool {
    match t {
        Ty::Con(name, args) => args.is_empty() && !is_synonym(name),
        Ty::App(..)
        | Ty::Forall(..)
        | Ty::Fun(..)
        | Ty::Tuple(_)
        | Ty::UnboxedTuple(_)
        | Ty::UnboxedRecord(_)
        | Ty::Shape(_)
        | Ty::RowLit(_)
        | Ty::Coeffect(..) => false,
        Ty::Int
        | Ty::I64
        | Ty::U64
        | Ty::Bool
        | Ty::Unit
        | Ty::Float
        | Ty::Char
        | Ty::Str
        | Ty::Var(_)
        | Ty::State(_)
        | Ty::Nat(_) => true,
    }
}

// Expand synonyms inside `t` during table construction (may resolve as-yet
// unseen synonyms via `resolve_synonym`). Each nested type gets a heap frame,
// so neither type depth nor a long synonym chain costs native stack.
async fn expand_syn_ty(
    stk: &mut Stk,
    t: &mut Ty,
    prog: &Program,
    map: &mut SynMap,
    path: &mut Vec<String>,
) -> Result<(), TypeError> {
    let is_synonym = |name: &str| prog.synonyms.iter().any(|s| s.name == name);
    // Only `Con` is node-specific (its head may name a synonym to expand); every
    // other variant just recurses into its children, so route the whole rest
    // through the structural spine and stay total as `Ty` grows.
    let mut children = Vec::new();
    t.each_child_mut(&mut |c| children.push(c));
    for c in children {
        if !settled(c, is_synonym) {
            stk.descend(|stk| expand_syn_ty(stk, c, prog, map, path))
                .await?;
        }
    }
    if let Ty::Con(name, args) = t {
        if is_synonym(name) {
            let (params, body) = resolve_synonym(stk, name, prog, map, path).await?;
            check_arity(name, params.len(), args.len(), prog)?;
            let sub = params.into_iter().zip(args.iter().cloned()).collect();
            *t = subst_ty(&body, &sub);
        }
    }
    Ok(())
}

// Rewrite `t` against the completed synonym table.
fn apply_syn(t: &mut Ty, map: &SynMap) -> Result<(), TypeError> {
    if settled(t, |name| map.contains_key(name)) {
        return Ok(());
    }
    Stack::new().enter(|stk| apply_syn_in(stk, t, map)).finish()
}

async fn apply_syn_in(stk: &mut Stk, t: &mut Ty, map: &SynMap) -> Result<(), TypeError> {
    // As in `expand_syn_ty`, only `Con` is node-specific; the rest recurse through
    // the structural spine so a new `Ty` variant cannot be silently skipped.
    let mut children = Vec::new();
    t.each_child_mut(&mut |c| children.push(c));
    for c in children {
        if !settled(c, |name| map.contains_key(name)) {
            stk.descend(|stk| apply_syn_in(stk, c, map)).await?;
        }
    }
    if let Ty::Con(name, args) = t {
        if let Some((params, body, span)) = map.get(name) {
            if params.len() != args.len() {
                return Err(ErrKind::SynonymArity {
                    name: name.clone(),
                    want: params.len(),
                    got: args.len(),
                }
                .at(*span));
            }
            let sub = params.iter().cloned().zip(args.iter().cloned()).collect();
            *t = subst_ty(body, &sub);
        }
    }
    Ok(())
}

fn apply_syn_decl(d: &mut Decl, map: &SynMap) -> Result<(), TypeError> {
    for p in &mut d.params {
        if let Some(t) = &mut p.ty {
            apply_syn(t, map)?;
        }
    }
    if let Some(t) = &mut d.ret {
        apply_syn(t, map)?;
    }
    for c in &mut d.constraints {
        apply_syn(&mut c.ty, map)?;
    }
    Ok(())
}

fn check_arity(name: &str, want: usize, got: usize, prog: &Program) -> Result<(), TypeError> {
    if want == got {
        return Ok(());
    }
    let span = prog
        .synonyms
        .iter()
        .find(|s| s.name == name)
        .map_or_else(|| Span::empty(0), |s| s.span);
    Err(ErrKind::SynonymArity {
        name: name.into(),
        want,
        got,
    }
    .at(span))
}

// Substitute synonym parameters with their arguments in an expanded body. Shared
// with `deriving (Plate)`, which instantiates a carrier type's field types the
// same way before walking them.
pub(super) fn subst_ty(t: &Ty, sub: &BTreeMap<String, Ty>) -> Ty {
    let mut out = t.clone();
    // What a binder leaves of the substitution, for the types under it.
    let mut shadowed: Vec<BTreeMap<String, Ty>> = Vec::new();
    let mut pending = vec![(&mut out, None)];
    while let Some((t, mut scope)) = pending.pop() {
        let sub = scope.map_or(sub, |at: usize| &shadowed[at]);
        // How many leading arguments came from the substitution itself, and so
        // are not substituted again.
        let spliced = match &mut *t {
            Ty::Var(n) => {
                if let Some(to) = sub.get(n.as_str()) {
                    *t = to.clone();
                }
                continue;
            }
            // A higher-kinded application `f(a)`: the head may itself be a
            // synonym parameter, so substitute it, distributing over the head's
            // arg list when the argument is another application/constructor.
            Ty::App(n, args) => match sub.get(n.as_str()) {
                Some(Ty::Var(h)) => {
                    n.clone_from(h);
                    0
                }
                Some(Ty::Con(h, hargs)) => {
                    let args = hargs.iter().cloned().chain(mem::take(args)).collect();
                    *t = Ty::Con(h.clone(), args);
                    hargs.len()
                }
                Some(Ty::App(h, hargs)) => {
                    n.clone_from(h);
                    args.splice(0..0, hargs.iter().cloned());
                    hargs.len()
                }
                _ => 0,
            },
            Ty::Forall(vs, _) => {
                if vs.iter().any(|v| sub.contains_key(v)) {
                    let mut inner = sub.clone();
                    for v in vs.iter() {
                        inner.remove(v);
                    }
                    scope = Some(shadowed.len());
                    shadowed.push(inner);
                }
                0
            }
            // Con / Tuple / Fun / RowLit / leaves: no node-specific rewrite.
            _ => 0,
        };
        // Every child, row-label argument types included, through the spine.
        let start = pending.len();
        t.each_child_mut(&mut |c| pending.push((c, scope)));
        pending.drain(start..start + spliced);
    }
    out
}
