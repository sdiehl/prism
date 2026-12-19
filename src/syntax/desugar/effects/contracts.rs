// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

//! Keep scoped callback obligations attached to lexical bindings until
//! application. A partial application shifts the next domain to check.

use std::collections::{BTreeMap, BTreeSet};

use super::escape::token_escapes;
use super::pat_vars;
use crate::error::{ErrKind, TypeError};
use crate::syntax::ast::{Core, Decl, Expr, HandlerArm, Param, Program, Ty, S};
use prism_common::worklist::{Descend, Stack, Stk};

pub(super) fn noescape_domains(p: &Param<Core>) -> Vec<usize> {
    let Some(Ty::Fun(doms, _, _)) = &p.ty else {
        return Vec::new();
    };
    doms.iter()
        .enumerate()
        .filter(|(_, d)| matches!(d, Ty::Coeffect(_, row) if row.is_noescape_only()))
        .map(|(j, _)| j)
        .collect()
}

#[derive(Clone)]
pub(super) enum Binding<'a> {
    Known(&'a Decl<Core>, usize),
    Local(Vec<usize>),
}

pub(super) type Locals<'a> = BTreeMap<String, Binding<'a>>;

fn bind_params(scope: &mut Locals<'_>, params: &[Param<Core>]) {
    for p in params {
        scope.insert(p.name.clone(), Binding::Local(noescape_domains(p)));
    }
}

// Both the call checker and the token analysis must shadow helper
// bindings at the same handler boundaries.
pub(super) fn clause<'a>(
    arm: &'a HandlerArm<Core>,
    mut bind: impl FnMut(&'a str),
) -> &'a S<Expr<Core>> {
    match arm {
        HandlerArm::Return(x, body) => {
            bind(x);
            body
        }
        HandlerArm::Op(_, ps, k, body) => {
            for name in ps.iter().chain([k]) {
                bind(name);
            }
            body
        }
        HandlerArm::Finally(body) => body,
        HandlerArm::Sugar(_) => unreachable!("handler sugar eliminated before checking contracts"),
    }
}

struct Contracts<'a> {
    fns: BTreeMap<&'a str, &'a Decl<Core>>,
    ctors: BTreeSet<String>,
}

pub(in crate::syntax::desugar) fn check_noescape_contracts(
    prog: &Program<Core>,
) -> Result<(), TypeError> {
    if !prog
        .fns
        .iter()
        .flat_map(|d| &d.params)
        .any(|p| !noescape_domains(p).is_empty())
    {
        return Ok(());
    }
    let contracts = Contracts {
        fns: prog.fns.iter().map(|d| (d.name.as_str(), d)).collect(),
        ctors: prog
            .types
            .iter()
            .flat_map(|t| t.ctors.iter().map(|c| c.name.clone()))
            .collect(),
    };
    for d in &prog.fns {
        let mut locals = Locals::new();
        bind_params(&mut locals, &d.params);
        Stack::new()
            .enter(|stk| contracts.check(stk, &d.body, &locals))
            .finish()?;
    }
    Ok(())
}

impl<'a> Contracts<'a> {
    // Only a lexical alias or another application may receive a function
    // with outstanding scoped domains. Erasing it to an ordinary value
    // would let an unchecked callback cross the boundary.
    async fn check(
        &self,
        stk: &mut Stk,
        e: &S<Expr<Core>>,
        locals: &Locals<'a>,
    ) -> Result<Binding<'a>, TypeError> {
        let binding = self.value_in(stk, e, locals).await?;
        if let Binding::Known(d, supplied) = binding {
            if d.params[supplied..]
                .iter()
                .any(|p| !noescape_domains(p).is_empty())
            {
                return Err(ErrKind::NoescapeUncheckable {
                    callee: d.name.clone(),
                    reason: if supplied == 0 {
                        "passing the function as an unrestricted value loses the callback contract"
                    } else {
                        "this partial application still needs a checked callback"
                    }.into(),
                }
                .at(e.span)
                .with_help("Keep the function in a local alias and supply the callback before returning or passing the result."));
            }
        }
        Ok(binding)
    }

    fn var(&self, name: &str, locals: &Locals<'a>) -> Binding<'a> {
        if let Some(binding) = locals.get(name) {
            return binding.clone();
        }
        self.fns
            .get(name)
            .map_or_else(|| Binding::Local(Vec::new()), |d| Binding::Known(d, 0))
    }

    // A variable is answered in place; every other form gets its own heap
    // frame, so expression depth costs no native stack.
    async fn value_in(
        &self,
        stk: &mut Stk,
        e: &S<Expr<Core>>,
        locals: &Locals<'a>,
    ) -> Result<Binding<'a>, TypeError> {
        if let Expr::Var(name) = &e.node {
            return Ok(self.var(name, locals));
        }
        stk.descend(|stk| self.value(stk, e, locals)).await
    }

    async fn value(
        &self,
        stk: &mut Stk,
        e: &S<Expr<Core>>,
        locals: &Locals<'a>,
    ) -> Result<Binding<'a>, TypeError> {
        match &e.node {
            Expr::Var(name) => return Ok(self.var(name, locals)),
            Expr::Ann(inner, _) | Expr::Inst(inner, _) => {
                return self.value_in(stk, inner, locals).await;
            }
            Expr::Let(name, value, body) => {
                let binding = self.value_in(stk, value, locals).await?;
                // Ordinary lets which shadow no callable need no environment entry.
                if matches!(&binding, Binding::Local(domains) if domains.is_empty())
                    && !self.fns.contains_key(name.as_str())
                    && !locals.contains_key(name)
                {
                    return self.value_in(stk, body, locals).await;
                }
                let mut inner = locals.clone();
                inner.insert(name.clone(), binding);
                return self.value_in(stk, body, &inner).await;
            }
            Expr::Lam(params, body) => {
                let mut inner = locals.clone();
                bind_params(&mut inner, params);
                self.check(stk, body, &inner).await?;
            }
            Expr::Call(head, args) => return self.apply(stk, head, args, locals).await,
            Expr::Pipe(arg, head) => {
                return self
                    .apply(stk, head, std::slice::from_ref(arg), locals)
                    .await;
            }
            Expr::Match(scrutinee, arms) => {
                self.check(stk, scrutinee, locals).await?;
                for arm in arms {
                    let mut inner = locals.clone();
                    let mut names = BTreeSet::new();
                    pat_vars(&arm.pat, &mut names);
                    for name in names {
                        inner.insert(name, Binding::Local(Vec::new()));
                    }
                    if let Some(guard) = &arm.guard {
                        self.check(stk, guard, &inner).await?;
                    }
                    self.check(stk, &arm.body, &inner).await?;
                }
            }
            Expr::Handle(body, arms, _) => {
                self.check(stk, body, locals).await?;
                for arm in arms {
                    let mut inner = locals.clone();
                    let clause = clause(arm, |name| {
                        inner.insert(name.to_owned(), Binding::Local(Vec::new()));
                    });
                    self.check(stk, clause, &inner).await?;
                }
            }
            _ => {
                let mut children = Vec::new();
                e.node.each_child(&mut |child| children.push(child));
                for child in children {
                    self.check(stk, child, locals).await?;
                }
            }
        }
        Ok(Binding::Local(Vec::new()))
    }

    async fn apply(
        &self,
        stk: &mut Stk,
        head: &S<Expr<Core>>,
        args: &[S<Expr<Core>>],
        locals: &Locals<'a>,
    ) -> Result<Binding<'a>, TypeError> {
        let callee = self.value_in(stk, head, locals).await?;
        for (i, arg) in args.iter().enumerate() {
            let actual = self.check(stk, arg, locals).await?;
            if let Binding::Known(d, offset) = callee {
                if let Some(p) = d.params.get(offset + i) {
                    for domain in noescape_domains(p) {
                        self.callback(arg, &actual, domain, &d.name, locals)?;
                    }
                }
            }
        }
        if let Binding::Known(d, offset) = callee {
            let supplied = offset + args.len();
            if supplied < d.params.len() {
                return Ok(Binding::Known(d, supplied));
            }
        }
        Ok(Binding::Local(Vec::new()))
    }

    fn callback(
        &self,
        arg: &S<Expr<Core>>,
        actual: &Binding<'a>,
        domain: usize,
        callee: &str,
        locals: &Locals<'a>,
    ) -> Result<(), TypeError> {
        let uncheckable = || {
            ErrKind::NoescapeUncheckable {
                callee: callee.to_owned(),
                reason: "the callback body is unavailable and its type does not preserve this contract".into(),
            }
            .at(arg.span)
            .with_help("Pass a lambda, a known function or partial application, or a parameter with the same `@ noescape` domain.")
        };
        let (params, body, offset, mut inner) = match (&arg.node, actual) {
            (Expr::Lam(params, body), _) => (params, body.as_ref(), 0, locals.clone()),
            (_, Binding::Known(d, offset)) => (&d.params, &d.body, *offset, Locals::new()),
            (_, Binding::Local(domains)) if domains.contains(&domain) => return Ok(()),
            _ => return Err(uncheckable()),
        };
        bind_params(&mut inner, params);
        let token = &params.get(offset + domain).ok_or_else(uncheckable)?.name;
        if let Some(mut escape) = token_escapes(body, token, &self.ctors, &self.fns, &inner) {
            let (reason, help) = escape.cause.advice();
            if escape.steps.first() != Some(token) {
                escape.steps.insert(0, token.clone());
            }
            return Err(ErrKind::NoescapeTokenEscapes {
                token: token.clone(),
                callee: callee.to_owned(),
                reason: reason.into(),
            }
            .at(escape.span)
            .label(arg.span, format!("callback receiving scoped `{token}`"))
            .note(escape.steps.join(" → "))
            .with_help(help));
        }
        Ok(())
    }
}
