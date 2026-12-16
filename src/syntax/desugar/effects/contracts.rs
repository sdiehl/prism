//! Keep scoped callback obligations attached to lexical bindings until
//! application. A partial application shifts the next domain to check.

use std::collections::{BTreeMap, BTreeSet};

use super::escape::token_escapes;
use super::pat_vars;
use crate::error::{ErrKind, TypeError};
use crate::syntax::ast::{Core, Decl, Expr, HandlerArm, Param, Program, Ty, S};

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
        contracts.check(&d.body, &locals)?;
    }
    Ok(())
}

impl<'a> Contracts<'a> {
    // Only a lexical alias or another application may receive a function
    // with outstanding scoped domains. Erasing it to an ordinary value
    // would let an unchecked callback cross the boundary.
    fn check(&self, e: &S<Expr<Core>>, locals: &Locals<'a>) -> Result<Binding<'a>, TypeError> {
        let binding = self.value(e, locals)?;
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

    fn value(&self, e: &S<Expr<Core>>, locals: &Locals<'a>) -> Result<Binding<'a>, TypeError> {
        match &e.node {
            Expr::Var(name) => {
                if let Some(binding) = locals.get(name) {
                    return Ok(binding.clone());
                }
                if let Some(d) = self.fns.get(name.as_str()) {
                    return Ok(Binding::Known(d, 0));
                }
            }
            Expr::Ann(inner, _) | Expr::Inst(inner, _) => return self.value(inner, locals),
            Expr::Let(name, value, body) => {
                let binding = self.value(value, locals)?;
                // Ordinary lets which shadow no callable need no environment entry.
                if matches!(&binding, Binding::Local(domains) if domains.is_empty())
                    && !self.fns.contains_key(name.as_str())
                    && !locals.contains_key(name)
                {
                    return self.value(body, locals);
                }
                let mut inner = locals.clone();
                inner.insert(name.clone(), binding);
                return self.value(body, &inner);
            }
            Expr::Lam(params, body) => {
                let mut inner = locals.clone();
                bind_params(&mut inner, params);
                self.check(body, &inner)?;
            }
            Expr::Call(head, args) => return self.apply(head, args, locals),
            Expr::Pipe(arg, head) => return self.apply(head, std::slice::from_ref(arg), locals),
            Expr::Match(scrutinee, arms) => {
                self.check(scrutinee, locals)?;
                for arm in arms {
                    let mut inner = locals.clone();
                    let mut names = BTreeSet::new();
                    pat_vars(&arm.pat, &mut names);
                    for name in names {
                        inner.insert(name, Binding::Local(Vec::new()));
                    }
                    if let Some(guard) = &arm.guard {
                        self.check(guard, &inner)?;
                    }
                    self.check(&arm.body, &inner)?;
                }
            }
            Expr::Handle(body, arms, _) => {
                self.check(body, locals)?;
                for arm in arms {
                    let mut inner = locals.clone();
                    let clause = clause(arm, |name| {
                        inner.insert(name.to_owned(), Binding::Local(Vec::new()));
                    });
                    self.check(clause, &inner)?;
                }
            }
            _ => {
                let mut out = Ok(());
                e.node.each_child(&mut |child| {
                    if out.is_ok() {
                        out = self.check(child, locals).map(|_| ());
                    }
                });
                out?;
            }
        }
        Ok(Binding::Local(Vec::new()))
    }

    fn apply(
        &self,
        head: &S<Expr<Core>>,
        args: &[S<Expr<Core>>],
        locals: &Locals<'a>,
    ) -> Result<Binding<'a>, TypeError> {
        let callee = self.value(head, locals)?;
        for (i, arg) in args.iter().enumerate() {
            let actual = self.check(arg, locals)?;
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
