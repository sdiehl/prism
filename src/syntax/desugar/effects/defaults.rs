//! Resolve arguments in source order. Each successful slot is rewritten
//! before checking the next one, preserving diagnostic and fresh-name order.
use marginalia::Span;
use std::collections::BTreeSet;

use super::Vars;
use crate::error::{suggest, ErrKind, TypeError};
use crate::syntax::ast::{Core, Expr, Sugar, S};
use crate::syntax::desugar::{call, evar, FnSig};

pub(super) struct Arguments<'a> {
    name: &'a str,
    fspan: Span,
    span: Span,
    scope: Vars,
    sig: FnSig,
    args: std::vec::IntoIter<&'a S<Expr>>,
    slots: Vec<Option<S<Expr<Core>>>>,
    current: Option<Slot>,
    next: usize,
    named: bool,
}

enum Slot {
    Supplied(usize),
    Default(usize),
}

pub(super) enum Input<'a> {
    Explicit(&'a S<Expr>, Vars),
    Default(S<Expr>),
}

impl<'a> Arguments<'a> {
    pub(super) fn new(
        name: &'a str,
        fspan: Span,
        span: Span,
        scope: Vars,
        mut sig: FnSig,
        args: Vec<&'a S<Expr>>,
    ) -> Self {
        let named = args
            .iter()
            .any(|a| matches!(a.node, Expr::Sugar(Sugar::Assign(..))));
        // Incomplete positional calls without defaults remain partial.
        if !named && args.len() < sig.len() && sig[args.len()..].iter().any(|(_, d)| d.is_none()) {
            sig.truncate(args.len());
        }
        Self {
            name,
            fspan,
            span,
            scope,
            slots: vec![None; sig.len()],
            sig,
            args: args.into_iter(),
            current: None,
            next: 0,
            named: false,
        }
    }

    pub(super) fn advance(
        &mut self,
        results: &mut Vec<S<Expr<Core>>>,
        active: &mut BTreeSet<(&'a str, usize)>,
    ) -> Result<Option<Input<'a>>, TypeError> {
        if let Some(slot) = self.current.take() {
            let i = match slot {
                Slot::Supplied(i) => i,
                Slot::Default(i) => {
                    active.remove(&(self.name, i));
                    i
                }
            };
            self.slots[i] = Some(results.pop().expect("rewritten argument"));
        }
        if let Some(arg) = self.args.next() {
            let (index, expr) = if let Expr::Sugar(Sugar::Assign(k, v)) = &arg.node {
                self.named = true;
                let Some(index) = self.sig.iter().position(|(n, _)| n == k) else {
                    return Err(ErrKind::NoParameter {
                        fn_name: self.name.to_string(),
                        param: k.clone(),
                    }
                    .at(arg.span)
                    .maybe_help(suggest::suggestion(
                        k,
                        self.sig.iter().map(|(n, _)| n.as_str()),
                    )));
                };
                if self.slots[index].is_some() {
                    return Err(ErrKind::ArgGivenTwice {
                        param: k.clone(),
                        fn_name: self.name.to_string(),
                    }
                    .at(arg.span));
                }
                (index, v.as_ref())
            } else {
                if self.named {
                    return Err(ErrKind::PositionalAfterNamed {
                        fn_name: self.name.to_string(),
                    }
                    .at(arg.span));
                }
                if self.next >= self.sig.len() {
                    return Err(ErrKind::TooManyArgs {
                        fn_name: self.name.to_string(),
                        takes: self.sig.len(),
                    }
                    .at(arg.span));
                }
                self.next += 1;
                (self.next - 1, arg)
            };
            self.current = Some(Slot::Supplied(index));
            return Ok(Some(Input::Explicit(expr, self.scope.clone())));
        }
        while self.next < self.sig.len() {
            let i = self.next;
            self.next += 1;
            if self.slots[i].is_none() {
                let (param, default) = &mut self.sig[i];
                let Some(d) = default.take() else {
                    return Err(ErrKind::MissingArgument {
                        fn_name: self.name.to_string(),
                        param: param.clone(),
                    }
                    .at(self.span));
                };
                // A default always runs in an empty lexical scope. Re-entering
                // the same default before it finishes cannot make progress.
                if !active.insert((self.name, i)) {
                    return Err(ErrKind::CyclicDefault {
                        fn_name: self.name.to_owned(),
                        param: param.clone(),
                    }
                    .at(self.span));
                }
                self.current = Some(Slot::Default(i));
                return Ok(Some(Input::Default(d)));
            }
        }
        Ok(None)
    }

    pub(super) fn finish(self) -> S<Expr<Core>> {
        call(
            evar(self.name, self.fspan),
            self.slots
                .into_iter()
                .map(|s| s.expect("filled slot"))
                .collect(),
            self.span,
        )
    }
}
