//! Resolve lexical binders in the first-order proof fragment. Verification
//! runs before elaboration, so it cannot use the optimizer's Core tree.
//! Keep the source AST intact, including the original diagnostic spans.

use std::collections::{BTreeMap, BTreeSet};

use crate::names::LocalIds;
use crate::sym::Sym;
use crate::syntax::ast::{Expr, Pattern, Program, Total, S};

/// Only the normalized view may enter descent and call-graph analysis.
pub(super) struct ProofProgram {
    pub(super) program: Program,
    local_calls: BTreeMap<usize, Sym>,
}

impl ProofProgram {
    /// Retain the source spelling when an indirect call blocks certification.
    pub(super) fn indirect_call(&self, index: usize) -> Option<String> {
        self.local_calls
            .get(&index)
            .map(|name| format!("higher-order call to local `{name}` has no termination proof"))
    }
}

pub(super) fn resolve(program: &Program) -> ProofProgram {
    let globals: BTreeSet<_> = program.fns.iter().map(|d| d.name.as_str()).collect();
    let mut resolved = program.clone();
    let mut local_calls = BTreeMap::new();
    for (index, d) in resolved.fns.iter_mut().enumerate() {
        if d.total == Total::No {
            continue;
        }
        let mut locals = Locals {
            globals: &globals,
            ids: LocalIds::default(),
            active: BTreeMap::new(),
            local_call: None,
        };
        for param in &mut d.params {
            locals.bind(&mut param.name);
        }
        for expr in d.requires.iter_mut().chain(&mut d.decreases) {
            locals.expr(expr);
        }
        locals.local_call = None;
        locals.expr(&mut d.body);
        if let Some(name) = locals.local_call {
            local_calls.insert(index, name);
        }
        for (result, expr) in &mut d.ensures {
            let saved = locals.bind(result);
            locals.expr(expr);
            locals.restore(saved);
        }
    }
    ProofProgram {
        program: resolved,
        local_calls,
    }
}

type Saved = (Sym, Option<Sym>);

struct Locals<'a> {
    globals: &'a BTreeSet<&'a str>,
    ids: LocalIds,
    local_call: Option<Sym>,
    active: BTreeMap<Sym, Sym>,
}

impl Locals<'_> {
    fn bind(&mut self, name: &mut String) -> Saved {
        let original = Sym::new(name);
        let identity = if self.ids.reserve(original) && !self.globals.contains(name.as_str()) {
            original
        } else {
            let fresh = self.ids.fresh();
            *name = fresh.to_string();
            fresh
        };
        (original, self.active.insert(original, identity))
    }

    fn restore(&mut self, (name, previous): Saved) {
        if let Some(outer) = previous {
            self.active.insert(name, outer);
        } else {
            self.active.remove(&name);
        }
    }

    fn expr(&mut self, expr: &mut S<Expr>) {
        match &mut expr.node {
            Expr::Call(callee, args) => {
                if let Expr::Var(name) = &callee.node {
                    let name = Sym::new(name);
                    if self.active.contains_key(&name) {
                        self.local_call.get_or_insert(name);
                    }
                }
                self.expr(callee);
                for argument in args {
                    self.expr(argument);
                }
            }
            Expr::Var(name) => {
                if let Some(id) = self.active.get(&Sym::new(name)) {
                    *name = id.to_string();
                }
            }
            Expr::Let(name, rhs, body) => {
                self.expr(rhs);
                let saved = self.bind(name);
                self.expr(body);
                self.restore(saved);
            }
            Expr::Match(scrutinee, arms) => {
                self.expr(scrutinee);
                for arm in arms {
                    let mut saved = BTreeMap::new();
                    self.pattern(&mut arm.pat.node, &mut saved);
                    if let Some(guard) = &mut arm.guard {
                        self.expr(guard);
                    }
                    self.expr(&mut arm.body);
                    for binding in saved {
                        self.restore(binding);
                    }
                }
            }
            // Unsupported binding forms are rejected by both proof engines.
            Expr::Sugar(_) | Expr::Handle(..) | Expr::Lam(..) => {}
            _ => expr.node.each_child_mut(&mut |child| self.expr(child)),
        }
    }

    fn pattern(&mut self, pat: &mut Pattern, saved: &mut BTreeMap<Sym, Option<Sym>>) {
        match pat {
            Pattern::Var(name) => {
                // Alternatives share a single set of arm binders.
                let key = Sym::new(name);
                if saved.contains_key(&key) {
                    *name = self.active[&key].to_string();
                } else {
                    let (name, previous) = self.bind(name);
                    saved.insert(name, previous);
                }
            }
            Pattern::Ctor(_, fields) | Pattern::Tuple(fields) | Pattern::Or(fields) => {
                for field in fields {
                    self.pattern(&mut field.node, saved);
                }
            }
            Pattern::Record(_, fields, _) => {
                for (_, field) in fields {
                    self.pattern(&mut field.node, saved);
                }
            }
            Pattern::Wild
            | Pattern::Int(_)
            | Pattern::Float(_)
            | Pattern::Char(_)
            | Pattern::Bool(_) => {}
        }
    }
}
