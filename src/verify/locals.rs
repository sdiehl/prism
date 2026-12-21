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
    resolve_decls(program, false)
}

pub(super) fn contract_callers(program: &Program) -> ProofProgram {
    resolve_decls(program, true)
}

fn resolve_decls(program: &Program, all: bool) -> ProofProgram {
    let globals: BTreeSet<_> = program.fns.iter().map(|d| d.name.as_str()).collect();
    let mut resolved = program.clone();
    let mut local_calls = BTreeMap::new();
    let methods = resolved
        .instances
        .iter_mut()
        .flat_map(|inst| &mut inst.methods);
    for (index, d) in resolved.fns.iter_mut().chain(methods).enumerate() {
        if !all && d.total == Total::No {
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
        let mut pending = vec![Visit::Expr(expr)];
        while let Some(task) = pending.pop() {
            let expr = match task {
                Visit::Expr(expr) => expr,
                Visit::Bind(name, body) => {
                    pending.push(Visit::Restore(vec![self.bind(name)]));
                    pending.push(Visit::Expr(body));
                    continue;
                }
                Visit::Arm(pat, guard, body) => {
                    let mut saved = BTreeMap::new();
                    self.pattern(pat, &mut saved);
                    pending.push(Visit::Restore(saved.into_iter().collect()));
                    pending.push(Visit::Expr(body));
                    pending.extend(guard.map(Visit::Expr));
                    continue;
                }
                Visit::Restore(saved) => {
                    for binding in saved {
                        self.restore(binding);
                    }
                    continue;
                }
            };
            let start = pending.len();
            match &mut expr.node {
                Expr::Call(callee, args) => {
                    if let Expr::Var(name) = &callee.node {
                        let name = Sym::new(name);
                        if self.active.contains_key(&name) {
                            self.local_call.get_or_insert(name);
                        }
                    }
                    pending.push(Visit::Expr(callee));
                    pending.extend(args.iter_mut().map(Visit::Expr));
                }
                Expr::Var(name) => {
                    if let Some(id) = self.active.get(&Sym::new(name)) {
                        *name = id.to_string();
                    }
                }
                Expr::Let(name, rhs, body) => {
                    pending.push(Visit::Expr(rhs));
                    pending.push(Visit::Bind(name, body));
                }
                Expr::Match(scrutinee, arms) => {
                    pending.push(Visit::Expr(scrutinee));
                    pending.extend(arms.iter_mut().map(|arm| {
                        Visit::Arm(&mut arm.pat.node, arm.guard.as_mut(), &mut arm.body)
                    }));
                }
                // Unsupported binding forms are rejected by both proof engines.
                Expr::Sugar(_) | Expr::Handle(..) | Expr::Lam(..) => {}
                other => other.each_child_mut(&mut |child| pending.push(Visit::Expr(child))),
            }
            pending[start..].reverse();
        }
    }

    fn pattern(&mut self, pat: &mut Pattern, saved: &mut BTreeMap<Sym, Option<Sym>>) {
        let mut pending = vec![pat];
        while let Some(pat) = pending.pop() {
            let start = pending.len();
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
                    pending.extend(fields.iter_mut().map(|field| &mut field.node));
                }
                Pattern::Record(_, fields, _) => {
                    pending.extend(fields.iter_mut().map(|(_, field)| &mut field.node));
                }
                Pattern::Wild
                | Pattern::Int(_)
                | Pattern::Float(_)
                | Pattern::Char(_)
                | Pattern::Bool(_) => {}
            }
            pending[start..].reverse();
        }
    }
}

// One step of the renaming walk. A scope opens when its binder is reached and
// closes after everything scheduled above its `Restore`.
enum Visit<'a> {
    Expr(&'a mut S<Expr>),
    Bind(&'a mut String, &'a mut S<Expr>),
    Arm(&'a mut Pattern, Option<&'a mut S<Expr>>, &'a mut S<Expr>),
    Restore(Vec<Saved>),
}
