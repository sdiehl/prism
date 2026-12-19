//! Call-graph dependency analysis over `prog.fns`: the strongly-connected
//! components that order type inference, and the self-recursion test that gates
//! the polymorphic-recursion hint.
//!
//! This is structural (who references whom), not an effect analysis: effect
//! rows are discovered by principal inference over the components this module
//! orders.

use prism_common::worklist::{Descend, Stack, Stk};
use std::collections::{BTreeMap, BTreeSet};
use std::iter;

use prism_common::scc::tarjan_scc;
use prism_syntax::ast::{Core, Decl, Expr, HandlerArm, Pattern, Program, S};

/// The strongly-connected components of `prog.fns`'s call graph, in dependency
/// order (every component a callee belongs to precedes the components that call
/// it).
///
/// Each component is a recursion group: a singleton for an acyclic definition
/// (with a self-edge for self-recursion), or several members for a mutually
/// recursive cluster. Checking a component only after its callees lets a
/// forward reference (notably one into a stdlib module merged after the
/// prelude) see a generalized type rather than a structure-free stub, and lets
/// a mutually recursive group be inferred against shared monomorphic variables.
///
/// Members within a component are returned in declaration order. References are
/// collected with lexical scope: a name bound by a parameter, lambda, `let`,
/// match pattern, or handler clause shadows the same-named top-level function, so
/// it is not a dependency. This affects principal inference as well as
/// performance: a spurious edge would merge a callee into its caller's component,
/// switching it from generalize-then-instantiate to monomorphic mutual recursion
/// and so changing the inferred (effect) type.
#[must_use]
pub fn dep_sccs(prog: &Program<Core>) -> Vec<Vec<usize>> {
    let names: BTreeMap<&str, usize> = prog
        .fns
        .iter()
        .enumerate()
        .map(|(i, d)| (d.name.as_str(), i))
        .collect();
    // Callee indices per function, deduped and in increasing order so the shared
    // Tarjan walks them deterministically. It returns the components callee-first.
    let deps: Vec<Vec<usize>> = prog
        .fns
        .iter()
        .map(|d| {
            let mut refs = BTreeSet::new();
            // Seed the in-scope names with this function's own parameters: a
            // reference that a parameter shadows resolves to the parameter, not
            // the same-named top-level function.
            let mut bound: Vec<&str> = d.params.iter().map(|p| p.name.as_str()).collect();
            collect_refs(&d.body, &names, &mut bound, &mut refs);
            refs.into_iter().collect()
        })
        .collect();
    tarjan_scc(&deps)
}

/// Whether a declaration's body refers to its own name: direct self-recursion,
/// i.e. a singleton strongly-connected component with a self-edge.
///
/// Used only to decide whether a body's type error warrants the
/// polymorphic-recursion remedy hint. A parameter that shadows the function's
/// own name is not a recursive call, so the parameters seed the in-scope names
/// here too.
#[must_use]
pub fn is_self_recursive(d: &Decl<Core>) -> bool {
    let names: BTreeMap<&str, usize> = iter::once((d.name.as_str(), 0)).collect();
    let mut refs = BTreeSet::new();
    let mut bound: Vec<&str> = d.params.iter().map(|p| p.name.as_str()).collect();
    collect_refs(&d.body, &names, &mut bound, &mut refs);
    !refs.is_empty()
}

// Every top-level function `e` references, by canonical name, respecting lexical
// scope: `bound` is the stack of names in scope at `e` (callers seed it with the
// enclosing function's parameters), and a reference to a bound name is skipped
// because it resolves to that local binding, not the same-named top-level
// function. Constructors, effect ops, and builtins are not in `names`, so they
// fall out regardless.
fn collect_refs<'a>(
    e: &'a S<Expr<Core>>,
    names: &BTreeMap<&str, usize>,
    bound: &mut Vec<&'a str>,
    out: &mut BTreeSet<usize>,
) {
    Stack::new()
        .enter(|stk| refs_step(stk, e, names, bound, out))
        .finish();
}
// Dependency collection borrows a worker-local stack.
#[allow(clippy::future_not_send)]
async fn refs_step<'a>(
    stk: &mut Stk,
    e: &'a S<Expr<Core>>,
    names: &BTreeMap<&str, usize>,
    bound: &mut Vec<&'a str>,
    out: &mut BTreeSet<usize>,
) {
    match &e.node {
        Expr::Var(n) => {
            if !bound.contains(&n.as_str()) {
                if let Some(&i) = names.get(n.as_str()) {
                    out.insert(i);
                }
            }
        }
        Expr::Int(_)
        | Expr::Float(_)
        | Expr::Char(_)
        | Expr::Bool(_)
        | Expr::Unit
        | Expr::Str(_)
        | Expr::Hole(_) => {}
        Expr::Bin(_, a, b) | Expr::Index(a, b) | Expr::Pipe(a, b) => {
            stk.descend(|stk| refs_step(stk, a, names, bound, out))
                .await;
            stk.descend(|stk| refs_step(stk, b, names, bound, out))
                .await;
        }
        Expr::If(c, t, e2) => {
            stk.descend(|stk| refs_step(stk, c, names, bound, out))
                .await;
            stk.descend(|stk| refs_step(stk, t, names, bound, out))
                .await;
            stk.descend(|stk| refs_step(stk, e2, names, bound, out))
                .await;
        }
        // Non-recursive `let`: the binder scopes over the body only, not its value.
        Expr::Let(name, v, b) => {
            stk.descend(|stk| refs_step(stk, v, names, bound, out))
                .await;
            bound.push(name.as_str());
            stk.descend(|stk| refs_step(stk, b, names, bound, out))
                .await;
            bound.pop();
        }
        Expr::Lam(params, b) => {
            let base = bound.len();
            bound.extend(params.iter().map(|p| p.name.as_str()));
            stk.descend(|stk| refs_step(stk, b, names, bound, out))
                .await;
            bound.truncate(base);
        }
        Expr::FieldAccess(b, _)
        | Expr::UnboxedField(b, _)
        | Expr::Inst(b, _)
        | Expr::Ann(b, _)
        | Expr::Mask(_, b)
        | Expr::Neg(b) => {
            stk.descend(|stk| refs_step(stk, b, names, bound, out))
                .await;
        }
        Expr::Call(f, args) => {
            stk.descend(|stk| refs_step(stk, f, names, bound, out))
                .await;
            for a in args {
                stk.descend(|stk| refs_step(stk, a, names, bound, out))
                    .await;
            }
        }
        Expr::Match(s, arms) => {
            stk.descend(|stk| refs_step(stk, s, names, bound, out))
                .await;
            for arm in arms {
                let base = bound.len();
                collect_pat_binders(&arm.pat, bound);
                if let Some(g) = &arm.guard {
                    stk.descend(|stk| refs_step(stk, g, names, bound, out))
                        .await;
                }
                stk.descend(|stk| refs_step(stk, &arm.body, names, bound, out))
                    .await;
                bound.truncate(base);
            }
        }
        Expr::List(xs) | Expr::Tuple(xs) | Expr::UnboxedTuple(xs) => {
            for x in xs {
                stk.descend(|stk| refs_step(stk, x, names, bound, out))
                    .await;
            }
        }
        Expr::IndexSet(a, b, c) => {
            stk.descend(|stk| refs_step(stk, a, names, bound, out))
                .await;
            stk.descend(|stk| refs_step(stk, b, names, bound, out))
                .await;
            stk.descend(|stk| refs_step(stk, c, names, bound, out))
                .await;
        }
        Expr::RecordCreate(_, fields) | Expr::UnboxedRecord(fields) => {
            for (_, v) in fields {
                stk.descend(|stk| refs_step(stk, v, names, bound, out))
                    .await;
            }
        }
        Expr::RecordUpdate(base, _, fields) => {
            stk.descend(|stk| refs_step(stk, base, names, bound, out))
                .await;
            for (_, v) in fields {
                stk.descend(|stk| refs_step(stk, v, names, bound, out))
                    .await;
            }
        }
        Expr::RecordUpdatePath(base, ups) => {
            stk.descend(|stk| refs_step(stk, base, names, bound, out))
                .await;
            for (_, op) in ups {
                stk.descend(|stk| refs_step(stk, op.expr(), names, bound, out))
                    .await;
            }
        }
        Expr::Handle(body, arms, _) => {
            stk.descend(|stk| refs_step(stk, body, names, bound, out))
                .await;
            for arm in arms {
                let base = bound.len();
                let sub = match arm {
                    // The return binder scopes over its clause body.
                    HandlerArm::Return(r, e2) => {
                        bound.push(r.as_str());
                        e2
                    }
                    // An op clause binds the operation parameters and the
                    // continuation over its body.
                    HandlerArm::Op(_, params, k, e2) => {
                        bound.extend(params.iter().map(String::as_str));
                        bound.push(k.as_str());
                        e2
                    }
                    // The cleanup clause binds nothing.
                    HandlerArm::Finally(e2) => e2,
                    #[expect(
                        clippy::uninhabited_references,
                        reason = "Never is uninhabited in Core"
                    )]
                    HandlerArm::Sugar(never) => match *never {},
                };
                stk.descend(|stk| refs_step(stk, sub, names, bound, out))
                    .await;
                bound.truncate(base);
            }
        }
        #[expect(
            clippy::uninhabited_references,
            reason = "Never is uninhabited in Core"
        )]
        Expr::Sugar(never) | Expr::Marker(never) => match *never {},
    }
}

// Push every variable a pattern binds onto `bound`. Constructor and record names
// are not binders; only `Var` and the variables of nested sub-patterns are.
fn collect_pat_binders<'a>(p: &'a S<Pattern>, bound: &mut Vec<&'a str>) {
    let mut pending = vec![p];
    while let Some(p) = pending.pop() {
        match &p.node {
            Pattern::Var(n) => bound.push(n.as_str()),
            Pattern::Or(alts) => pending.extend(alts.first()),
            _ => p.node.each_child(&mut |c| pending.push(c)),
        }
    }
}
