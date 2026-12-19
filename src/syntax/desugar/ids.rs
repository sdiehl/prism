//! Stamp every expression node, and every pattern a match arm binds, with a
//! unique `NodeId`. The typechecker records each node's resolution under this
//! identity for the elaborator to read back.
//!
//! Run as the last step of desugar, so identity is fixed on the exact tree both
//! the typechecker and the elaborator traverse. Decoupling identity from `Span`
//! is what lets desugar mint synthesized nodes at any source span (even a
//! duplicated one) and lets resolve leave per-module spans unshifted: a node's
//! resolution is keyed by its id, never its location.

use crate::syntax::ast::{Core, Decl, Expr, NodeId, Pattern, Program, S};
use prism_common::worklist;

/// Assign every expression and arm pattern in `prog` a fresh id, in a
/// deterministic pre-order walk. Only function and instance-method bodies carry
/// Core exprs; pattern synonyms are expanded away by this point.
pub(super) fn assign_ids(prog: &mut Program<Core>) {
    let mut next: u32 = 1;
    for f in &mut prog.fns {
        decl(f, &mut next);
    }
    for i in &mut prog.instances {
        for m in &mut i.methods {
            decl(m, &mut next);
        }
    }
}

/// Stamp a standalone expression (the REPL's interactively typed term, which
/// bypasses the program-level pipeline) so its dispatch sites resolve.
pub(super) fn assign_expr_ids(e: &mut S<Expr<Core>>) {
    let mut next: u32 = 1;
    expr(e, &mut next);
}

fn decl(d: &mut Decl<Core>, next: &mut u32) {
    // Core params drop their defaults, but stay total in case one survives.
    for p in &mut d.params {
        if let Some(e) = &mut p.default {
            expr(e, next);
        }
    }
    expr(&mut d.body, next);
}

// Expression and pattern binders share one identity space. A match
// interleaves its patterns with the guard and body of each arm.
enum Site<'a> {
    Expr(&'a mut S<Expr<Core>>),
    Pat(&'a mut S<Pattern>),
}

fn expr(e: &mut S<Expr<Core>>, next: &mut u32) {
    worklist::visit(Site::Expr(e), |site, pending| {
        let id = NodeId(*next);
        *next += 1;
        let start = pending.len();
        match site {
            Site::Pat(p) => {
                p.id = id;
                match &mut p.node {
                    Pattern::Ctor(_, ps) | Pattern::Tuple(ps) | Pattern::Or(ps) => {
                        pending.extend(ps.iter_mut().map(Site::Pat));
                    }
                    Pattern::Record(_, fields, _) => {
                        pending.extend(fields.iter_mut().map(|(_, p)| Site::Pat(p)));
                    }
                    Pattern::Wild
                    | Pattern::Var(_)
                    | Pattern::Int(_)
                    | Pattern::Float(_)
                    | Pattern::Char(_)
                    | Pattern::Bool(_) => {}
                }
            }
            Site::Expr(e) => {
                e.id = id;
                match &mut e.node {
                    Expr::Match(scrutinee, arms) => {
                        pending.push(Site::Expr(scrutinee));
                        for arm in arms {
                            pending.push(Site::Pat(&mut arm.pat));
                            pending.extend(arm.guard.iter_mut().map(Site::Expr));
                            pending.push(Site::Expr(&mut arm.body));
                        }
                    }
                    Expr::Lam(params, body) => {
                        for param in params {
                            if let Some(default) = &mut param.default {
                                pending.push(Site::Expr(default));
                            }
                        }
                        pending.push(Site::Expr(body));
                    }
                    node => node.each_child_mut(&mut |child| pending.push(Site::Expr(child))),
                }
            }
        }
        pending[start..].reverse();
    });
}
