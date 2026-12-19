// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

//! Or-pattern expansion.
//!
//! `A | B => e` is one arm per alternative, `A => e` then `B => e`, and the same
//! for an alternation nested inside a constructor argument, tuple, list, or
//! record field: `Bin(Add | Sub, a, b)` becomes two arms. Alternatives are
//! enumerated leftmost-slowest, which is what a backtracking match would try, so
//! overlapping alternatives keep their source order.
//!
//! Expansion runs at the surface-to-core boundary, before the checker, so
//! exhaustiveness and reachability see exactly the arms the alternation denotes
//! and nothing downstream of desugaring ever meets a [`Pattern::Or`].

use prism_common::limits::MAX_OR_EXPANSION;
use prism_common::worklist::{Descend, Stack, Stk};
use std::borrow::Cow;
use std::collections::BTreeSet;

use crate::error::{ErrKind, TypeError};
use crate::syntax::ast::{Arm, Pattern, Spanned, S};

/// Split every alternation in `arms` into separate arms.
///
/// Returns the arms borrowed when none of them alternates, so the common case
/// pays no clone.
///
/// # Errors
/// Fails when the alternatives of one or-pattern bind different names, or when
/// an arm expands past [`MAX_OR_EXPANSION`] arms.
pub(super) fn expand_arms(arms: &[Arm]) -> Result<Cow<'_, [Arm]>, TypeError> {
    if !arms.iter().any(|a| has_or(&a.pat)) {
        return Ok(Cow::Borrowed(arms));
    }
    let mut out = Vec::with_capacity(arms.len());
    for a in arms {
        check_binders(&a.pat)?;
        for (i, mut pat) in expand(&a.pat)?.into_iter().enumerate() {
            // The whole source pattern is what a diagnostic should underline;
            // an alternative on its own is only half of what the user wrote.
            pat.span = a.pat.span;
            out.push(Arm {
                pat,
                guard: a.guard.clone(),
                body: a.body.clone(),
                alt: i > 0,
            });
        }
    }
    Ok(Cow::Owned(out))
}

fn has_or(p: &S<Pattern>) -> bool {
    Pattern::walk(p).any(|p| matches!(p.node, Pattern::Or(_)))
}

pub(super) fn pat_vars(p: &S<Pattern>, out: &mut BTreeSet<String>) {
    let mut pending = vec![p];
    while let Some(p) = pending.pop() {
        match &p.node {
            Pattern::Var(x) => {
                out.insert(x.clone());
            }
            // Alternatives bind the same names.
            Pattern::Or(alts) => pending.extend(alts.first()),
            other => other.each_child(&mut |q| pending.push(q)),
        }
    }
}
// Every alternation in the pattern binds one name set across its alternatives.
// The arm body is shared by all of them, so a name missing from any alternative
// would be unbound on that path.
fn check_binders(p: &S<Pattern>) -> Result<(), TypeError> {
    // `Err` is an alternation whose alternatives have each been checked, so a
    // fault nested in one is reported before the disagreement between them.
    let mut pending = vec![Ok(p)];
    while let Some(task) = pending.pop() {
        let alts = match task {
            Ok(p) => {
                if let Pattern::Or(alts) = &p.node {
                    pending.push(Err(alts));
                }
                let start = pending.len();
                p.node.each_child(&mut |q| pending.push(Ok(q)));
                pending[start..].reverse();
                continue;
            }
            Err(alts) => alts,
        };
        let sets: Vec<BTreeSet<String>> = alts
            .iter()
            .map(|alt| {
                let mut names = BTreeSet::new();
                pat_vars(alt, &mut names);
                names
            })
            .collect();
        let Some(first) = sets.first() else {
            continue;
        };
        for (alt, names) in alts.iter().zip(&sets).skip(1) {
            if names != first {
                let name = first
                    .symmetric_difference(names)
                    .next()
                    .cloned()
                    .unwrap_or_default();
                return Err(ErrKind::OrPatternBinders { name }.at(alt.span));
            }
        }
    }
    Ok(())
}

// Rebuild `p` once per combination of its sub-patterns' expansions, varying the
// rightmost position fastest so the leftmost alternation stays the outer loop.
async fn product<F>(
    stk: &mut Stk,
    p: &S<Pattern>,
    subs: &[S<Pattern>],
    rebuild: F,
) -> Result<Vec<S<Pattern>>, TypeError>
where
    F: Fn(Vec<S<Pattern>>) -> Pattern,
{
    let mut rows: Vec<Vec<S<Pattern>>> = vec![Vec::with_capacity(subs.len())];
    for sub in subs {
        let choices = stk.descend(|stk| expand_in(stk, sub)).await?;
        let mut next = Vec::with_capacity(rows.len() * choices.len());
        for row in &rows {
            for choice in &choices {
                let mut r = row.clone();
                r.push(choice.clone());
                next.push(r);
            }
        }
        if next.len() > MAX_OR_EXPANSION {
            return Err(ErrKind::OrPatternTooLarge {
                limit: MAX_OR_EXPANSION,
            }
            .at(p.span));
        }
        rows = next;
    }
    Ok(rows
        .into_iter()
        .map(|r| Spanned {
            id: p.id,
            synth: p.synth,
            node: rebuild(r),
            span: p.span,
        })
        .collect())
}

// Every alternation-free pattern `p` denotes, in the order a match should try
// them.
fn expand(p: &S<Pattern>) -> Result<Vec<S<Pattern>>, TypeError> {
    Stack::new().enter(|stk| expand_in(stk, p)).finish()
}

// One pattern per heap frame, so nesting depth costs no native stack.
async fn expand_in(stk: &mut Stk, p: &S<Pattern>) -> Result<Vec<S<Pattern>>, TypeError> {
    match &p.node {
        Pattern::Or(alts) => {
            let mut out = Vec::with_capacity(alts.len());
            for alt in alts {
                out.extend(stk.descend(|stk| expand_in(stk, alt)).await?);
                if out.len() > MAX_OR_EXPANSION {
                    return Err(ErrKind::OrPatternTooLarge {
                        limit: MAX_OR_EXPANSION,
                    }
                    .at(p.span));
                }
            }
            Ok(out)
        }
        Pattern::Ctor(name, subs) => {
            let name = name.clone();
            product(stk, p, subs, move |r| Pattern::Ctor(name.clone(), r)).await
        }
        Pattern::Tuple(subs) => product(stk, p, subs, Pattern::Tuple).await,
        Pattern::Record(name, fields, spread) => {
            let subs: Vec<S<Pattern>> = fields.iter().map(|(_, q)| q.clone()).collect();
            let names: Vec<String> = fields.iter().map(|(f, _)| f.clone()).collect();
            let (name, spread) = (name.clone(), *spread);
            product(stk, p, &subs, move |r| {
                Pattern::Record(name.clone(), names.iter().cloned().zip(r).collect(), spread)
            })
            .await
        }
        Pattern::Wild
        | Pattern::Var(_)
        | Pattern::Int(_)
        | Pattern::Float(_)
        | Pattern::Char(_)
        | Pattern::Bool(_) => Ok(vec![p.clone()]),
    }
}
