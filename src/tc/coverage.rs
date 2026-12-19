// Coverage checks borrow a thread-local work stack.
#![allow(clippy::future_not_send)]
use prism_common::worklist::{self, Descend, Stack, Stk};
use std::rc::Rc;

use marginalia::Span;

use super::Tc;
use crate::error::{ErrKind, TypeError};
use crate::kw;
use crate::syntax::ast::{Arm, BigInt, Core, Expr, Pattern, S};

// A guard that always matches: absent, or the literal `True`. Such an arm covers
// its pattern for exhaustiveness exactly like an unguarded one.
fn irrefutable_guard(guard: Option<&S<Expr<Core>>>) -> bool {
    guard.is_none_or(|g| matches!(g.node, Expr::Bool(true)))
}

#[derive(Clone, PartialEq)]
enum Head {
    Ctor(String, usize),
    Tuple(usize),
    Bool(bool),
    Int(BigInt),
    Float(u64),
}

impl Head {
    const fn arity(&self) -> usize {
        match self {
            Self::Ctor(_, n) | Self::Tuple(n) => *n,
            _ => 0,
        }
    }
}

#[derive(Clone)]
enum Pat {
    Any,
    Con(Head, Rc<Vec<Self>>),
}

impl Pat {
    fn con(h: Head, args: Vec<Self>) -> Self {
        Self::Con(h, Rc::new(args))
    }
}

impl Drop for Pat {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        let detach = |p: &mut Self, pending: &mut Vec<Self>| {
            if let Self::Con(_, args) = p {
                if let Some(children) = Rc::get_mut(args) {
                    pending.append(children);
                }
            }
        };
        detach(self, &mut pending);
        while let Some(mut child) = pending.pop() {
            detach(&mut child, &mut pending);
        }
    }
}
type Row = Vec<Pat>;

// Witnesses only escape through the non-exhaustiveness diagnostic.
fn witness_head(h: &Head, args: &[String]) -> String {
    match h {
        Head::Ctor(name, _) if args.is_empty() => name.clone(),
        Head::Ctor(name, _) => format!("{name}({})", args.join(", ")),
        Head::Tuple(_) => format!("({})", args.join(", ")),
        Head::Bool(b) => b.to_string(),
        Head::Int(v) => v.to_string(),
        Head::Float(bits) => f64::from_bits(*bits).to_string(),
    }
}

fn specialize(m: &[Row], h: &Head) -> Vec<Row> {
    m.iter()
        .filter_map(|row| match &row[0] {
            Pat::Con(g, args) if g == h => Some(args.iter().chain(&row[1..]).cloned().collect()),
            Pat::Con(..) => None,
            Pat::Any => {
                let mut out = vec![Pat::Any; h.arity()];
                out.extend_from_slice(&row[1..]);
                Some(out)
            }
        })
        .collect()
}

fn defaults(m: &[Row]) -> Vec<Row> {
    m.iter()
        .filter(|row| matches!(row[0], Pat::Any))
        .map(|row| row[1..].to_vec())
        .collect()
}

fn heads(m: &[Row]) -> Vec<Head> {
    let mut out: Vec<Head> = Vec::new();
    for row in m {
        if let Pat::Con(h, _) = &row[0] {
            if !out.contains(h) {
                out.push(h.clone());
            }
        }
    }
    out
}

fn fresh_lit(present: &[Head]) -> String {
    let ints: Vec<BigInt> = present
        .iter()
        .filter_map(|h| match h {
            Head::Int(v) => Some(v.clone()),
            _ => None,
        })
        .collect();
    if present.is_empty() || ints.len() != present.len() {
        return "_".into();
    }
    // Pigeonhole guarantees one of len+1 candidates is absent; if that somehow
    // fails, degrade to a wildcard rather than crash the checker.
    (0..=ints.len() as u64)
        .map(BigInt::from)
        .find(|n| !ints.contains(n))
        .map_or_else(|| "_".into(), |n| n.to_string())
}

impl Tc<'_> {
    fn lower_pat(&self, p: &Pattern) -> Pat {
        Stack::new().enter(|stk| self.lower_step(stk, p)).finish()
    }

    async fn lower_step(&self, stk: &mut Stk, p: &Pattern) -> Pat {
        match p {
            Pattern::Wild | Pattern::Var(_) => Pat::Any,
            Pattern::Int(lit) => Pat::con(Head::Int(lit.value.clone()), vec![]),
            Pattern::Char(c) => Pat::con(Head::Int(BigInt::from(u32::from(*c))), vec![]),
            Pattern::Float(v) => Pat::con(Head::Float(v.to_bits()), vec![]),
            Pattern::Bool(b) => Pat::con(Head::Bool(*b), vec![]),
            Pattern::Tuple(ps) => Pat::con(
                Head::Tuple(ps.len()),
                worklist::map(ps, async |s| {
                    stk.descend(|stk| self.lower_step(stk, &s.node)).await
                })
                .await,
            ),
            Pattern::Ctor(name, ps) => Pat::con(
                Head::Ctor(name.clone(), ps.len()),
                worklist::map(ps, async |s| {
                    stk.descend(|stk| self.lower_step(stk, &s.node)).await
                })
                .await,
            ),
            Pattern::Record(name, fps, _) => {
                let Some(info) = self.session.ctors.get(name) else {
                    return Pat::Any;
                };
                let mut args = Vec::with_capacity(info.fields.len());
                for fname in &info.fields {
                    args.push(match fps.iter().find(|(n, _)| fname.as_str() == n) {
                        Some((_, s)) => stk.descend(|stk| self.lower_step(stk, &s.node)).await,
                        None => Pat::Any,
                    });
                }
                Pat::con(Head::Ctor(name.clone(), info.fields.len()), args)
            }
            // Desugaring splits an alternation into one arm per alternative
            // before the checker runs, so this is unreachable. Reading only the
            // first alternative keeps it fail-closed if it ever is reached: the
            // matrix covers less, so the arm is reported unreachable or the
            // match non-exhaustive rather than silently passing.
            Pattern::Or(alts) => match alts.first() {
                Some(first) => stk.descend(|stk| self.lower_step(stk, &first.node)).await,
                None => Pat::Any,
            },
        }
    }

    fn siblings(&self, h: &Head) -> Option<Vec<Head>> {
        match h {
            Head::Tuple(n) => Some(vec![Head::Tuple(*n)]),
            Head::Bool(_) => Some(vec![Head::Bool(false), Head::Bool(true)]),
            // The wired-in nullable has exactly two constructors: the nullary
            // `Null` and the unary `This`. They are not in the datatype table, so
            // their sibling set is named directly (tag order `Null`, `This`).
            Head::Ctor(name, _) if name == kw::CTOR_NULL || name == kw::CTOR_THIS => Some(vec![
                Head::Ctor(kw::CTOR_NULL.to_string(), 0),
                Head::Ctor(kw::CTOR_THIS.to_string(), 1),
            ]),
            Head::Ctor(name, _) => {
                let tname = &self.session.ctors.get(name)?.type_name;
                let mut cs: Vec<(usize, Head)> = self
                    .session
                    .ctors
                    .iter()
                    .filter(|(_, i)| &i.type_name == tname)
                    .map(|(k, i)| (i.tag, Head::Ctor(k.clone(), i.args.len())))
                    .collect();
                cs.sort_by_key(|(tag, _)| *tag);
                Some(cs.into_iter().map(|(_, h)| h).collect())
            }
            Head::Int(_) | Head::Float(_) => None,
        }
    }

    fn useful(&self, m: &[Row], row: &[Pat]) -> bool {
        let mut pending = vec![(m.to_vec(), row.to_vec())];
        while let Some((matrix, row)) = pending.pop() {
            let Some((head, rest)) = row.split_first() else {
                if matrix.is_empty() {
                    return true;
                }
                continue;
            };
            match head {
                Pat::Con(h, args) => pending.push((
                    specialize(&matrix, h),
                    args.iter().chain(rest).cloned().collect(),
                )),
                Pat::Any => {
                    let present = heads(&matrix);
                    let complete = present
                        .first()
                        .and_then(|h| self.siblings(h))
                        .is_some_and(|all| all.iter().all(|h| present.contains(h)));
                    if complete {
                        for h in present.iter().rev() {
                            let mut r = vec![Pat::Any; h.arity()];
                            r.extend_from_slice(rest);
                            pending.push((specialize(&matrix, h), r));
                        }
                    } else {
                        pending.push((defaults(&matrix), rest.to_vec()));
                    }
                }
            }
        }
        false
    }

    async fn witness(&self, stk: &mut Stk, m: &[Row], width: usize) -> Option<Vec<String>> {
        if width == 0 {
            return m.is_empty().then(Vec::new);
        }
        let present = heads(m);
        let Some(all) = present.first().and_then(|h| self.siblings(h)) else {
            let mut out = vec![fresh_lit(&present)];
            let next = defaults(m);
            out.extend(
                stk.descend(|stk| self.witness(stk, &next, width - 1))
                    .await?,
            );
            return Some(out);
        };
        if let Some(missing) = all.iter().find(|h| !present.contains(h)) {
            let mut out = vec![witness_head(
                missing,
                &vec!["_".to_owned(); missing.arity()],
            )];
            let next = defaults(m);
            out.extend(
                stk.descend(|stk| self.witness(stk, &next, width - 1))
                    .await?,
            );
            return Some(out);
        }
        for h in &present {
            let n = h.arity();
            let next = specialize(m, h);
            if let Some(mut w) = stk
                .descend(|stk| self.witness(stk, &next, n + width - 1))
                .await
            {
                let tail = w.split_off(n);
                let mut out = vec![witness_head(h, &w)];
                out.extend(tail);
                return Some(out);
            }
        }
        None
    }

    // A fallible guard may fail at runtime, so its row never enters the matrix:
    // it contributes nothing to exhaustiveness and shadows no later arm. An
    // irrefutable guard (`| True`) always matches, so its arm covers like an
    // unguarded one. An arm is unreachable only when earlier covering rows
    // already subsume it.
    //
    // A run of `alt` arms is one source arm split by or-pattern expansion, so
    // its rows are judged together: useful if any alternative is, and none of
    // them enters the matrix until the run ends, which keeps one alternative
    // from shadowing another inside the arm the user actually wrote.
    pub(super) fn check_coverage(&self, arms: &[Arm<Core>], span: Span) -> Result<(), TypeError> {
        let mut matrix: Vec<Row> = Vec::new();
        let mut run: Vec<Row> = Vec::new();
        // Vacuously true before the first arm opens a run.
        let mut run_useful = true;
        let mut run_span = span;
        for arm in arms {
            if !arm.alt {
                if !run_useful {
                    return Err(ErrKind::UnreachableMatchArm.at(run_span));
                }
                matrix.append(&mut run);
                run_useful = false;
                run_span = arm.pat.span;
            }
            let row = vec![self.lower_pat(&arm.pat.node)];
            run_useful |= self.useful(&matrix, &row);
            if irrefutable_guard(arm.guard.as_ref()) {
                run.push(row);
            }
        }
        if !run_useful {
            return Err(ErrKind::UnreachableMatchArm.at(run_span));
        }
        matrix.append(&mut run);
        if let Some(w) = Stack::new()
            .enter(|stk| self.witness(stk, &matrix, 1))
            .finish()
        {
            return Err(ErrKind::NonExhaustiveMatch {
                witness: w[0].clone(),
            }
            .at(span));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{defaults, fresh_lit, specialize, Head, Pat};
    use crate::syntax::ast::BigInt;

    fn int(n: i64) -> Head {
        Head::Int(BigInt::from(n))
    }

    // `specialize` on a head keeps matching-ctor rows (splicing their fields to
    // the front), drops other-ctor rows, and expands wildcards to the head's
    // arity in wildcards.
    #[test]
    fn specialize_matches_expands_and_drops() {
        let m = vec![
            vec![
                Pat::con(Head::Ctor("Cons".into(), 2), vec![Pat::Any, Pat::Any]),
                Pat::con(Head::Bool(true), vec![]),
            ],
            vec![Pat::con(Head::Ctor("Nil".into(), 0), vec![]), Pat::Any],
            vec![Pat::Any, Pat::Any],
        ];
        let out = specialize(&m, &Head::Ctor("Cons".into(), 2));
        assert_eq!(out.len(), 2, "the Nil row is dropped");
        // matching row: 2 ctor fields spliced ahead of the 1 trailing column.
        assert_eq!(out[0].len(), 3);
        assert!(matches!(out[0][2], Pat::Con(Head::Bool(true), _)));
        // wildcard row: expands to arity-2 wildcards + the trailing column.
        assert_eq!(out[1].len(), 3);
        assert!(out[1].iter().all(|p| matches!(p, Pat::Any)));
    }

    // `defaults` keeps only wildcard-headed rows and drops the first column.
    #[test]
    fn defaults_keeps_wildcard_rows() {
        let m = vec![
            vec![Pat::con(Head::Bool(true), vec![]), Pat::Any],
            vec![Pat::Any, Pat::con(Head::Bool(false), vec![])],
        ];
        let out = defaults(&m);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].len(), 1);
        assert!(matches!(out[0][0], Pat::Con(Head::Bool(false), _)));
    }

    // `fresh_lit` returns the smallest non-negative integer absent from an
    // all-integer column (its pigeonhole search is total), and `_` otherwise.
    #[test]
    fn fresh_lit_finds_missing_integer() {
        assert_eq!(fresh_lit(&[]), "_");
        assert_eq!(fresh_lit(&[int(0), int(1), int(2)]), "3");
        assert_eq!(fresh_lit(&[int(0), int(2)]), "1");
        // a non-integer head present means no finite enumeration: fall to `_`.
        assert_eq!(fresh_lit(&[int(0), Head::Bool(true)]), "_");
    }
}
