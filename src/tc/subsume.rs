// Unifier steps borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]
use std::collections::BTreeSet;
use std::future::Future;
use std::mem;
use std::pin::pin;
use std::task::{Context, Poll, Waker};

use marginalia::Span;
use prism_common::worklist::{Descend, Stack, Stk};

use super::context::ROW_ESCAPES_SCOPE;
use super::session::{PendingResidual, RowScope};
use super::{Entry, Tc, TcErr};
use crate::error::TypeError;
use crate::names::{self, ScopedEscape};
use crate::sym::Sym;
use crate::types::coeffect::{CoeffectFact, CoeffectRow};
use crate::types::ty::{EffRow, Kind, Label, Type};
use crate::types::variance::Variance;

// Multiplicity as a level: `@ once` is 1 (restrictive), the default `@ many` is
// 0. A value fits a context iff its level does not exceed the context's.
fn mult_level(row: &CoeffectRow) -> u8 {
    u8::from(matches!(row.multiplicity(), Some(CoeffectFact::Once)))
}

// A value of multiplicity `value` used in a context requiring `context`: the
// value may be no more restrictive than the context allows, so a `@ once` value
// (level 1) in a `@ many` context (level 0) is the one rejected pairing.
fn check_mult(value: u8, context: u8) -> Result<(), TcErr> {
    if value > context {
        // `Keep` so this precise reason survives the caller's coarse
        // expected/got rewrite (a bare `Fail` would be replaced by it).
        Err(TcErr::Keep(
            "a closure marked `@ once` cannot be passed where it may be used more than once".into(),
        ))
    } else {
        Ok(())
    }
}

// Only an actual call boundary can check a new capture or allocation
// obligation. Stored callbacks can vary in multiplicity alone.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Position {
    Boundary,
    Stored,
    Exact,
}

// How many nested unifier goals run on the native stack before the rest of a
// deep type moves to a heap stack.
const UNIFY_NATIVE_DEPTH: u32 = 16;

// Where nested goals run: natively with the remaining fuel, or on a heap stack.
enum Go<'s> {
    Native(u32),
    Heap(&'s mut Stk),
}

#[derive(Clone, Copy)]
enum Goal<'t> {
    Sub(Position, &'t Type, &'t Type),
    // The existential, the type it meets, and whether it is the subtype side.
    Inst(u32, &'t Type, bool),
    Equal(&'t Type, &'t Type),
    Rows(&'t EffRow, &'t EffRow),
}

// Drive a unifier step that runs natively. Such a step reaches its nested
// goals through `solve_goal`, so it finishes in a single poll.
fn now<R>(step: impl Future<Output = R>) -> R {
    match pin!(step).poll(&mut Context::from_waker(Waker::noop())) {
        Poll::Ready(result) => result,
        Poll::Pending => unreachable!("a native unifier step never suspends"),
    }
}

impl Tc<'_> {
    pub(super) fn subtype(&mut self, a: &Type, b: &Type) -> Result<(), TcErr> {
        self.solve_goal(UNIFY_NATIVE_DEPTH, Goal::Sub(Position::Boundary, a, b))
    }

    pub(super) fn equate(&mut self, a: &Type, b: &Type) -> Result<(), TcErr> {
        self.solve_goal(UNIFY_NATIVE_DEPTH, Goal::Equal(a, b))
    }

    pub(super) fn unify_row(&mut self, a: &EffRow, b: &EffRow) -> Result<(), TcErr> {
        self.solve_goal(UNIFY_NATIVE_DEPTH, Goal::Rows(a, b))
    }

    pub(super) fn rewrite_row(&mut self, row: &EffRow, label: &Label) -> Result<EffRow, TcErr> {
        now(self.rewrite_row_on(&mut Go::Native(UNIFY_NATIVE_DEPTH), row, label))
    }

    // One goal on its own frame: a native call while fuel lasts, then a frame
    // of one heap stack that every deeper goal shares.
    fn solve_goal(&mut self, fuel: u32, goal: Goal<'_>) -> Result<(), TcErr> {
        match fuel.checked_sub(1) {
            Some(fuel) => now(self.goal(Go::Native(fuel), goal)),
            None => Stack::new()
                .enter(|stk| self.goal(Go::Heap(stk), goal))
                .finish(),
        }
    }

    async fn nest(&mut self, go: &mut Go<'_>, goal: Goal<'_>) -> Result<(), TcErr> {
        match go {
            Go::Native(fuel) => self.solve_goal(*fuel, goal),
            Go::Heap(stk) => stk.descend(|stk| self.goal(Go::Heap(stk), goal)).await,
        }
    }

    async fn goal(&mut self, mut go: Go<'_>, goal: Goal<'_>) -> Result<(), TcErr> {
        match goal {
            Goal::Sub(position, a, b) => self.subtype_in(&mut go, position, a, b).await,
            Goal::Inst(ex, t, left) => self.inst(&mut go, ex, t, left).await,
            Goal::Equal(a, b) => self.equate_on(&mut go, a, b).await,
            Goal::Rows(a, b) => self.unify_row_on(&mut go, a, b).await,
        }
    }

    async fn subtype_in(
        &mut self,
        go: &mut Go<'_>,
        position: Position,
        a: &Type,
        b: &Type,
    ) -> Result<(), TcErr> {
        if position != Position::Boundary {
            let permitted = match (a, b) {
                // Preserve the complete inferred contract on pattern fields.
                (Type::Exist(_), Type::Coeffect(..)) | (Type::Coeffect(..), Type::Exist(_)) => {
                    return match (a, b) {
                        (Type::Exist(id), t) if t.is_mono() && !occurs_ex(*id, t) => {
                            self.nest(go, Goal::Inst(*id, t, true)).await
                        }
                        (t, Type::Exist(id)) if t.is_mono() && !occurs_ex(*id, t) => {
                            self.nest(go, Goal::Inst(*id, t, false)).await
                        }
                        _ => Err(TcErr::Fail(
                            "cannot solve recursive callback contract".into(),
                        )),
                    }
                }
                (Type::Coeffect(_, x), Type::Coeffect(_, y)) => {
                    x == y
                        || (position == Position::Stored
                            && x.is_multiplicity_only()
                            && y.is_multiplicity_only())
                }
                (Type::Coeffect(_, row), _) | (_, Type::Coeffect(_, row)) => {
                    position == Position::Stored && row.is_multiplicity_only()
                }
                _ => true,
            };
            if !permitted {
                return Err(TcErr::Keep(format!(
                    "a stored callback cannot change its contract from `{}` to `{}`",
                    a.show(),
                    b.show()
                )));
            }
        }
        match (a, b) {
            (Type::Var(x), Type::Var(y)) if x == y => Ok(()),
            (Type::Unit, Type::Unit)
            | (Type::Int, Type::Int)
            | (Type::Char, Type::Char)
            | (Type::Bool, Type::Bool)
            | (Type::Float, Type::Float)
            | (Type::I64, Type::I64)
            | (Type::U64, Type::U64)
            | (Type::Str, Type::Str) => Ok(()),
            (Type::Exist(x), Type::Exist(y)) if x == y => Ok(()),
            // Boxed and unboxed tuples unify structurally, each only with its own
            // kind (the OR keeps them distinct: a boxed tuple never unifies with an
            // unboxed one).
            (Type::Tuple(xs), Type::Tuple(ys))
            | (Type::UnboxedTuple(xs), Type::UnboxedTuple(ys))
                if xs.len() == ys.len() =>
            {
                for (x, y) in xs.iter().zip(ys) {
                    let x = self.apply(x);
                    let y = self.apply(y);
                    self.nest(go, Goal::Sub(position, &x, &y)).await?;
                }
                Ok(())
            }
            // An unboxed record additionally requires the same fields in the same
            // order (field names are part of the type's identity).
            (Type::UnboxedRecord(xs), Type::UnboxedRecord(ys))
                if xs.len() == ys.len() && xs.iter().zip(ys).all(|((a, _), (b, _))| a == b) =>
            {
                for ((_, x), (_, y)) in xs.iter().zip(ys) {
                    let x = self.apply(x);
                    let y = self.apply(y);
                    self.nest(go, Goal::Sub(position, &x, &y)).await?;
                }
                Ok(())
            }
            // Only the defining declaration can authorize a directional comparison.
            (Type::Con(n, xs), Type::Con(m, ys)) if n == m && xs.len() == ys.len() => {
                let signs = self
                    .session
                    .data
                    .get(n.as_str())
                    .map(|info| info.evidence.variance.as_slice());
                for (i, (x, y)) in xs.iter().zip(ys).enumerate() {
                    let x = self.apply(x);
                    let y = self.apply(y);
                    let sign = if position == Position::Exact {
                        Variance::Invariant
                    } else {
                        Variance::at(*n, signs, i)
                    };
                    let result = match sign {
                        Variance::Covariant => {
                            self.nest(go, Goal::Sub(Position::Stored, &x, &y)).await
                        }
                        Variance::Contravariant => {
                            self.nest(go, Goal::Sub(Position::Stored, &y, &x)).await
                        }
                        _ => self.invariant_compat(go, &x, &y).await,
                    };
                    result.map_err(|e| match e {
                        _ if self
                            .session
                            .data
                            .get(n.as_str())
                            .and_then(|info| info.params.get(i))
                            .is_some_and(|p| p.kind == Kind::Shape) =>
                        {
                            TcErr::Keep(format!(
                                "shape mismatch: got `{}`, expected `{}`",
                                x.show(),
                                y.show()
                            ))
                        }
                        TcErr::Keep(reason)
                            if matches!(
                                (&x, &y),
                                (Type::Coeffect(..), _) | (_, Type::Coeffect(..))
                            ) =>
                        {
                            TcErr::Keep(format!(
                                "argument {} of `{n}` is {} (got `{}`, expected `{}`): {reason}",
                                i + 1,
                                sign.label(),
                                x.show(),
                                y.show()
                            ))
                        }
                        other => other,
                    })?;
                }
                Ok(())
            }
            // A nullable unifies with a nullable, covariantly on the element.
            (Type::OrNull(x), Type::OrNull(y)) => {
                let x = self.apply(x);
                let y = self.apply(y);
                self.nest(go, Goal::Sub(position, &x, &y)).await
            }
            // Usage-annotated types check by their inner type plus a contravariant
            // multiplicity: a value's usage must be no more permissive than its
            // context permits. `@ many` (the default) fits a `@ once` slot, but a
            // `@ once` value used where more uses are allowed is rejected (the
            // delegation check: a once-closure cannot be handed to a many-context).
            (Type::Coeffect(a0, ra), Type::Coeffect(b0, rb)) => {
                let a = self.apply(a0);
                let b = self.apply(b0);
                self.nest(go, Goal::Sub(position, &a, &b)).await?;
                check_mult(mult_level(ra), mult_level(rb))
            }
            (Type::Coeffect(a0, ra), _) => {
                let a = self.apply(a0);
                self.nest(go, Goal::Sub(position, &a, b)).await?;
                check_mult(mult_level(ra), 0)
            }
            (_, Type::Coeffect(b0, _)) => {
                let b = self.apply(b0);
                self.nest(go, Goal::Sub(position, a, &b)).await
            }
            // Two application spines unify head-to-head; the argument is invariant.
            // The head is a flexible constructor (an existential or type variable),
            // so its parameter's variance is unknown until it resolves; the safe
            // containment choice is to require the arguments mutually compatible
            // rather than assume covariance a later solution might not license.
            (Type::App(h1, a1), Type::App(h2, a2)) => {
                let h1 = self.apply(h1);
                let h2 = self.apply(h2);
                self.nest(go, Goal::Sub(position, &h1, &h2)).await?;
                let a1 = self.apply(a1);
                let a2 = self.apply(a2);
                self.invariant_compat(go, &a1, &a2).await
            }
            // Higher-kinded application versus a concrete constructor: peel the
            // last argument off the saturated side and match the (`* -> *`) head
            // against the partially-applied constructor. `f(a) ~ List(b)` gives
            // `f := List, a := b`; deeper spines recurse. The peeled argument is
            // the flexible head's parameter, so it is invariant for the same
            // reason as the `App`-vs-`App` case above.
            (Type::App(h, a), Type::Con(m, ys)) if !ys.is_empty() => {
                let (init, last) = ys.split_at(ys.len() - 1);
                let h = self.apply(h);
                self.nest(go, Goal::Sub(position, &h, &Type::Con(*m, init.to_vec())))
                    .await?;
                let a = self.apply(a);
                let last = self.apply(&last[0]);
                self.invariant_compat(go, &a, &last).await
            }
            (Type::Con(m, ys), Type::App(h, a)) if !ys.is_empty() => {
                let (init, last) = ys.split_at(ys.len() - 1);
                let h = self.apply(h);
                self.nest(go, Goal::Sub(position, &Type::Con(*m, init.to_vec()), &h))
                    .await?;
                let a = self.apply(a);
                let last = self.apply(&last[0]);
                self.invariant_compat(go, &last, &a).await
            }
            (Type::Fun(a1, eff1, r1), Type::Fun(a2, eff2, r2)) if a1.len() == a2.len() => {
                for (x, y) in a1.iter().zip(a2) {
                    let x = self.apply(x);
                    let y = self.apply(y);
                    self.nest(go, Goal::Sub(position, &y, &x)).await?;
                }
                let e1 = self.apply_row(eff1);
                let e2 = self.apply_row(eff2);
                // Effect rows are checked by scoped-label unification: the value's
                // row must be made equal to the expected one, so a narrower row
                // fits a wider context only by solving a row variable (its own
                // open latent tail, or the context's), never by silent widening.
                // A pure function still fits an effectful context because its
                // scheme quantifies that latent tail (`default_open_rows`), so the
                // fit is a most-general substitution rather than a subtyping step.
                self.unify_row_on(go, &e1, &e2).await?;
                let r1 = self.apply(r1);
                let r2 = self.apply(r2);
                self.nest(go, Goal::Sub(position, &r1, &r2)).await
            }
            (Type::Forall(n, a0), _) => {
                let m = self.fresh_id();
                self.decl.ctx.push(Entry::Marker(m));
                let ex = self.push_ex();
                let a1 = a0.subst_var(*n, &Type::Exist(ex));
                self.nest(go, Goal::Sub(position, &a1, b)).await?;
                self.drop_marker(m)?;
                Ok(())
            }
            (_, Type::Forall(n, b0)) => {
                // Skolemize with a fresh identity that still renders as `n`, so
                // two nested `forall a` cannot alias in the context.
                let sk = Sym::fresh_named(*n);
                let b1 = b0.subst_var(*n, &Type::Var(sk));
                self.decl.ctx.push(Entry::Uni(sk));
                self.nest(go, Goal::Sub(position, a, &b1)).await?;
                self.drop_uni(sk)?;
                Ok(())
            }
            (Type::RowForall(n, a0), _) => {
                let m = self.fresh_id();
                self.decl.ctx.push(Entry::Marker(m));
                let r = self.push_ex_row();
                let a1 = a0.subst_row_var(*n, &EffRow::Exist(r));
                self.nest(go, Goal::Sub(position, &a1, b)).await?;
                self.drop_marker(m)
            }
            (_, Type::RowForall(n, b0)) => {
                let sk = Sym::fresh_named(*n);
                let b1 = b0.subst_row_var(*n, &EffRow::Var(sk));
                self.decl.ctx.push(Entry::RowUni(sk));
                self.nest(go, Goal::Sub(position, a, &b1)).await?;
                self.drop_row_uni(sk)?;
                Ok(())
            }
            // A `Row`-kinded argument position: unify the carried effect rows.
            (Type::Row(x), Type::Row(y)) => {
                let x = self.apply_row(x);
                let y = self.apply_row(y);
                self.unify_row_on(go, &x, &y).await
            }
            // Dimension literals unify by equality only: no successor structure,
            // no arithmetic. A length clash names both dimensions plainly, the
            // whole point of the `Nat` kind over a nominal encoding. `Keep` so the
            // precise "expected N, got M" survives a caller's structural override
            // (which would otherwise bury the clash inside two whole shape types).
            (Type::Nat(x), Type::Nat(y)) => {
                if x == y {
                    Ok(())
                } else {
                    Err(TcErr::Keep(format!(
                        "length mismatch: expected length {y}, but got length {x}"
                    )))
                }
            }
            (Type::Exist(x), _) if !occurs_ex(*x, b) => {
                self.nest(go, Goal::Inst(*x, b, true)).await
            }
            (_, Type::Exist(x)) if !occurs_ex(*x, a) => {
                self.nest(go, Goal::Inst(*x, a, false)).await
            }
            (a, b) => Err(TcErr::Fail(format!(
                "type mismatch: {} is not compatible with {}",
                a.show(),
                b.show()
            ))),
        }
    }

    // InstL and InstR collapsed. `left` says the existential sits on the subtype
    // side. The rules mirror except under a binder (left keeps foralls rigid,
    // right opens them) and function arguments flip side.
    async fn inst(&mut self, go: &mut Go<'_>, ex: u32, t: &Type, left: bool) -> Result<(), TcErr> {
        // Callers may still hold an existential that an earlier sibling
        // constraint solved. Re-check that constraint against the installed
        // solution; never send the stale id back through `solve`, where it
        // would either overwrite evidence or (now) correctly fail closed.
        if let Some(solved) = self.solved(ex) {
            let solved = self.apply(&solved);
            let t = self.apply(t);
            return if left {
                self.nest(go, Goal::Sub(Position::Boundary, &solved, &t))
                    .await
            } else {
                self.nest(go, Goal::Sub(Position::Boundary, &t, &solved))
                    .await
            };
        }
        let t = self.apply(t);
        if t.is_mono() && self.well_formed_before(ex, &t) {
            self.solve(ex, t)?;
            return Ok(());
        }
        match &t {
            Type::Exist(other) => {
                // Solve the younger existential (further right in the context)
                // to the older one, so a solution only references entries to its
                // left and survives later truncation at a marker. A live
                // existential is always in the context (`solve` only records
                // left-referencing solutions), so absence is a compiler bug, not
                // user-reachable.
                let oi = self
                    .index_ex(*other)
                    .ok_or_else(|| TcErr::Ice(format!("inst: ^{other} escaped scope")))?;
                let ei = self
                    .index_ex(ex)
                    .ok_or_else(|| TcErr::Ice(format!("inst: ^{ex} escaped scope")))?;
                if oi > ei {
                    self.solve(*other, Type::Exist(ex))?;
                } else {
                    self.solve(ex, Type::Exist(*other))?;
                }
                Ok(())
            }
            Type::Fun(args, eff, r) => {
                let ret = self.fresh_id();
                let row = self.fresh_id();
                let arg_exs: Vec<u32> = args.iter().map(|_| self.fresh_id()).collect();
                self.articulate(ex, &arg_exs, row, ret)?;
                for (e, arg) in arg_exs.iter().zip(args) {
                    let arg = self.apply(arg);
                    self.nest(go, Goal::Inst(*e, &arg, !left)).await?;
                }
                let eff2 = self.apply_row(eff);
                self.unify_row_on(go, &EffRow::Exist(row), &eff2).await?;
                let r2 = self.apply(r);
                self.nest(go, Goal::Inst(ret, &r2, left)).await
            }
            Type::Con(name, args) => {
                let arg_exs: Vec<u32> = args.iter().map(|_| self.fresh_id()).collect();
                let con = Type::Con(*name, arg_exs.iter().map(|e| Type::Exist(*e)).collect());
                self.splice_solved(ex, &arg_exs, con)?;
                for (e, arg) in arg_exs.iter().zip(args) {
                    let arg = self.apply(arg);
                    self.nest(go, Goal::Inst(*e, &arg, left)).await?;
                }
                Ok(())
            }
            // Articulate `ex` into an application `?h(?a)` of fresh existentials,
            // each spliced to ex's left so the solution stays well-scoped, then
            // solve them against the head and argument.
            Type::App(h, a) => {
                let he = self.fresh_id();
                let ae = self.fresh_id();
                let app = Type::App(Box::new(Type::Exist(he)), Box::new(Type::Exist(ae)));
                self.splice_solved(ex, &[he, ae], app)?;
                let h = self.apply(h);
                self.nest(go, Goal::Inst(he, &h, left)).await?;
                let a = self.apply(a);
                self.nest(go, Goal::Inst(ae, &a, left)).await
            }
            Type::Tuple(elems) => {
                let elem_exs: Vec<u32> = elems.iter().map(|_| self.fresh_id()).collect();
                let tup = Type::Tuple(elem_exs.iter().map(|e| Type::Exist(*e)).collect());
                self.splice_solved(ex, &elem_exs, tup)?;
                for (e, elem) in elem_exs.iter().zip(elems) {
                    let elem = self.apply(elem);
                    self.nest(go, Goal::Inst(*e, &elem, left)).await?;
                }
                Ok(())
            }
            // Unboxed products articulate exactly like their boxed counterparts:
            // splice one fresh existential per field to ex's left, then instantiate
            // each against the corresponding field type. Reachable only when a field
            // is itself a polytype (a monomorphic unboxed value takes the is_mono
            // fast path above).
            Type::UnboxedTuple(elems) => {
                let elem_exs: Vec<u32> = elems.iter().map(|_| self.fresh_id()).collect();
                let tup = Type::UnboxedTuple(elem_exs.iter().map(|e| Type::Exist(*e)).collect());
                self.splice_solved(ex, &elem_exs, tup)?;
                for (e, elem) in elem_exs.iter().zip(elems) {
                    let elem = self.apply(elem);
                    self.nest(go, Goal::Inst(*e, &elem, left)).await?;
                }
                Ok(())
            }
            Type::UnboxedRecord(fields) => {
                let field_exs: Vec<u32> = fields.iter().map(|_| self.fresh_id()).collect();
                let rec = Type::UnboxedRecord(
                    fields
                        .iter()
                        .zip(&field_exs)
                        .map(|((n, _), e)| (*n, Type::Exist(*e)))
                        .collect(),
                );
                self.splice_solved(ex, &field_exs, rec)?;
                for (e, (_, t)) in field_exs.iter().zip(fields) {
                    let t = self.apply(t);
                    self.nest(go, Goal::Inst(*e, &t, left)).await?;
                }
                Ok(())
            }
            // A nullable articulates through one fresh existential for its element.
            Type::OrNull(elem) => {
                let elem_ex = self.fresh_id();
                let nul = Type::OrNull(Box::new(Type::Exist(elem_ex)));
                self.splice_solved(ex, &[elem_ex], nul)?;
                let elem = self.apply(elem);
                self.nest(go, Goal::Inst(elem_ex, &elem, left)).await
            }
            Type::Coeffect(inner, row) => {
                let inner_ex = self.fresh_id();
                let coeffect = Type::Coeffect(Box::new(Type::Exist(inner_ex)), row.clone());
                self.splice_solved(ex, &[inner_ex], coeffect)?;
                let inner = self.apply(inner);
                self.nest(go, Goal::Inst(inner_ex, &inner, left)).await
            }
            Type::Row(row) => {
                let row_ex = self.fresh_id();
                self.articulate_row_type(ex, row_ex)?;
                let row = self.apply_row(row);
                self.unify_row_on(go, &EffRow::Exist(row_ex), &row).await
            }
            Type::Forall(n, body) if left => {
                let sk = Sym::fresh_named(*n);
                let body = body.subst_var(*n, &Type::Var(sk));
                self.decl.ctx.push(Entry::Uni(sk));
                let body2 = self.apply(&body);
                self.nest(go, Goal::Inst(ex, &body2, true)).await?;
                self.drop_uni(sk)?;
                Ok(())
            }
            Type::Forall(n, body) => {
                let m = self.fresh_id();
                self.decl.ctx.push(Entry::Marker(m));
                let e = self.push_ex();
                let body = body.subst_var(*n, &Type::Exist(e));
                self.nest(go, Goal::Inst(ex, &body, false)).await?;
                self.drop_marker(m)?;
                Ok(())
            }
            Type::RowForall(n, body) if left => {
                let sk = Sym::fresh_named(*n);
                let body = body.subst_row_var(*n, &EffRow::Var(sk));
                self.decl.ctx.push(Entry::RowUni(sk));
                let body2 = self.apply(&body);
                self.nest(go, Goal::Inst(ex, &body2, true)).await?;
                self.drop_row_uni(sk)?;
                Ok(())
            }
            Type::RowForall(n, body) => {
                let m = self.fresh_id();
                self.decl.ctx.push(Entry::Marker(m));
                let r = self.push_ex_row();
                let body = body.subst_row_var(*n, &EffRow::Exist(r));
                self.nest(go, Goal::Inst(ex, &body, false)).await?;
                self.drop_marker(m)?;
                Ok(())
            }
            other => Err(TcErr::Fail(format!(
                "cannot instantiate ?{ex} to {}",
                other.show()
            ))),
        }
    }

    // Scoped-label row unification. To unify `l | rest1` with
    // another row, rewrite that row to expose `l` at its head, then unify the
    // tails. A bare existential tail absorbs any missing label by extending.
    async fn unify_row_on(&mut self, go: &mut Go<'_>, a: &EffRow, b: &EffRow) -> Result<(), TcErr> {
        // Rows are multisets: a label may legitimately repeat (this is what makes
        // `mask<E>` a typing rule, adding a second `E` an extra handler must
        // discharge). `unify_row` must therefore NOT collapse repeats -- doing so
        // would silently erase a mask's tunnelled copy. Zonk both sides and unify
        // structurally; the (rare) mechanical coincidences that used to be swept
        // here are removed at their source instead (see `dedup_row`).
        let (mut a, mut b) = (self.apply_row(a), self.apply_row(b));
        loop {
            let rests = match (&a, &b) {
                (EffRow::Empty, EffRow::Empty) => return Ok(()),
                (EffRow::Var(x), EffRow::Var(y)) if x == y => return Ok(()),
                (EffRow::Exist(x), EffRow::Exist(y)) if x == y => return Ok(()),
                // Two row existentials: solve the younger (further right in context)
                // to the older, so a solution only references entries to its left and
                // survives later truncation at a marker. Mirrors `inst`'s `Exist` arm.
                (EffRow::Exist(x), EffRow::Exist(y)) => {
                    // A caller may still hold a raw row that an enclosing scope has
                    // closed. Surface that as a precise row-scope diagnostic rather
                    // than replacing it with a coarse expected/got mismatch.
                    let xi = self
                        .index_ex_row(*x)
                        .ok_or_else(|| TcErr::Keep(ROW_ESCAPES_SCOPE.into()))?;
                    let yi = self
                        .index_ex_row(*y)
                        .ok_or_else(|| TcErr::Keep(ROW_ESCAPES_SCOPE.into()))?;
                    return if xi > yi {
                        self.solve_row(*x, &EffRow::Exist(*y))
                    } else {
                        self.solve_row(*y, &EffRow::Exist(*x))
                    };
                }
                (EffRow::Exist(x), other) | (other, EffRow::Exist(x)) => {
                    let mut fv = BTreeSet::new();
                    other.free_exist_row(&mut fv);
                    if fv.contains(x) {
                        return Err(TcErr::Fail("recursive effect row".into()));
                    }
                    return self.solve_row(*x, other);
                }
                (EffRow::Extend(l, rest1), _) => {
                    // Shared-tail guard: when both spines end in the same
                    // existential and `b` lacks `l` among its heads, no unifier
                    // exists; any solution of that one tail feeds the same labels
                    // to both sides, so the head difference can never be absorbed.
                    // Rewriting instead would splice `l` into the shared tail,
                    // regrow this row's own spine through it, and loop forever
                    // on the same mismatch, minting a fresh existential each round.
                    if let (EffRow::Exist(x), EffRow::Exist(y)) = (a.tail(), b.tail()) {
                        if x == y && !b.labels().iter().any(|w| w.name == l.name) {
                            return Err(TcErr::Fail(self.missing_effect(l)));
                        }
                    }
                    let rest2 = self.rewrite_row_on(go, &b, l).await?;
                    let r1 = self.apply_row(rest1);
                    let r2 = self.apply_row(&rest2);
                    (self.apply_row(&r1), self.apply_row(&r2))
                }
                (EffRow::Empty | EffRow::Var(_), EffRow::Extend(l, _)) => {
                    return Err(TcErr::Fail(self.missing_effect(l)));
                }
                (a, b) => {
                    return Err(TcErr::Fail(format!(
                        "effect mismatch: {} is not compatible with {}",
                        a.show(),
                        b.show()
                    )));
                }
            };
            (a, b) = rests;
        }
    }

    // Hoist `label` to the head of a row, returning the residual tail. Labels
    // match by effect name, then their instantiation arguments must unify, so
    // `Emit(Int)` never silently passes for `Emit(String)`. An existential
    // tail is solved to `label | fresh`, returning the fresh tail.
    async fn rewrite_row_on(
        &mut self,
        go: &mut Go<'_>,
        row: &EffRow,
        label: &Label,
    ) -> Result<EffRow, TcErr> {
        let (mut skipped, mut at) = (Vec::new(), row);
        let rest = loop {
            match at {
                EffRow::Extend(l, rest) if l.name == label.name => {
                    if l.args.len() != label.args.len() {
                        return Err(TcErr::Fail(format!(
                            "effect `{}` is not compatible with `{}`",
                            self.show_label(label),
                            self.show_label(l)
                        )));
                    }
                    for (x, y) in label.args.iter().zip(&l.args) {
                        let equated = self.equate_on(go, x, y).await;
                        equated.map_err(|e| self.instantiation_mismatch(e, label, l))?;
                    }
                    break (**rest).clone();
                }
                EffRow::Extend(l, rest) => {
                    skipped.push(l);
                    at = rest;
                }
                EffRow::Exist(alpha) => {
                    // Open the existential tail to `label | beta`, splicing the fresh
                    // `beta` in at `alpha`'s position so the solution references only
                    // entries to its left (mirrors `splice_solved` for type vars);
                    // appending `beta` would make `alpha` point right and strand it on
                    // a later truncation.
                    let beta = self.fresh_id();
                    self.splice_solved_row(
                        *alpha,
                        &[beta],
                        &EffRow::Extend(label.clone(), Box::new(EffRow::Exist(beta))),
                    )?;
                    break EffRow::Exist(beta);
                }
                EffRow::Empty | EffRow::Var(_) => {
                    return Err(TcErr::Fail(self.missing_effect(label)));
                }
            }
        };
        Ok(EffRow::over(&skipped, rest))
    }

    fn instantiation_mismatch(&self, e: TcErr, wanted: &Label, found: &Label) -> TcErr {
        e.or_fail(format!(
            "effect instantiation mismatch: `{}` is not compatible with `{}`",
            self.show_label(wanted),
            self.show_label(found)
        ))
    }

    // Add the effects of `eff` into the ambient obligation `cur_row` without
    // closing it. A closed tail is opened with a fresh existential first so the
    // accumulator stays extensible; `rewrite_row` matches an already-present
    // label rather than duplicating it; a flexible tail links into the ambient,
    // so a parameter's row variable propagates into the caller's row.
    pub(super) fn absorb_row(&mut self, eff: &EffRow) -> Result<(), TcErr> {
        let Some(scope) = &self.expr.cur_row else {
            return Ok(());
        };
        let cur_row = scope.tail;
        let prefix = scope.prefix.clone();
        let eff = self.apply_row(eff);
        if self.session.track_tooltips && !matches!(eff, EffRow::Empty) {
            self.decl.touched_tooltip_rows.insert(cur_row);
        }
        // A row that already refers to the ambient (a recursive self-call, or a
        // row already folded in) adds nothing and would only form a cycle.
        let mut fv = BTreeSet::new();
        eff.free_exist_row(&mut fv);
        if fv.contains(&cur_row) {
            return Ok(());
        }
        // Labels already in the ambient's fixed prefix need not be re-added,
        // but a parametric label's arguments must agree with the prefix's
        // instantiation before it is dropped: skipping by name alone let a
        // lambda body perform `Tag(String)` under an arrow annotated
        // `! {Tag(Int) | e}` unchecked (the named-function path errors through
        // `rewrite_row`'s argument equation; this is its prefix analogue).
        let eff = self.strip_prefix(&eff, &prefix)?;
        let opened = if matches!(eff.tail(), EffRow::Empty) {
            let fresh = self.push_ex_row();
            if self.session.track_tooltips {
                self.decl.tooltip_row_scaffolds.insert(fresh);
            }
            replace_tail(&eff, EffRow::Exist(fresh))
        } else {
            eff
        };
        let amb = EffRow::Exist(cur_row);
        self.unify_row(&opened, &amb)
    }

    // Drop the labels the fixed prefix already carries, equating a dropped
    // label's type arguments against the prefix's instantiation (first
    // name-match wins, mirroring `rewrite_row`). Labels not in the prefix pass
    // through for the tail unification in `absorb_row`.
    // The innermost label is equated first.
    fn strip_prefix(&mut self, r: &EffRow, prefix: &[Label]) -> Result<EffRow, TcErr> {
        let mut kept = Vec::new();
        for l in r.labels().into_iter().rev() {
            let Some(p) = prefix.iter().find(|p| p.name == l.name) else {
                kept.push(l);
                continue;
            };
            for (x, y) in l.args.iter().zip(&p.args) {
                self.equate(x, y)
                    .map_err(|e| self.instantiation_mismatch(e, l, p))?;
            }
        }
        kept.reverse();
        Ok(EffRow::over(&kept, r.tail().clone()))
    }

    // After a handler body accumulated into `body_row`, fold its row minus the
    // handled labels back into the enclosing ambient obligation, so a handled
    // effect vanishes from the surrounding function's row. One handler removes
    // exactly ONE occurrence of each handled effect (rows are multisets): a body
    // that performed the effect twice -- because a `mask` tunnelled a copy past
    // this handler -- keeps the surplus copy in the residual, demanding an
    // enclosing handler. Returns the effect names still live in that residual, so
    // the caller can decide operation-level discharge coherently with the row.
    pub(super) fn discharge_row(
        &mut self,
        body_row: u32,
        handled: &BTreeSet<Sym>,
    ) -> Result<BTreeSet<Sym>, TcErr> {
        let row = self.apply_row(&EffRow::Exist(body_row));
        let resid = without_labels_once(&row, handled);
        let live = resid.label_names();
        self.absorb_row(&resid)?;
        Ok(live)
    }

    // `discharge_row` for a handler that chose its body's tail: the residual is
    // held back rather than absorbed now. Absorbing it here would equate it with
    // the enclosing ambient, and every effect that ambient gains afterwards (the
    // handler's own clauses re-performing the handled effect, as `smap`'s
    // `emit(f(x))` does) would land in the action's row as a second copy.
    pub(super) fn discharge_row_deferred(
        &mut self,
        body_row: u32,
        handled: &BTreeSet<Sym>,
        span: Span,
    ) -> (BTreeSet<Sym>, EffRow) {
        let row = self.apply_row(&EffRow::Exist(body_row));
        let resid = without_labels_once(&row, handled);
        let live = resid.label_names();
        if let Some(scope) = &self.expr.cur_row {
            self.decl.pending_residuals.push(PendingResidual {
                row: resid.clone(),
                tail: scope.tail,
                prefix: scope.prefix.clone(),
                span,
            });
        }
        (live, resid)
    }

    // Join each held residual to the scope it left, once the declaration's body
    // has put everything it performs into that scope. A residual that is still a
    // bare tail joins the scope's open tail, after the labels the scope already
    // carries, which is what an annotated `! {X | e}` gives it. One that gained
    // labels meanwhile is absorbed as any other row is.
    pub(super) fn settle_residuals(&mut self) -> Result<(), TypeError> {
        for pending in mem::take(&mut self.decl.pending_residuals) {
            let row = self.apply_row(&pending.row);
            let ambient = self.apply_row(&EffRow::Exist(pending.tail));
            let joined = match (&row, ambient.tail()) {
                (EffRow::Exist(b), tail) if EffRow::Exist(*b) == *tail => Ok(()),
                (EffRow::Exist(_), tail) => {
                    let tail = tail.clone();
                    self.unify_row(&row, &tail)
                }
                _ => {
                    let saved = self.expr.cur_row.replace(RowScope {
                        tail: pending.tail,
                        prefix: pending.prefix,
                        expected: EffRow::Exist(pending.tail),
                        outer: Vec::new(),
                    });
                    let absorbed = self.absorb_row(&row);
                    self.expr.cur_row = saved;
                    absorbed
                }
            };
            joined.map_err(|e| e.at(pending.span))?;
        }
        Ok(())
    }

    // A row is missing `label`. When `label` is a scoped effect that leaked out
    // of its introducing scope (a named handler instance's private op, or a
    // `var` cell), name the escape route rather than the mangled label; the
    // unhandled-effect wall is exactly where such an escape is caught (see the
    // named-handler op-payload and `var`-through-call escape cases).
    pub(super) fn missing_effect(&self, label: &Label) -> String {
        match names::parse_scoped_escape(label.name.as_str()) {
            Some(ScopedEscape::NamedInstance { effect, instance }) => format!(
                "handler instance `{instance}` escapes its scope: a value here still performs \
                 `{instance}`'s `{effect}` operation after its handler is gone"
            ),
            Some(ScopedEscape::Var { name }) => format!(
                "`var {name}` escapes its block: a value here still uses `{name}` after its scope ends"
            ),
            None => format!("missing effect `{}`", self.show_label(label)),
        }
    }

    pub(super) fn show_label(&self, l: &Label) -> String {
        Label {
            name: l.name,
            args: l.args.iter().map(|a| self.apply(a)).collect(),
        }
        .show()
    }

    // Invariant compatibility: two types stand in an invariant argument position
    // (a non-`Array` nominal parameter, or a flexible application argument) and
    // must each subsume the other. Existential-versus-monotype pairs unify
    // directly through `inst` (the real unification path, single direction, no
    // residue), exactly as `equate` does. Every other pair is checked
    // transactionally: the solver context is snapshotted, both directions run,
    // and any failure restores the snapshot before propagating. That is the one
    // property this cannot share with `equate`'s structural fallback, whose
    // first `subtype` leaves its partial solution installed when the second
    // direction rejects. Invariance is a rejection path in source checking (it
    // exists to fail a program the covariant rule wrongly accepted), so a
    // half-applied solution leaking into a sibling constraint would be a silent
    // miscompile; the rollback keeps a rejection observationally clean. On
    // success both directions held, so the retained context is the same one a
    // single symmetric unification would have produced.
    async fn invariant_compat(&mut self, go: &mut Go<'_>, a: &Type, b: &Type) -> Result<(), TcErr> {
        let a = self.apply(a);
        let b = self.apply(b);
        if let Some(settled) = self.direct_inst(go, &a, &b).await {
            return settled;
        }
        // `next` (the fresh-id counter) is deliberately not restored: ids are
        // globally unique and monotonic, so skipping the ones a rolled-back
        // attempt minted strands nothing. Only the context entries carry solver
        // state that a failed direction could corrupt.
        let ctx = self.decl.ctx.clone();
        let row_ctx = self.expr.row_ctx.clone();
        let mut result = self.nest(go, Goal::Sub(Position::Exact, &a, &b)).await;
        if result.is_ok() {
            let a = self.apply(&a);
            let b = self.apply(&b);
            result = self.nest(go, Goal::Sub(Position::Exact, &b, &a)).await;
        }
        if result.is_err() {
            self.decl.ctx = ctx;
            self.expr.row_ctx = row_ctx;
        }
        result
    }

    // The pairs equality settles without mutual subsumption: one existential
    // twice (nothing to do), or an existential against a monotype it does not
    // occur in (one instantiation).
    async fn direct_inst(
        &mut self,
        go: &mut Go<'_>,
        a: &Type,
        b: &Type,
    ) -> Option<Result<(), TcErr>> {
        let goal = match (a, b) {
            (Type::Exist(x), Type::Exist(y)) if x == y => return Some(Ok(())),
            (Type::Exist(x), t) if t.is_mono() && !occurs_ex(*x, t) => Goal::Inst(*x, t, true),
            (t, Type::Exist(x)) if t.is_mono() && !occurs_ex(*x, t) => Goal::Inst(*x, t, false),
            _ => return None,
        };
        Some(self.nest(go, goal).await)
    }

    // Equality. Existential vs monotype unifies directly through inst, so the
    // solution direction is deterministic (younger existential solves toward the
    // older, as in inst). Polytypes keep mutual subsumption, the only definition
    // of type equality under DK.
    async fn equate_on(&mut self, go: &mut Go<'_>, a: &Type, b: &Type) -> Result<(), TcErr> {
        let a = self.apply(a);
        let b = self.apply(b);
        if let Some(settled) = self.direct_inst(go, &a, &b).await {
            return settled;
        }
        self.nest(go, Goal::Sub(Position::Boundary, &a, &b)).await?;
        let a = self.apply(&a);
        let b = self.apply(&b);
        self.nest(go, Goal::Sub(Position::Boundary, &b, &a)).await
    }
}

fn occurs_ex(v: u32, t: &Type) -> bool {
    let mut s = BTreeSet::new();
    t.free_exist(&mut s);
    s.contains(&v)
}

// Rebuild a row's label chain over a new tail (replacing whatever tail it had).
fn replace_tail(r: &EffRow, t: EffRow) -> EffRow {
    EffRow::over(&r.labels(), t)
}

// Collapse mechanically-coincident labels. Rows are multisets in general -- a
// repeated label is meaningful (a `mask`'s tunnelled copy) -- so this is NOT run
// blanket over every unification; it is the explicit deduplicating construction
// reached for at the one site that fabricates a *spurious* second copy: an op's
// own effect both listed in its parameter row and folded into the ambient tail
// that row's variable binds to (`bind_op_rows_to_ambient` splices the
// just-absorbed label back in via the tail). Drop every label whose (name, args)
// already appeared earlier in the spine, keeping the first occurrence and the
// tail. Assumes `r` is already zonked, so argument equality is structural: a
// label whose args merely differ (`Async(Int)` versus an unsolved `Async(?9)`)
// is kept, so a genuine two-instantiation reconciliation still routes through
// `rewrite_row`.
pub(super) fn dedup_row(r: &EffRow) -> EffRow {
    let mut kept: Vec<&Label> = Vec::new();
    for l in r.labels() {
        if !kept.contains(&l) {
            kept.push(l);
        }
    }
    EffRow::over(&kept, r.tail().clone())
}

// Drop at most ONE occurrence of each name in `names`, keeping every later copy
// and the tail. This is the multiset discharge: one handler cancels one copy of
// the effect it handles, so a doubled label (a `mask` tunnelled a copy past this
// handler) leaves its surplus behind for an enclosing handler. Walks head-first
// so the removed occurrence is the outermost; order is immaterial once the row
// is re-canonicalised.
pub(super) fn without_labels_once(r: &EffRow, names: &BTreeSet<Sym>) -> EffRow {
    let mut remaining = names.clone();
    let mut kept = r.labels();
    kept.retain(|l| !remaining.remove(&l.name));
    EffRow::over(&kept, r.tail().clone())
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::error::TypeError;
    use crate::parse::parse;
    use crate::resolve::resolve;
    use crate::stack_gate::{run, DEPTH};
    use crate::syntax::ast::{Core, Program};
    use crate::syntax::desugar::desugar;
    use crate::tc::session::Session;
    use crate::tc::Tc;

    // A bare Tc with empty environments, enough to drive row rewriting.
    fn tc<'a>(
        ctors: &'a BTreeMap<String, super::super::CtorInfo>,
        data: &'a BTreeMap<String, super::super::DataInfo>,
        eff_ops: &'a BTreeMap<String, super::super::EffOpInfo>,
        classes: &'a BTreeMap<Sym, super::super::ClassInfo>,
        instances: &'a BTreeMap<Sym, super::super::InstInfo>,
        inst_keys: &'a super::super::InstKeys,
        canonical: &'a super::super::Canon,
    ) -> Tc<'a> {
        Tc::new(
            Session {
                ctors,
                data,
                eff_ops,
                classes,
                instances,
                inst_keys,
                canonical,
                seeds: 0,
                track_tooltips: false,
                trace: None,
            },
            BTreeMap::new(),
        )
    }

    #[test]
    fn type_solutions_fail_closed_on_missing_or_forward_variables() {
        let ctors = BTreeMap::new();
        let data = BTreeMap::new();
        let eff_ops = BTreeMap::new();
        let classes = BTreeMap::new();
        let instances = BTreeMap::new();
        let inst_keys = BTreeMap::new();
        let canonical = BTreeMap::new();
        let mut t = tc(
            &ctors, &data, &eff_ops, &classes, &instances, &inst_keys, &canonical,
        );

        assert!(matches!(t.solve(41, Type::Int), Err(TcErr::Ice(_))));

        t.decl.ctx.push(Entry::Ex(1));
        t.decl.ctx.push(Entry::Ex(2));
        assert!(matches!(t.solve(1, Type::Exist(2)), Err(TcErr::Ice(_))));
        assert!(matches!(t.decl.ctx.first(), Some(Entry::Ex(1))));

        assert!(t.solve(1, Type::Int).is_ok(), "first solution is installed");
        assert!(matches!(t.solve(1, Type::Bool), Err(TcErr::Ice(_))));
        assert!(matches!(
            t.decl.ctx.first(),
            Some(Entry::Solved(1, Type::Int))
        ));
        assert!(
            t.solve_goal(UNIFY_NATIVE_DEPTH, Goal::Inst(1, &Type::Int, true))
                .is_ok(),
            "a stale constraint is checked against the installed solution"
        );
        assert!(matches!(
            t.solve_goal(UNIFY_NATIVE_DEPTH, Goal::Inst(1, &Type::Bool, true)),
            Err(TcErr::Fail(_))
        ));

        t.decl.ctx.push(Entry::ExRow(3));
        assert!(
            t.solve_row(3, &EffRow::Empty).is_ok(),
            "first row solution is installed"
        );
        assert!(matches!(
            t.solve_row(3, &EffRow::Var(Sym::from("e"))),
            Err(TcErr::Ice(_))
        ));
        assert!(matches!(
            t.decl.ctx.last(),
            Some(Entry::SolvedRow(3, EffRow::Empty))
        ));
    }

    #[test]
    fn row_solutions_rebase_younger_variables_before_markers() {
        let ctors = BTreeMap::new();
        let data = BTreeMap::new();
        let eff_ops = BTreeMap::new();
        let classes = BTreeMap::new();
        let instances = BTreeMap::new();
        let inst_keys = BTreeMap::new();
        let canonical = BTreeMap::new();
        let mut t = tc(
            &ctors, &data, &eff_ops, &classes, &instances, &inst_keys, &canonical,
        );

        let owner = t.push_ex_row();
        let marker = t.fresh_id();
        t.decl.ctx.push(Entry::Marker(marker));
        let young = t.push_ex();
        let cell = |arg| {
            EffRow::Extend(
                Label {
                    name: "Cell".into(),
                    args: vec![arg],
                },
                Box::new(EffRow::Empty),
            )
        };

        assert!(
            t.solve_row(owner, &cell(Type::Exist(young))).is_ok(),
            "row solution rebases its young type argument"
        );
        let solved = t.apply_row(&EffRow::Exist(owner));
        let mut live = BTreeSet::new();
        Type::Row(solved).free_exist(&mut live);
        assert_eq!(live.len(), 1, "one shared representative is retained");
        let representative = *live.first().unwrap();
        assert_ne!(representative, young);
        assert!(
            t.index_ex(representative).unwrap() < t.index_ex_row(owner).unwrap(),
            "the representative lives to the row owner's left"
        );
        assert!(
            t.drop_marker(marker).is_ok(),
            "dropping the instantiation scope leaves no dangling id"
        );

        let concrete = cell(Type::Con("List".into(), vec![Type::Int]));
        assert!(
            t.unify_row(&EffRow::Exist(owner), &concrete).is_ok(),
            "the representative remains available to the outer context"
        );
        assert_eq!(t.apply_row(&EffRow::Exist(owner)), concrete);

        // Repeated occurrences preserve sharing: one young id becomes one older
        // representative even when two labels mention it.
        t.decl.ctx.clear();
        t.next = 0;
        let owner = t.push_ex_row();
        let marker = t.fresh_id();
        t.decl.ctx.push(Entry::Marker(marker));
        let young = t.push_ex();
        let repeated = EffRow::Extend(
            Label {
                name: "First".into(),
                args: vec![Type::Exist(young)],
            },
            Box::new(EffRow::Extend(
                Label {
                    name: "Second".into(),
                    args: vec![Type::Exist(young), Type::Exist(young)],
                },
                Box::new(EffRow::Empty),
            )),
        );
        assert!(t.solve_row(owner, &repeated).is_ok());
        let mut live = BTreeSet::new();
        Type::Row(t.apply_row(&EffRow::Exist(owner))).free_exist(&mut live);
        assert_eq!(live.len(), 1);
        assert!(t.drop_marker(marker).is_ok());
    }

    #[test]
    fn type_solutions_cannot_recontaminate_rebased_rows() {
        let ctors = BTreeMap::new();
        let data = BTreeMap::new();
        let eff_ops = BTreeMap::new();
        let classes = BTreeMap::new();
        let instances = BTreeMap::new();
        let inst_keys = BTreeMap::new();
        let canonical = BTreeMap::new();
        let mut t = tc(
            &ctors, &data, &eff_ops, &classes, &instances, &inst_keys, &canonical,
        );

        // A row may retain an older type variable which is solved only later.
        // That later type solution must not smuggle a marker-local row back into
        // the surviving row through the older representative.
        let proxy = t.push_ex();
        let owner = t.push_ex_row();
        let cell = EffRow::Extend(
            Label {
                name: "Cell".into(),
                args: vec![Type::Exist(proxy)],
            },
            Box::new(EffRow::Empty),
        );
        assert!(t.solve_row(owner, &cell).is_ok());
        let marker = t.fresh_id();
        t.decl.ctx.push(Entry::Marker(marker));
        let young_row = t.push_ex_row();
        let callback = Type::Fun(Vec::new(), EffRow::Exist(young_row), Box::new(Type::Unit));
        assert!(t.equate(&Type::Exist(proxy), &callback).is_ok());
        assert!(t.drop_marker(marker).is_ok());
        assert!(t.index_ex_row(young_row).is_none());
        let applied = Type::Row(t.apply_row(&EffRow::Exist(owner)));
        let mut rows = BTreeSet::new();
        applied.free_exist_row(&mut rows);
        assert!(!rows.contains(&young_row));
        assert!(rows.iter().all(|row| t.index_ex_row(*row).is_some()));

        // Direct row types and rows nested under coeffects need their own
        // structural articulation paths once the mono fast path rejects a
        // forward row reference.
        t.decl.ctx.clear();
        t.next = 0;
        let value = t.push_ex();
        let marker = t.fresh_id();
        t.decl.ctx.push(Entry::Marker(marker));
        let young_row = t.push_ex_row();
        assert!(t
            .equate(&Type::Exist(value), &Type::Row(EffRow::Exist(young_row)),)
            .is_ok());
        assert!(t.drop_marker(marker).is_ok());
        let applied = t.apply(&Type::Exist(value));
        let mut rows = BTreeSet::new();
        applied.free_exist_row(&mut rows);
        assert!(!rows.contains(&young_row));
        assert!(rows.iter().all(|row| t.index_ex_row(*row).is_some()));

        t.decl.ctx.clear();
        t.next = 0;
        let value = t.push_ex();
        let marker = t.fresh_id();
        t.decl.ctx.push(Entry::Marker(marker));
        let young_row = t.push_ex_row();
        let once = CoeffectRow::new(&["once"]).unwrap();
        let coeffect = Type::Coeffect(
            Box::new(Type::Fun(
                Vec::new(),
                EffRow::Exist(young_row),
                Box::new(Type::Unit),
            )),
            once,
        );
        assert!(t.equate(&Type::Exist(value), &coeffect).is_ok());
        assert!(t.drop_marker(marker).is_ok());
        let applied = t.apply(&Type::Exist(value));
        let mut rows = BTreeSet::new();
        applied.free_exist_row(&mut rows);
        assert!(!rows.contains(&young_row));
        assert!(rows.iter().all(|row| t.index_ex_row(*row).is_some()));
    }

    #[test]
    fn row_solution_rebasing_is_nested_and_fail_closed() {
        let ctors = BTreeMap::new();
        let data = BTreeMap::new();
        let eff_ops = BTreeMap::new();
        let classes = BTreeMap::new();
        let instances = BTreeMap::new();
        let inst_keys = BTreeMap::new();
        let canonical = BTreeMap::new();
        let mut t = tc(
            &ctors, &data, &eff_ops, &classes, &instances, &inst_keys, &canonical,
        );

        let owner = t.push_ex_row();
        let marker = t.fresh_id();
        t.decl.ctx.push(Entry::Marker(marker));
        let young_ty = t.push_ex();
        let young_row = t.push_ex_row();
        let once = CoeffectRow::new(&["once"]).unwrap();
        let nested = EffRow::Extend(
            Label {
                name: "Nested".into(),
                args: vec![
                    Type::Coeffect(Box::new(Type::Exist(young_ty)), once),
                    Type::Fun(
                        Vec::new(),
                        EffRow::Exist(young_row),
                        Box::new(Type::Row(EffRow::Exist(young_row))),
                    ),
                ],
            },
            Box::new(EffRow::Empty),
        );
        assert!(
            t.solve_row(owner, &nested).is_ok(),
            "rebasing traverses coeffects, functions, and nested rows"
        );
        let solved = Type::Row(t.apply_row(&EffRow::Exist(owner)));
        let mut types = BTreeSet::new();
        solved.free_exist(&mut types);
        let mut rows = BTreeSet::new();
        solved.free_exist_row(&mut rows);
        assert_eq!(types.len(), 1);
        assert_eq!(rows.len(), 1);
        assert!(!types.contains(&young_ty));
        assert!(!rows.contains(&young_row));
        assert!(t.drop_marker(marker).is_ok());

        // Rigid variables and recursive owner occurrences cannot be lowered to
        // flexible proxies, and every refusal happens before the owner mutates.
        t.decl.ctx.clear();
        t.next = 0;
        let owner = t.push_ex_row();
        let sk = Sym::fresh_named("a".into());
        t.decl.ctx.push(Entry::Uni(sk));
        let captures_type = EffRow::Extend(
            Label {
                name: "Capture".into(),
                args: vec![Type::Var(sk)],
            },
            Box::new(EffRow::Empty),
        );
        assert!(matches!(
            t.solve_row(owner, &captures_type),
            Err(TcErr::Keep(_))
        ));
        assert!(matches!(t.decl.ctx.first(), Some(Entry::ExRow(v)) if *v == owner));

        t.decl.ctx.clear();
        t.next = 0;
        let owner = t.push_ex_row();
        let sk = Sym::fresh_named("e".into());
        t.decl.ctx.push(Entry::RowUni(sk));
        let captures_row = EffRow::Extend(
            Label {
                name: "Capture".into(),
                args: vec![Type::Row(EffRow::Var(sk))],
            },
            Box::new(EffRow::Empty),
        );
        assert!(matches!(
            t.solve_row(owner, &captures_row),
            Err(TcErr::Keep(_))
        ));
        assert!(matches!(t.decl.ctx.first(), Some(Entry::ExRow(v)) if *v == owner));

        t.decl.ctx.clear();
        t.next = 0;
        let owner = t.push_ex_row();
        let recursive = EffRow::Extend(
            Label {
                name: "Recursive".into(),
                args: vec![Type::Row(EffRow::Exist(owner))],
            },
            Box::new(EffRow::Empty),
        );
        assert!(matches!(
            t.solve_row(owner, &recursive),
            Err(TcErr::Fail(_))
        ));

        // The release-active marker audit catches a corrupt work-doer at the
        // boundary, rather than allowing a later lookup to report E9998.
        t.decl.ctx.clear();
        t.next = 0;
        let owner = t.push_ex_row();
        let marker = t.fresh_id();
        t.decl.ctx.push(Entry::Marker(marker));
        let young = t.push_ex();
        t.decl.ctx.solve(
            0,
            Entry::SolvedRow(
                owner,
                EffRow::Extend(
                    Label {
                        name: "Broken".into(),
                        args: vec![Type::Exist(young)],
                    },
                    Box::new(EffRow::Empty),
                ),
            ),
        );
        assert!(matches!(t.drop_marker(marker), Err(TcErr::Ice(_))));
    }

    // occurs_ex must look through every type former so subsume refuses to solve
    // an existential against a type that mentions it (an infinite type).
    #[test]
    fn occurs_ex_sees_nested_existentials() {
        let buried = Type::Fun(
            vec![Type::Con(
                "Box".into(),
                vec![Type::Tuple(vec![Type::Exist(7)])],
            )],
            EffRow::singleton("IO"),
            Box::new(Type::Int),
        );
        assert!(occurs_ex(7, &buried));
        assert!(!occurs_ex(8, &buried));

        // Existentials hiding in a row label's instantiation args count too.
        let in_row = Type::Fun(
            Vec::new(),
            EffRow::Extend(
                Label {
                    name: "Emit".into(),
                    args: vec![Type::Exist(3)],
                },
                Box::new(EffRow::Empty),
            ),
            Box::new(Type::Unit),
        );
        assert!(occurs_ex(3, &in_row));
        assert!(!occurs_ex(7, &in_row));
    }

    // rewrite_row hoists a label out of a row no matter where it sits, leaving
    // the same residual tail. Effect rows therefore unify up to permutation.
    #[test]
    fn rewrite_row_is_order_insensitive() {
        let ctors = BTreeMap::new();
        let data = BTreeMap::new();
        let eff_ops = BTreeMap::new();
        let classes = BTreeMap::new();
        let instances = BTreeMap::new();
        let inst_keys = BTreeMap::new();
        let canonical = BTreeMap::new();
        let mut t = tc(
            &ctors, &data, &eff_ops, &classes, &instances, &inst_keys, &canonical,
        );

        let io = Label::bare("IO");
        let head = |a: &str, b: &str| {
            EffRow::Extend(
                Label::bare(a),
                Box::new(EffRow::Extend(Label::bare(b), Box::new(EffRow::Empty))),
            )
        };

        let unwrap = |r: Result<EffRow, TcErr>| match r {
            Ok(row) => row,
            Err(TcErr::Fail(m) | TcErr::Keep(m) | TcErr::Ice(m)) => {
                panic!("rewrite_row failed: {m}")
            }
        };
        let from_front = unwrap(t.rewrite_row(&head("IO", "Emit"), &io));
        let from_back = unwrap(t.rewrite_row(&head("Emit", "IO"), &io));
        assert_eq!(from_front, EffRow::singleton("Emit"));
        assert_eq!(from_front, from_back);
    }

    // The type layer's only multiplicity rule is delegation, via `check_mult`: a
    // `@ once` value (level 1) may not fill a `@ many` slot (level 0). It never
    // counts how many times a value is used, so it is not, and cannot be, the
    // authority for direct reuse. `mult_level` reads the row purely as a level.
    #[test]
    fn multiplicity_check_in_types_guards_delegation_not_reuse() {
        // The one rejected pairing: a once-value handed to a many-context.
        assert!(check_mult(1, 0).is_err());
        // Every other pairing fits; none of these count uses.
        assert!(check_mult(0, 0).is_ok());
        assert!(check_mult(0, 1).is_ok());
        assert!(check_mult(1, 1).is_ok());

        let once = CoeffectRow::new(&["once"]).unwrap();
        let many = CoeffectRow::new(&["many"]).unwrap();
        assert_eq!(mult_level(&once), 1);
        assert_eq!(mult_level(&many), 0);
    }

    // Every level of a comparison keeps a resolved copy of its own subtree, so
    // the nesting is far past what the native stack held and no further.
    const UNIFIED_DEPTH: usize = DEPTH / 16;

    // Nests through every position the unifier descends: a nullable element,
    // a tuple field, a function result and a function parameter.
    fn deep(leaf: Type) -> Type {
        (0..UNIFIED_DEPTH).fold(leaf, |inner, level| match level % 4 {
            0 => Type::OrNull(Box::new(inner)),
            1 => Type::Tuple(vec![Type::Int, inner]),
            2 => Type::Fun(vec![Type::Bool], EffRow::Empty, Box::new(inner)),
            _ => Type::Fun(vec![inner], EffRow::Empty, Box::new(Type::Unit)),
        })
    }

    #[test]
    fn deep_types_unify_on_a_small_stack() {
        run(|| {
            let ctors = BTreeMap::new();
            let data = BTreeMap::new();
            let eff_ops = BTreeMap::new();
            let classes = BTreeMap::new();
            let instances = BTreeMap::new();
            let inst_keys = BTreeMap::new();
            let canonical = BTreeMap::new();
            let mut t = tc(
                &ctors, &data, &eff_ops, &classes, &instances, &inst_keys, &canonical,
            );
            let state = |arg| {
                let args = vec![arg];
                let name = Sym::from("State");
                Type::Row(EffRow::Extend(
                    Label { name, args },
                    Box::new(EffRow::Empty),
                ))
            };
            let (element, whole) = (t.push_ex(), t.push_ex());
            let solved = deep(state(Type::Int));
            assert!(t
                .equate(&deep(state(Type::Exist(element))), &solved)
                .is_ok());
            assert_eq!(t.apply(&Type::Exist(element)), Type::Int);
            // A polytype leaf sends the existential through every articulation
            // before the rigid variable is refused.
            let binder = Sym::from("a");
            let poly = deep(Type::Forall(binder, Box::new(Type::Var(binder))));
            assert!(matches!(
                t.subtype(&Type::Exist(whole), &poly),
                Err(TcErr::Fail(_))
            ));
        });
    }

    fn desugared(src: &str) -> Result<Program<Core>, TypeError> {
        let surface = parse(src).expect("parse once fixture").program;
        let resolved = resolve(surface).expect("resolve once fixture");
        desugar(resolved)
    }

    // Direct reuse of a `@ once` closure parameter is caught by the linear-use
    // pass, and that pass is the sole authority: it runs in desugaring, before the
    // type checker, so the program is rejected with the linear-use code (E6059)
    // rather than any type error. The type checker's call rule deliberately strips
    // the multiplicity and never counts uses, so removing this pass would leave the
    // contract unenforced. A single direct use is left untouched.
    #[test]
    fn linear_use_pass_is_the_sole_authority_for_once_reuse() {
        let reuse = "fn f(g : ((Int) -> Int) @ once) : Int = g(1) + g(2)\n";
        assert_eq!(
            desugared(reuse).expect_err("reuse must be rejected").code(),
            Some("E6059"),
        );

        let single = "fn f(g : ((Int) -> Int) @ once, x : Int) : Int = g(x)\n";
        assert!(
            desugared(single).is_ok(),
            "a single direct use of a `@ once` closure must pass the linear-use pass"
        );
    }
}
