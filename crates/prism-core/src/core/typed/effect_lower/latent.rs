//! Typed latent-effect analysis: which ops each function can still perform.
//!
//! Mask depth is explicit: a `MaskOp { id, depth }` means `depth` handlers of
//! the op's effect must still be skipped. A handler removes its ops at depth 0
//! and peels one level off deeper ones; a mask pushes its ops one level down.
//! The per-function sets are the least fixpoint over the call graph, so
//! termination is structural.

use prism_common::worklist::{Descend, Stack, Stk};
use std::collections::{BTreeMap, BTreeSet};

use prism_common::sym::Sym;

use super::super::{
    CoreType, TypedComp, TypedCompKind, TypedCoreFn, TypedHandler, TypedValue, TypedValueKind,
};

/// Hard ceiling on the mask depth the analysis will track. A real program's
/// depth is bounded by its syntactic mask nesting along a call path (each
/// level demands one more enclosing handler, so the row typing keeps it
/// small), but the least fixpoint threads a callee's set back through its own
/// `Mask` nodes, and a call cycle that re-masked its own latent op would mint
/// a new depth every round and never stabilize. Refusing loudly turns that
/// hang into a reportable compiler fault.
const MAX_MASK_DEPTH: u32 = 512;

/// A latent op with the mask depth at which it is in flight.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct MaskOp {
    pub id: Sym,
    pub depth: u32,
}

/// Per-function set of effect ops still latent in a body.
pub type Latent = BTreeMap<Sym, BTreeSet<MaskOp>>;

/// The latent map: each function's ops plus those latent in its callees, as a
/// least fixpoint over the call graph.
#[must_use]
pub fn latent_map(fns: &[TypedCoreFn]) -> Latent {
    let seed: Latent = fns.iter().map(|f| (f.name(), BTreeSet::new())).collect();
    let bodies: BTreeMap<Sym, &TypedComp> = fns.iter().map(|f| (f.name(), f.body())).collect();
    prism_common::fixpoint::least_fixpoint(seed, |name, cur| {
        let mut s = BTreeSet::new();
        latent(bodies[name], cur, &mut s);
        s
    })
}

/// The ops `c` can still perform in its enclosing context.
///
/// # Panics
/// When a mask ladder exceeds `MAX_MASK_DEPTH`, the signature of a call
/// cycle re-masking its own latent op (see the assert for the reasoning).
pub fn latent(c: &TypedComp, fl: &Latent, out: &mut BTreeSet<MaskOp>) {
    Stack::new()
        .enter(|stk| latent_step(stk, c, fl, out))
        .finish();
}
async fn latent_step(stk: &mut Stk, c: &TypedComp, fl: &Latent, out: &mut BTreeSet<MaskOp>) {
    // A thunk answering with an effect cell is forced by a driver with
    // nothing in hand, so its body runs on the evidence in scope where it was
    // built: what it performs is the enclosing function's.
    let mut cells = Vec::new();
    super::walk::each_value(c, &mut |value| cell_bodies(value, &mut cells));
    for body in cells {
        stk.descend(|stk| latent_step(stk, body, fl, out)).await;
    }
    match c.kind() {
        TypedCompKind::Do { operation, .. } => {
            out.insert(MaskOp {
                id: *operation,
                depth: 0,
            });
        }
        TypedCompKind::Call { callee, .. } => {
            if let Some(s) = fl.get(callee) {
                out.extend(s.iter().copied());
            }
        }
        TypedCompKind::Bind(m, _, n) => {
            stk.descend(|stk| latent_step(stk, m, fl, out)).await;
            stk.descend(|stk| latent_step(stk, n, fl, out)).await;
        }
        TypedCompKind::If(_, t, e) => {
            stk.descend(|stk| latent_step(stk, t, fl, out)).await;
            stk.descend(|stk| latent_step(stk, e, fl, out)).await;
        }
        TypedCompKind::Case(_, arms) => {
            for (_, b) in arms {
                stk.descend(|stk| latent_step(stk, b, fl, out)).await;
            }
        }
        TypedCompKind::App { callee, .. } => {
            stk.descend(|stk| latent_step(stk, callee, fl, out)).await;
        }
        TypedCompKind::Handle {
            body,
            return_body,
            finally_body,
            ops,
            ..
        } => {
            stk.descend(|stk| handle_escapes_step(stk, body, return_body.as_deref(), ops, fl, out))
                .await;
            if let Some(cleanup) = finally_body {
                stk.descend(|stk| latent_step(stk, cleanup, fl, out)).await;
            }
        }
        TypedCompKind::Mask(ops, body) => {
            let mut inner = BTreeSet::new();
            stk.descend(|stk| latent_step(stk, body, fl, &mut inner))
                .await;
            out.extend(inner.into_iter().map(|l| {
                if ops.contains(&l.id) {
                    assert!(
                        l.depth < MAX_MASK_DEPTH,
                        "latent mask depth exceeded {MAX_MASK_DEPTH} for op {}: \
                         a call cycle is re-masking its own latent op",
                        l.id
                    );
                    MaskOp {
                        id: l.id,
                        depth: l.depth + 1,
                    }
                } else {
                    l
                }
            }));
        }
        _ => {}
    }
}

/// The bodies of the effect-cell thunks a value holds, through the bridges
/// and aggregates it is built from. A lambda's body is the lambda's, so the
/// evidence it reads is the scope's whatever its parameters are.
fn cell_bodies<'a>(value: &'a TypedValue, out: &mut Vec<&'a TypedComp>) {
    let mut pending = vec![value];
    while let Some(v) = pending.pop() {
        match v.kind() {
            TypedValueKind::Thunk(body) => {
                if let CoreType::Thunk(sig) = v.ty() {
                    if super::abi::answers_with_effect_cell(sig.result()) {
                        out.push(match body.kind() {
                            TypedCompKind::Lam(_, inner) => inner,
                            _ => body,
                        });
                    }
                }
            }
            TypedValueKind::Reinterpret(inner)
            | TypedValueKind::LoweredRepr { value: inner, .. }
            | TypedValueKind::NewtypeRepr { value: inner, .. } => pending.push(inner),
            TypedValueKind::Ctor { fields, .. }
            | TypedValueKind::Tuple(fields)
            | TypedValueKind::UnboxedTuple(fields) => pending.extend(fields.iter().rev()),
            TypedValueKind::UnboxedRecord(fields) => {
                pending.extend(fields.iter().rev().map(|(_, v)| v));
            }
            _ => {}
        }
    }
}

/// The escape set of a `handle`: every op its evaluation can still perform in
/// the enclosing context.
///
/// Ops the handler catches are removed at depth 0 (a masked occurrence peels
/// one level instead). The return and op clauses run in the enclosing context,
/// not under the handler, so their latents flow out unmasked: a clause
/// re-performing this handler's own op escapes outward exactly like a foreign
/// op.
// The escape set contributed by the handled action alone: `latent(body)` with
// the handler's own ops removed at depth 0 (a masked occurrence peels one level
// instead). This is the whole escape set the compatibility warning diagnostic
// looks at; the clause and return-body contributions handle_escapes adds are for
// convention planning, not that diagnostic.
pub fn body_escapes(body: &TypedComp, ops: &TypedHandler, fl: &Latent, out: &mut BTreeSet<MaskOp>) {
    Stack::new()
        .enter(|stk| body_escapes_step(stk, body, ops, fl, out))
        .finish();
}
async fn body_escapes_step(
    stk: &mut Stk,
    body: &TypedComp,
    ops: &TypedHandler,
    fl: &Latent,
    out: &mut BTreeSet<MaskOp>,
) {
    let mut inner = BTreeSet::new();
    stk.descend(|stk| latent_step(stk, body, fl, &mut inner))
        .await;
    for op in ops.arms() {
        inner.remove(&MaskOp {
            id: op.name(),
            depth: 0,
        });
    }
    out.extend(inner.into_iter().map(|l| {
        if ops.arms().iter().any(|op| op.name() == l.id) {
            MaskOp {
                id: l.id,
                depth: l.depth - 1,
            }
        } else {
            l
        }
    }));
}

async fn handle_escapes_step(
    stk: &mut Stk,
    body: &TypedComp,
    return_body: Option<&TypedComp>,
    ops: &TypedHandler,
    fl: &Latent,
    out: &mut BTreeSet<MaskOp>,
) {
    stk.descend(|stk| body_escapes_step(stk, body, ops, fl, out))
        .await;
    if let Some(rb) = return_body {
        stk.descend(|stk| latent_step(stk, rb, fl, out)).await;
    }
    for op in ops.arms() {
        // A parameter-passing clause returns a transformer thunk the handler
        // driver then applies, so the ops it re-performs are latent here, not
        // hidden behind the thunk.
        match op.body().kind() {
            TypedCompKind::Return(v) => {
                if let Some(inner) = thunk_body(v) {
                    let target = match inner.kind() {
                        TypedCompKind::Lam(_, b) => b.as_ref(),
                        _ => inner,
                    };
                    stk.descend(|stk| latent_step(stk, target, fl, out)).await;
                } else {
                    stk.descend(|stk| latent_step(stk, op.body(), fl, out))
                        .await;
                }
            }
            _ => {
                stk.descend(|stk| latent_step(stk, op.body(), fl, out))
                    .await;
            }
        }
    }
}

// The computation under a thunk value, looking through representation
// wrappers that do not change thunk flow.
fn thunk_body(v: &TypedValue) -> Option<&TypedComp> {
    match &super::peel(v).kind {
        TypedValueKind::Thunk(c) => Some(c),
        _ => None,
    }
}
