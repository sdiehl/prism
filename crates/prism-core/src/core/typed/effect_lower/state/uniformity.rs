//! Producer coincidence, fold uniformity, and escape analysis.

use std::borrow::Cow;

use prism_common::worklist::{Descend, Stack, Stk};
use prism_syntax::names::{is_var_op, ENTRY_POINT};

use crate::core::effect_shape::preserving_read;

use super::super::walk::each_subcomp;
use super::super::{latent, peel, walk};
use super::judgment::{judge_arms, judge_handle, ClauseClass, HandleClass};
use super::mono::carrier_rows;
use super::{
    collect_ops, flow, free_comp_vars, name_ambient, pins, plan_producer, BTreeMap, BTreeSet,
    CoreType, EarlyExitMode, EffRow, FoldAKind, FoldPlan, Latent, Loc, Sig, StateAnalysis,
    StateAnswerMode, Sym, ThunkFlow, Type, TypedBinder, TypedComp, TypedCompKind, TypedCoreFn,
    TypedHandleOp, TypedPattern, TypedValue, TypedValueKind, VerifyEnv,
};

/// The eligibility prologue: a program can fuse only if it lets nothing latent
/// escape untrackably, keeps `main`'s row closed, and installs
/// at least one handler.
///
/// Returns the program's handles for the caller's own per-handler shape check.
///
/// # Errors
///
/// The guard that failed, in words a plan artifact can carry.
pub(super) fn fusion_handles<'a>(
    fns: &'a [TypedCoreFn],
    latent: &Latent,
) -> Result<Vec<&'a TypedComp>, String> {
    if let Some(escaped) = latent.get(&Sym::new(ENTRY_POINT)).filter(|s| !s.is_empty()) {
        let names: Vec<String> = escaped.iter().map(|m| format!("`{}`", m.id)).collect();
        return Err(format!(
            "the entry point performs an operation no handler discharges: {}",
            names.join(", ")
        ));
    }
    let mut handles = Vec::new();
    for f in fns {
        find_handles(f.body(), &mut handles);
    }

    Ok(handles)
}

fn find_handles<'a>(c: &'a TypedComp, out: &mut Vec<&'a TypedComp>) {
    // `Visit` hooks cannot retain node borrows, so this query uses an explicit
    // worklist while it returns the original handle nodes to its callers.
    let mut pending = vec![c];
    while let Some(comp) = pending.pop() {
        if matches!(comp.kind(), TypedCompKind::Handle { .. }) {
            out.push(comp);
        }
        let start = pending.len();
        walk::each_subterm(comp, &mut |child| pending.push(child));
        pending[start..].reverse();
    }
}

/// The function each handle of [`fusion_handles`] sits in, in that order.
fn handle_owners(fns: &[TypedCoreFn]) -> Vec<&TypedCoreFn> {
    let mut owners = Vec::new();
    for f in fns {
        let mut found = Vec::new();
        find_handles(f.body(), &mut found);
        owners.extend(std::iter::repeat_n(f, found.len()));
    }
    owners
}

/// The aborts the threaded convention has no room for, which are reified
/// instead: an abort arm's clause answers with one done payload, and a scope
/// steps over one payload type, so a scope reaching two aborts cannot thread
/// both. An aborting handle inside a producer that threads an accumulator past
/// it has the same problem from the other side: the accumulator would have to
/// survive the abort, and a step has no room for it beside the payload, so
/// the operations that accumulator is threaded for are reified too.
///
/// Only aborts answered by a handler of direct arms are counted. A fold's
/// stopping arm takes the accumulator and answers the fold itself, so it has
/// the room it needs.
fn crowded_aborts(
    owners: &[&TypedCoreFn],
    arms: &[Vec<(Sym, ClauseClass)>],
    reach: &[BTreeSet<Sym>],
    stateful: &BTreeSet<Sym>,
    latent: &Latent,
) -> BTreeSet<Sym> {
    let direct_aborts: BTreeSet<Sym> = arms
        .iter()
        .filter(|arms| {
            arms.iter()
                .all(|(_, class)| matches!(class, ClauseClass::Direct(_) | ClauseClass::Abort))
        })
        .flatten()
        .filter(|(_, class)| *class == ClauseClass::Abort)
        .map(|(op, _)| *op)
        .collect();
    let latent_in = |f: &TypedCoreFn| -> BTreeSet<Sym> {
        latent
            .get(&f.name())
            .map_or_default(|s| s.iter().map(|m| m.id).collect())
    };
    let mut crowded = BTreeSet::new();
    for ((owner, arms), reach) in owners.iter().zip(arms).zip(reach) {
        let reached = reach & &direct_aborts;
        // A value-producing fold pairs its accumulator with the resumed
        // value. An escaping abort must discard the pending fold entirely.
        // Reifying the abort promotes its enclosing fold to the same queue.
        let paired = arms
            .iter()
            .any(|(op, class)| *class == ClauseClass::Fold(FoldAKind::Value) && reach.contains(op));
        if reached.len() > 1 || paired {
            crowded.extend(reached);
        }
        let escaping = latent_in(owner);
        let own = &escaping & &direct_aborts;
        if own.len() > 1 {
            crowded.extend(own);
        }
        let own_aborts: BTreeSet<Sym> = arms
            .iter()
            .filter(|(op, class)| *class == ClauseClass::Abort && direct_aborts.contains(op))
            .map(|(op, _)| *op)
            .collect();
        // The accumulator threaded past the handle cannot survive the abort
        // in a step, so the operations it is threaded for are reified with
        // the abort: the fold that answers them then drives the same cells.
        let threaded_past = &escaping & stateful;
        if !own_aborts.is_empty() && !threaded_past.is_empty() {
            crowded.extend(own_aborts);
            crowded.extend(threaded_past);
        }
    }
    crowded
}

/// The operations a handler of direct clauses answers where a fold elsewhere
/// pins the accumulator to a type of its own. A direct clause takes no
/// accumulator, so such a handler consumes the scope under it with a unit
/// state, and it has no seed of the pinned type to offer instead: the same
/// operation has two shapes in two handles, and the threaded plan records one.
/// The handler drives cells instead, where each handle answers its own
/// performs.
fn pinned_consumers(
    arms: &[Vec<(Sym, ClauseClass)>],
    stateful: &BTreeSet<Sym>,
    env: &VerifyEnv,
) -> BTreeSet<Sym> {
    let unit = CoreType::Source(Type::Unit);
    let pinned: BTreeSet<Sym> = arms
        .iter()
        .flatten()
        .filter(|(op, class)| {
            *class == ClauseClass::Fold(FoldAKind::Acc)
                && env.operation(*op).is_some_and(|o| *o.result() != unit)
        })
        .map(|(op, _)| *op)
        .collect();
    arms.iter()
        .filter(|arms| {
            arms.iter()
                .all(|(_, class)| matches!(class, ClauseClass::Direct(_)))
                && arms.iter().any(|(op, _)| pinned.contains(op))
        })
        .flatten()
        .map(|(op, _)| *op)
        .filter(|op| stateful.contains(op))
        .collect()
}

/// The operations whose payload carries an arrow: a callback the clause
/// receives as a value and forces where it likes, possibly under a handler
/// it installs again. A threaded clause would read that callback at one
/// widened convention while its perform site, and any store that keeps it,
/// spell their own; as cells the callback is a closure like any other.
fn arrow_payloads(ops: &BTreeSet<Sym>, env: &VerifyEnv) -> BTreeSet<Sym> {
    fn arrow(ty: &Type) -> bool {
        let mut pending = vec![ty];
        while let Some(ty) = pending.pop() {
            match ty {
                Type::Fun(..) => return true,
                Type::Con(_, parts) | Type::Tuple(parts) => pending.extend(parts),
                _ => {}
            }
        }
        false
    }
    ops.iter()
        .copied()
        .filter(|op| {
            env.operation(*op).is_some_and(|sig| {
                sig.params().iter().any(|p| match p {
                    CoreType::Source(ty) => arrow(ty),
                    CoreType::Thunk(_) | CoreType::Function(_) => true,
                    _ => false,
                })
            })
        })
        .collect()
}

/// Which handles run under a reified operation, and the closure of the
/// operations that reifies.
///
/// A handle whose body or clauses reach a reified operation runs inside cells,
/// so it is answered by a driver over cells rather than threaded state, and the
/// operations it handles are reified in turn, as are the operations its clauses
/// perform: a driver's clause runs as cells code, and an operation it performs
/// must be answered as cells too. The closure stops where no handle reaches
/// the set.
///
/// A direct clause takes no accumulator, so one that performs an operation the
/// fold threads as state has nothing to hand that operation: it needs the rest
/// of its performer as a value after all, and its operation seeds the set.
fn promoted_handles(
    fns: &[TypedCoreFn],
    producers: &[BTreeSet<Sym>],
    handles: &[&TypedComp],
    owners: &[&TypedCoreFn],
    arms: &[Vec<(Sym, ClauseClass)>],
    ops: &BTreeSet<Sym>,
    analysis: &StateAnalysis<'_>,
) -> (Vec<bool>, BTreeSet<Sym>) {
    let StateAnalysis {
        latent, flow, env, ..
    } = analysis;
    let stateful: BTreeSet<Sym> = arms
        .iter()
        .flatten()
        .filter(|(_, class)| matches!(class, ClauseClass::Fold(_) | ClauseClass::Take))
        .map(|(op, _)| *op)
        .collect();
    // What each handle's clauses perform themselves, among the fold's
    // operations, by clause; a thunk the clause forces counts as the clause.
    let performs: Vec<BTreeMap<Sym, BTreeSet<Sym>>> = handles
        .iter()
        .zip(owners)
        .map(|(h, owner)| {
            let TypedCompKind::Handle { ops: clauses, .. } = h.kind() else {
                return BTreeMap::new();
            };
            let loc: Loc = flow::param_loc(owner, flow);
            clauses
                .arms()
                .iter()
                .map(|arm| {
                    // The resumption's type carries the rest of the handled
                    // body's row; resuming is not the clause performing it.
                    let mut loc = loc.clone();
                    loc.insert(arm.resume().name(), BTreeSet::new());
                    let mut performed = BTreeSet::new();
                    latent::latent(arm.body(), latent, &mut performed);
                    flow::performed(arm.body(), &loc, latent, flow, &mut performed);
                    let performed = performed
                        .into_iter()
                        .map(|m| m.id)
                        .filter(|op| ops.contains(op))
                        .collect();
                    (arm.name(), performed)
                })
                .collect()
        })
        .collect();
    let (reach, cleanups): (Vec<BTreeSet<Sym>>, Vec<BTreeSet<Sym>>) = handles
        .iter()
        .zip(owners)
        .map(|(h, owner)| {
            let TypedCompKind::Handle {
                body,
                return_body,
                finally_body,
                ops: clauses,
                ..
            } = h.kind()
            else {
                return (BTreeSet::new(), BTreeSet::new());
            };
            let loc: Loc = flow::param_loc(owner, flow);
            let mut performed = BTreeSet::new();
            let mut visit = |c: &TypedComp| {
                latent::latent(c, latent, &mut performed);
                flow::performed(c, &loc, latent, flow, &mut performed);
            };
            visit(body);
            clauses.arms().iter().for_each(|arm| visit(arm.body()));
            if let Some(rb) = return_body {
                visit(rb);
            }
            let mut reached: BTreeSet<_> = performed.into_iter().map(|m| m.id).collect();
            let mut cleanup = BTreeSet::new();
            if let Some(fin) = finally_body {
                latent::latent(fin, latent, &mut cleanup);
                flow::performed(fin, &loc, latent, flow, &mut cleanup);
                reached.extend(cleanup.iter().map(|m| m.id));
            }
            (
                reached,
                cleanup
                    .into_iter()
                    .map(|m| m.id)
                    .filter(|op| ops.contains(op))
                    .collect(),
            )
        })
        .unzip();
    let mut reified: BTreeSet<Sym> = arms
        .iter()
        .flatten()
        .filter(|(_, class)| *class == ClauseClass::Reified)
        .map(|(op, _)| *op)
        .collect();
    for (arms, performs) in arms.iter().zip(&performs) {
        for (op, class) in arms {
            let performs_state = performs
                .get(op)
                .is_some_and(|performed| !performed.is_disjoint(&stateful));
            if matches!(class, ClauseClass::Direct(_)) && performs_state {
                reified.insert(*op);
            }
        }
    }
    {
        // A surviving private variable has a lexical state type. Passing it
        // as a polymorphic accumulator would let that type escape through
        // shared loop combinators. Keep it inside the handler closure.
        // Operations crossing this boundary must resume in the same
        // driver, including a polymorphic abort in an indexed update.
        for (clauses, reached) in arms.iter().zip(&reach) {
            if clauses.iter().any(|(op, _)| is_var_op(op.as_str())) {
                reified.extend(clauses.iter().map(|(op, _)| *op));
                reified.extend(reached.intersection(ops).copied());
            }
        }
        // An effectful catcher must run before any cleanup owed by its
        // discarded continuation. Only cells can carry that debt to the catcher.
        if fns.iter().any(|f| walk::contains_cleanup(f.body())) {
            for (h, classes) in handles.iter().zip(arms) {
                let TypedCompKind::Handle { ops, .. } = h.kind() else {
                    continue;
                };
                for (arm, (_, class)) in ops.arms().iter().zip(classes) {
                    if *class == ClauseClass::Abort
                        && !matches!(arm.body().sig().effects(), EffRow::Empty)
                    {
                        reified.insert(arm.name());
                    }
                }
            }
        }
        reified.extend(crowded_aborts(owners, arms, &reach, &stateful, latent));
        reified.extend(pinned_consumers(arms, &stateful, env));
        reified.extend(arrow_payloads(ops, env));
        reified.extend(mixed_slots(fns, ops, latent, flow));
        // A take needs the step that a paired fold would have to carry
        // alongside its resumed value. Let the take drop its continuation
        // and keep the independent fold threaded where its arity is known.
        let threaded = |class| {
            arms.iter()
                .flatten()
                .any(|(op, kind)| *kind == class && !reified.contains(op))
        };
        if threaded(ClauseClass::Take) && threaded(ClauseClass::Fold(FoldAKind::Value)) {
            if fns.iter().any(|f| !carrier_rows(f).is_empty()) {
                // An unspecialized arrow inside data can carry any of the
                // operations. Keep one calling convention at every instance.
                reified.extend(ops);
            } else {
                reified.extend(
                    arms.iter()
                        .flatten()
                        .filter_map(|(op, class)| (*class == ClauseClass::Take).then_some(*op)),
                );
            }
        }
    }
    let mut promoted = vec![false; handles.len()];
    if reified.is_empty() {
        return (promoted, reified);
    }
    // A producer may abort inside the continuation of an operation. Once
    // the producer returns a cell, a Step around that cell could only signal
    // an abort before suspension. Queue the abort with the operation so it
    // reaches the handler active when the continuation actually runs.
    let aborts: BTreeSet<_> = arms
        .iter()
        .flatten()
        .filter(|(_, class)| *class == ClauseClass::Abort)
        .map(|(op, _)| *op)
        .collect();
    loop {
        let mut grew = false;
        for performed in producers {
            if !performed.is_disjoint(&reified) {
                for op in performed.intersection(&aborts) {
                    grew |= reified.insert(*op);
                }
            }
        }
        for (i, reach) in reach.iter().enumerate() {
            // A handler for a reified operation uses its driver even when
            // no known caller supplies a thunk that performs the operation.
            if promoted[i]
                || (reach.is_disjoint(&reified)
                    && !arms[i].iter().any(|(op, _)| reified.contains(op)))
            {
                continue;
            }
            promoted[i] = true;
            // A captured continuation cannot thread an outer accumulator.
            // Put its state operations on the queue so the handler's
            // position determines which resumptions share the state.
            if arms[i]
                .iter()
                .any(|(_, class)| *class == ClauseClass::Reified)
            {
                reified.extend(reach.intersection(&stateful).copied());
            }
            reified.extend(arms[i].iter().map(|(op, _)| *op));
            // A cleanup can suspend while a catcher drains its queue.
            // Its operations must resume into the same cells as that queue.
            reified.extend(&cleanups[i]);
            reified.extend(performs[i].values().flatten().copied());
            grew = true;
        }
        if !grew {
            return (promoted, reified);
        }
    }
}

/// The pre-threading type of the thunk a handle body forces.
pub(super) fn forced_source_type(c: &TypedComp) -> Option<CoreType> {
    let mut pending = vec![c];
    while let Some(c) = pending.pop() {
        match c.kind() {
            TypedCompKind::App { callee, .. } => {
                if let TypedCompKind::Force(v) = callee.kind() {
                    return Some(peel(v).ty().clone());
                }
            }
            TypedCompKind::Bind(m, _, n) => pending.extend([&**n, &**m]),
            _ => {}
        }
    }
    None
}

/// The open tail at the end of a row, if any.
pub(super) fn row_tail(mut row: &EffRow) -> Option<Sym> {
    while let EffRow::Extend(_, rest) = row {
        row = rest;
    }
    match row {
        EffRow::Var(name) => Some(*name),
        _ => None,
    }
}

/// One lexical type per free name in `wanted`, harvested from its `Var`
/// occurrences everywhere in `c`, tracking bound names so a `wanted` name
/// rebound under an inner binder is NOT recorded from its shadowed occurrence.
/// Every value form is descended (wrapper, aggregate field, thunk body) and
/// every binder that a name can be rebound at extends the bound set for the
/// scope it governs. `None` when a genuinely free occurrence carries two
/// different types, which one bridge cannot serve.
pub(super) fn lexical_types(
    c: &TypedComp,
    wanted: &BTreeSet<Sym>,
) -> Option<BTreeMap<Sym, TypedValue>> {
    struct Collect<'a> {
        wanted: &'a BTreeSet<Sym>,
        out: BTreeMap<Sym, TypedValue>,
        ok: bool,
    }
    impl Collect<'_> {
        async fn value(&mut self, stk: &mut Stk, v: &TypedValue, bound: &BTreeSet<Sym>) {
            // The bridge reuses the ACTUAL occurrence, instantiations and all,
            // so a name-keyed map is only sound when every free occurrence is
            // byte-identical; a same-typed occurrence at a different
            // instantiation declines the whole capture.
            if let TypedValueKind::Var { name, .. } = &v.kind {
                if self.wanted.contains(name) && !bound.contains(name) {
                    match self.out.get(name) {
                        Some(existing) if existing != v => self.ok = false,
                        _ => {
                            self.out.insert(*name, v.clone());
                        }
                    }
                    return;
                }
            }
            // Exhaustive by construction: a new value form must be added here or
            // this fails to compile.
            match &v.kind {
                TypedValueKind::Reinterpret(inner)
                | TypedValueKind::NewtypeRepr { value: inner, .. }
                | TypedValueKind::LoweredRepr { value: inner, .. } => {
                    stk.descend(|stk| self.value(stk, inner, bound)).await;
                }
                TypedValueKind::Thunk(body) => stk.descend(|stk| self.comp(stk, body, bound)).await,
                TypedValueKind::Ctor { fields, .. }
                | TypedValueKind::Tuple(fields)
                | TypedValueKind::UnboxedTuple(fields) => {
                    for f in fields {
                        stk.descend(|stk| self.value(stk, f, bound)).await;
                    }
                }
                TypedValueKind::UnboxedRecord(fields) => {
                    for (_, f) in fields {
                        stk.descend(|stk| self.value(stk, f, bound)).await;
                    }
                }
                TypedValueKind::Var { .. }
                | TypedValueKind::Int(_)
                | TypedValueKind::I64(_)
                | TypedValueKind::U64(_)
                | TypedValueKind::Float(_)
                | TypedValueKind::Bool(_)
                | TypedValueKind::Unit
                | TypedValueKind::Str(_) => {}
            }
        }
        async fn comp(&mut self, stk: &mut Stk, c: &TypedComp, bound: &BTreeSet<Sym>) {
            match c.kind() {
                TypedCompKind::Bind(m, x, n) => {
                    stk.descend(|stk| self.comp(stk, m, bound)).await;
                    let mut b2 = bound.clone();
                    b2.insert(x.name());
                    stk.descend(|stk| self.comp(stk, n, &b2)).await;
                }
                TypedCompKind::Lam(ps, body) => {
                    let mut b2 = bound.clone();
                    b2.extend(ps.iter().map(TypedBinder::name));
                    stk.descend(|stk| self.comp(stk, body, &b2)).await;
                }
                TypedCompKind::Case(v, arms) => {
                    stk.descend(|stk| self.value(stk, v, bound)).await;
                    for (pat, arm) in arms {
                        let mut b2 = bound.clone();
                        pattern_binders(pat, &mut b2);
                        stk.descend(|stk| self.comp(stk, arm, &b2)).await;
                    }
                }
                TypedCompKind::Handle {
                    body,
                    ops,
                    return_binder,
                    return_body,
                    finally_body,
                } => {
                    stk.descend(|stk| self.comp(stk, body, bound)).await;
                    if let Some(finally_body) = finally_body {
                        stk.descend(|stk| self.comp(stk, finally_body, bound)).await;
                    }
                    for arm in ops.arms() {
                        let mut b2 = bound.clone();
                        b2.extend(arm.params().iter().map(TypedBinder::name));
                        b2.insert(arm.resume().name());
                        stk.descend(|stk| self.comp(stk, arm.body(), &b2)).await;
                    }
                    if let Some(rb) = return_body {
                        let mut b2 = bound.clone();
                        if let Some(binder) = return_binder {
                            b2.insert(binder.name());
                        }
                        stk.descend(|stk| self.comp(stk, rb, &b2)).await;
                    }
                }
                TypedCompKind::WithReuse { token, freed, body } => {
                    stk.descend(|stk| self.value(stk, freed, bound)).await;
                    let mut b2 = bound.clone();
                    b2.insert(token.name());
                    stk.descend(|stk| self.comp(stk, body, &b2)).await;
                }
                _ => {
                    let (mut values, mut subcomps) = (Vec::new(), Vec::new());
                    walk::each_value(c, &mut |v| values.push(v));
                    each_subcomp(c, &mut |sc| subcomps.push(sc));
                    for v in values {
                        stk.descend(|stk| self.value(stk, v, bound)).await;
                    }
                    for sc in subcomps {
                        stk.descend(|stk| self.comp(stk, sc, bound)).await;
                    }
                }
            }
        }
    }
    let mut collect = Collect {
        wanted,
        out: BTreeMap::new(),
        ok: true,
    };
    let bound = BTreeSet::new();
    Stack::new()
        .enter(|stk| collect.comp(stk, c, &bound))
        .finish();
    collect.ok.then_some(collect.out)
}

/// Every binder a pattern introduces.
fn pattern_binders(pat: &TypedPattern, out: &mut BTreeSet<Sym>) {
    match pat {
        TypedPattern::Var(b) => {
            out.insert(b.name());
        }
        TypedPattern::Ctor { fields, .. } | TypedPattern::Tuple(fields) => {
            for f in fields.iter().flatten() {
                out.insert(f.name());
            }
        }
        TypedPattern::Wild => {}
    }
}

/// Whether a computation is latent in any fused operation, so a thunk built
/// from it is a producer the moment it is forced.
pub(super) fn body_folds(c: &TypedComp, ops: &BTreeSet<Sym>, latent: &Latent) -> bool {
    let mut s = Sig::new();
    latent::latent(c, latent, &mut s);
    s.iter().any(|m| ops.contains(&m.id))
}

/// Whether running a computation performs any fused operation, so the
/// accumulator must be threaded through it.
///
/// That is a `do op`, a call to an operation-latent function, or a force of a
/// thunk whose flow signature carries a fused operation, in any executed
/// position.
///
/// [`latent::latent`] cannot see a force of a thunk-valued variable, so
/// this augments it with the flow `loc`.
#[must_use]
pub fn produces(
    c: &TypedComp,
    loc: &Loc,
    ops: &BTreeSet<Sym>,
    latent: &Latent,
    flow: &ThunkFlow,
) -> bool {
    // A computation to test where it stands, or the rest of a bind whose head
    // did not produce: only then is the location past the head worth deriving.
    enum Task<'a> {
        Test(&'a TypedComp, Cow<'a, Loc>),
        Rest(&'a TypedComp, &'a TypedBinder, &'a TypedComp, Cow<'a, Loc>),
    }
    let mut pending = Vec::new();
    let mut task = Task::Test(c, Cow::Borrowed(loc));
    loop {
        let (c, loc) = match task {
            Task::Test(c, loc) => (c, loc),
            Task::Rest(m, x, n, loc) => (n, Cow::Owned(flow::bind_loc(m, x, &loc, latent, flow))),
        };
        let found = match c.kind() {
            TypedCompKind::Do { operation, .. } => ops.contains(operation),
            TypedCompKind::Call { callee, .. } => latent
                .get(callee)
                .is_some_and(|s| s.iter().any(|m| ops.contains(&m.id))),
            TypedCompKind::App { callee, .. } => {
                matches!(callee.kind(), TypedCompKind::Force(v)
                    if flow::value_sig_in(v, &loc, latent, flow).iter().any(|m| ops.contains(&m.id)))
            }
            TypedCompKind::Bind(m, x, n) => {
                pending.push(Task::Rest(m, x, n, loc.clone()));
                pending.push(Task::Test(m, loc));
                false
            }
            TypedCompKind::If(_, t, e) => {
                pending.push(Task::Test(e, loc.clone()));
                pending.push(Task::Test(t, loc));
                false
            }
            TypedCompKind::Case(_, arms) => {
                let bodies = arms.iter().rev();
                pending.extend(bodies.map(|(_, body)| Task::Test(body, loc.clone())));
                false
            }
            TypedCompKind::Mask(_, body) => {
                pending.push(Task::Test(body, loc));
                false
            }
            _ => false,
        };
        if found {
            return true;
        }
        let Some(next) = pending.pop() else {
            return false;
        };
        task = next;
    }
}

/// What a producing head's tail resumes with.
///
/// That decides what its bound result reads: a read observes the
/// pre-operation accumulator, a write unit. `None` for a head that is neither
/// a fused `Do` nor a bind chain ending in one, such as a forced thunk or a
/// call.
#[must_use]
pub fn tail_kind(
    m: &TypedComp,
    loc: &Loc,
    ops: &BTreeSet<Sym>,
    kinds: &BTreeMap<Sym, FoldAKind>,
    latent: &Latent,
    flow: &ThunkFlow,
) -> Option<FoldAKind> {
    let (mut m, mut loc) = (m, Cow::Borrowed(loc));
    loop {
        match m.kind() {
            TypedCompKind::Do { operation, .. } if ops.contains(operation) => {
                return kinds.get(operation).copied();
            }
            TypedCompKind::Bind(mm, x, n) if !produces(mm, &loc, ops, latent, flow) => {
                loc = Cow::Owned(flow::bind_loc(mm, x, &loc, latent, flow));
                m = n;
            }
            _ => return None,
        }
    }
}

/// Whether some scope binds the value of a producing head on the state
/// channel that [`tail_kind`] cannot classify and reads that value later. An
/// accumulator-answer scope rebuilds a unit value on its own, so a unit binder
/// there does not count.
fn reads_produced_value(
    fns: &[TypedCoreFn],
    plan: &FoldPlan,
    latent: &Latent,
    flow: &ThunkFlow,
) -> bool {
    let ops: BTreeSet<Sym> = plan
        .ops
        .iter()
        .copied()
        .filter(|op| !plan.value_shaped(*op) && !plan.reified.contains(op))
        .collect();
    !ops.is_empty()
        && fns.iter().any(|f| {
            binds_produced_value(
                f.body(),
                &flow::param_loc(f, flow),
                &ops,
                plan,
                latent,
                flow,
            )
        })
}

fn binds_produced_value(
    c: &TypedComp,
    loc: &Loc,
    ops: &BTreeSet<Sym>,
    plan: &FoldPlan,
    latent: &Latent,
    flow: &ThunkFlow,
) -> bool {
    Stack::new()
        .enter(|stk| binds_produced_step(stk, c, loc, ops, plan, latent, flow))
        .finish()
}

/// The thunk bodies a computation's immediate values hold, then its immediate
/// sub-computations: the order the per-scope scans below descend in.
fn thunks_then_subcomps(c: &TypedComp) -> Vec<&TypedComp> {
    let mut children = Vec::new();
    walk::each_value(c, &mut |v| {
        if let TypedValueKind::Thunk(body) = &peel(v).kind {
            children.push(&**body);
        }
    });
    each_subcomp(c, &mut |sc| children.push(sc));
    children
}

async fn binds_produced_step(
    stk: &mut Stk,
    c: &TypedComp,
    loc: &Loc,
    ops: &BTreeSet<Sym>,
    plan: &FoldPlan,
    latent: &Latent,
    flow: &ThunkFlow,
) -> bool {
    let TypedCompKind::Bind(m, x, n) = c.kind() else {
        let mut found = false;
        for child in thunks_then_subcomps(c) {
            found |= stk
                .descend(|stk| binds_produced_step(stk, child, loc, ops, plan, latent, flow))
                .await;
        }
        return found;
    };
    let rebuilt =
        plan.answer == StateAnswerMode::Accumulator && *x.ty() == CoreType::Source(Type::Unit);
    let read = !rebuilt
        && needs_producer_result(m, loc, ops, plan, latent, flow)
        && free_comp_vars(n).contains(&x.name());
    if read
        || stk
            .descend(|stk| binds_produced_step(stk, m, loc, ops, plan, latent, flow))
            .await
    {
        return true;
    }
    let loc2 = flow::bind_loc(m, x, loc, latent, flow);
    stk.descend(|stk| binds_produced_step(stk, n, &loc2, ops, plan, latent, flow))
        .await
}

// In a producer-answer fold, threading reassociates (a ; b) ; c before
// rebuilding the value that c reads. Only b supplies it. The scan above
// checks a against its own binder and tracks any effects it performs.
fn needs_producer_result(
    head: &TypedComp,
    loc: &Loc,
    ops: &BTreeSet<Sym>,
    plan: &FoldPlan,
    latent: &Latent,
    flow: &ThunkFlow,
) -> bool {
    let (mut head, mut loc) = (head, Cow::Borrowed(loc));
    if plan.answer == StateAnswerMode::Producer {
        while let TypedCompKind::Bind(m, x, n) = head.kind() {
            loc = Cow::Owned(flow::bind_loc(m, x, &loc, latent, flow));
            head = n;
        }
    }
    produces(head, &loc, ops, latent, flow)
        && tail_kind(head, &loc, ops, &plan.kinds, latent, flow).is_none()
}

/// Whether a computation's result value coincides with the threaded accumulator,
/// so the state-mode loop (which yields the accumulator) yields the right answer.
///
/// True for a read that preserves the accumulator or a tail call to a producer
/// checked transitively. A `return` of any value, a first-class
/// application, or a write tail is not coincident: the producer value differs
/// from the state.
///
/// The check needs each clause's resumption argument as well as its shape.
fn value_coincident(
    c: &TypedComp,
    reads: &BTreeSet<Sym>,
    fns: &[TypedCoreFn],
    latent: &Latent,
    flow: &ThunkFlow,
    visited: &mut BTreeSet<Sym>,
) -> bool {
    // Every tail must coincide, so the first one that does not settles it and
    // the tails still pending are never looked at.
    let mut pending = vec![c];
    while let Some(c) = pending.pop() {
        match c.kind() {
            TypedCompKind::Do { operation, .. } if reads.contains(operation) => {}
            TypedCompKind::Bind(_, _, n) => pending.push(n),
            TypedCompKind::If(_, t, e) => pending.extend([&**e, &**t]),
            TypedCompKind::Case(_, arms) => pending.extend(arms.iter().rev().map(|(_, b)| b)),
            TypedCompKind::Mask(_, body) => pending.push(body),
            TypedCompKind::Call { callee, .. } if produces(c, &Loc::new(), reads, latent, flow) => {
                // A recursive cycle is coinductively fine: its non-recursive tails are
                // checked on first visit.
                if visited.insert(*callee) {
                    let Some(f) = fns.iter().find(|f| f.name() == *callee) else {
                        return false;
                    };
                    pending.push(f.body());
                }
            }
            _ => return false,
        }
    }
    true
}

/// A producer can return just the accumulator only if every fold body
/// answers with that same value. Use the handles collected for this attempt.
fn coincides(
    plan: &FoldPlan,
    fns: &[TypedCoreFn],
    handles: &[&TypedComp],
    analysis: &StateAnalysis<'_>,
) -> bool {
    let StateAnalysis { latent, flow, .. } = analysis;
    // A producer can be called under several handlers. Every clause for
    // its final read must pass the same state to both applications of k.
    let mut reads: BTreeSet<_> = plan.pins.keys().copied().collect();
    for handle in handles {
        if let TypedCompKind::Handle { ops, .. } = handle.kind() {
            if !ops.arms().iter().any(|arm| reads.contains(&arm.name())) {
                continue;
            }
            for (arm, _) in ops.clone().erase().iter_with_use() {
                if reads.contains(&arm.name) && !preserving_read(arm) {
                    reads.remove(&arm.name);
                }
            }
        }
    }
    handles.iter().all(|h| {
        let TypedCompKind::Handle { body, .. } = h.kind() else {
            return true;
        };
        // The shared judgment decides what a fold is, a stopping arm included:
        // a handle that answers its own abort still yields the accumulator on
        // the arms that continue, so its body is held to the same answer.
        let folding = judge_handle(h, latent)
            .is_ok_and(|judged| matches!(judged.class, HandleClass::Fold { .. }));
        !folding || value_coincident(body, &reads, fns, latent, flow, &mut BTreeSet::new())
    })
}

/// The fused operations a function is latent in, which are the ones whose
/// accumulator it threads. Empty for a function that is not a producer.
pub(super) fn producer_ops(name: Sym, ops: &BTreeSet<Sym>, latent: &Latent) -> BTreeSet<Sym> {
    latent.get(&name).map_or_default(|s| {
        s.iter()
            .map(|m| m.id)
            .filter(|id| ops.contains(id))
            .collect()
    })
}

/// Choose which operations share a fold and which use continuation cells.
/// A cells-only attempt uses the same handler analysis and operation IDs.
#[must_use]
#[allow(clippy::too_many_lines)] // One arm per clause class; the exhaustive match is the point.
pub fn fold_uniform(
    fns: &[TypedCoreFn],
    analysis: &StateAnalysis<'_>,
    cells_only: bool,
) -> Option<FoldPlan> {
    let StateAnalysis {
        ids,
        latent,
        flow,
        env,
        ..
    } = analysis;
    let mut ops = BTreeSet::new();
    for f in fns {
        collect_ops(f.body(), &mut ops);
    }
    if ops.is_empty() {
        return analysis.decline("no operation");
    }
    let handles = match fusion_handles(fns, latent) {
        Ok(handles) => handles,
        Err(why) => return analysis.decline(why),
    };

    let mut kinds = BTreeMap::new();
    // What each operation's direct clauses resume with, where they agree.
    let mut directs: BTreeMap<Sym, Option<FoldAKind>> = BTreeMap::new();
    let mut classes: BTreeMap<Sym, ClauseClass> = BTreeMap::new();
    let mut answer = StateAnswerMode::Accumulator;
    // The aborts a fold handler answers itself: their clause takes the
    // accumulator like any other arm of that handler, so they keep the state
    // channel's clause where an abort answered elsewhere takes the value
    // channel's.
    let mut folded_stops: BTreeSet<Sym> = BTreeSet::new();
    let mut consumed: BTreeSet<Sym> = BTreeSet::new();
    let mut takes = 0u32;
    // Operations that share a handler share a channel. So does an operation a
    // clause performs: the clause runs with that operation's evidence in hand,
    // so the operations it handles join that channel.
    let mut groups: Vec<BTreeSet<Sym>> = Vec::new();
    let arms: Vec<Vec<(Sym, ClauseClass)>> =
        match handles.iter().map(|h| judge_arms(h, latent)).collect() {
            Ok(arms) => arms,
            Err(why) => return analysis.decline(why),
        };
    // The operations some handler reifies, and the handles promoted into the
    // reified rewrite because they run under one.
    let producers: Vec<_> = fns
        .iter()
        .map(|f| producer_ops(f.name(), &ops, latent))
        .filter(|ops| !ops.is_empty())
        .collect();
    // A stored value or payload may cross scopes with incompatible evidence
    // types. Giving every operation a cell in that case keeps one convention
    // at all producers and consumers, including dormant unforced thunks.
    let (promoted, mut reified) = if cells_only {
        consumed.extend(&ops);
        (vec![true; handles.len()], ops.clone())
    } else {
        promoted_handles(
            fns,
            &producers,
            &handles,
            &handle_owners(fns),
            &arms,
            &ops,
            analysis,
        )
    };
    for ((h, arms), promoted) in handles.iter().zip(&arms).zip(&promoted) {
        if *promoted {
            // A promoted handle is a driver over cells: its operations are
            // consumed here, but it classifies nothing for the threaded fold,
            // so how its arms agree is not asked.
            consumed.extend(arms.iter().map(|(op, _)| *op));
        } else {
            // A handle the fold threads answers to the shared judgment.
            let judged = match judge_handle(h, latent) {
                Ok(judged) => judged,
                Err(why) => return analysis.decline(why),
            };
            if matches!(
                judged.class,
                HandleClass::Fold {
                    transforms: true,
                    ..
                }
            ) {
                answer = StateAnswerMode::Producer;
            }
            if let HandleClass::Fold {
                abort: Some(op), ..
            } = judged.class
            {
                folded_stops.insert(op);
            }
            for (op, class) in &judged.arms {
                consumed.insert(*op);
                match class {
                    ClauseClass::Fold(kind) => {
                        kinds.insert(*op, *kind);
                    }
                    ClauseClass::Take => takes += 1,
                    // A forwarder is a source: the handler it forwards to
                    // classifies the operation.
                    ClauseClass::Forward => continue,
                    ClauseClass::Direct(kind) => {
                        directs
                            .entry(*op)
                            .and_modify(|agreed| {
                                if *agreed != *kind {
                                    *agreed = None;
                                }
                            })
                            .or_insert(*kind);
                    }
                    ClauseClass::Abort => {}
                    // A reified clause is answered from the queue, so it agrees
                    // with nothing: the operation's channel is decided by the
                    // reification alone, not by how another handler of it resumes.
                    ClauseClass::Reified => {
                        reified.insert(*op);
                        continue;
                    }
                }
                // An operation folded anywhere threads state everywhere, and a
                // direct clause reads that state too. An abort has one shape, so
                // an operation aborted here and handled otherwise elsewhere has no
                // one evidence.
                match classes.get(op) {
                    None => {
                        classes.insert(*op, *class);
                    }
                    // An operation one handler aborts is stepped everywhere, since
                    // the producer that performs it has one evidence type. So the
                    // abort wins the classification and the handler that resumes
                    // answers a stepped clause.
                    Some(prev) if *prev != ClauseClass::Abort && *class == ClauseClass::Abort => {
                        classes.insert(*op, *class);
                    }
                    Some(prev) if !stateful(*prev) && stateful(*class) => {
                        classes.insert(*op, *class);
                    }
                    Some(_) => {}
                }
            }
        }
        let TypedCompKind::Handle {
            ops: handler_arms,
            return_body,
            ..
        } = h.kind()
        else {
            return None;
        };
        let mut performed = BTreeSet::new();
        for arm in handler_arms.arms() {
            latent::latent(arm.body(), latent, &mut performed);
        }
        if let Some(rb) = return_body {
            latent::latent(rb, latent, &mut performed);
        }
        let mut group: BTreeSet<Sym> = arms.iter().map(|(op, _)| *op).collect();
        group.extend(
            performed
                .into_iter()
                .map(|m| m.id)
                .filter(|op| ops.contains(op)),
        );
        groups.push(group);
    }

    // Every streamed operation must be handled here.
    if consumed != ops {
        let unhandled: Vec<&str> = ops.difference(&consumed).map(|op| op.as_str()).collect();
        return analysis.decline(format!("unhandled: {}", unhandled.join(", ")));
    }

    // A parameter that carries evidence at one call carries it at every call,
    // since the callee has one signature. A call that hands that parameter a
    // thunk carrying nothing has no evidence to pass, so a callee used both
    // ways has no threaded form.
    let threaded: BTreeSet<Sym> = ops.difference(&reified).copied().collect();
    if let Some(f) = fns.iter().find(|f| {
        let loc: Loc = flow::param_loc(f, flow);
        let mut mixed = BTreeSet::new();
        mixed_call(f.body(), &loc, &threaded, latent, flow, &mut mixed);
        !mixed.is_empty()
    }) {
        return analysis.decline(format!(
            "`{}` hands one parameter thunks with and without evidence",
            f.name().as_str()
        ));
    }

    // Operations that share a producer share a channel too. A component with a
    // fold or a take threads an accumulator; one of direct and abort clauses
    // only threads by value; an abort beside an accumulator takes the
    // accumulator's channel and keeps the value channel's clause.
    groups.extend(producers);
    let aborts: BTreeSet<Sym> = classes
        .iter()
        .filter(|(_, class)| **class == ClauseClass::Abort)
        .map(|(op, _)| *op)
        .collect();
    // An abandoned cleanup runs as the abort's step propagates outward, which
    // is before the catching clause body runs where the spec orders it after.
    // The two orders agree only when no catching clause does anything.
    if fns.iter().any(|f| walk::contains_cleanup(f.body()))
        && handles.iter().any(|h| {
            let TypedCompKind::Handle { ops: arms, .. } = h.kind() else {
                return false;
            };
            arms.arms().iter().any(|arm| {
                aborts.contains(&arm.name()) && !matches!(arm.body().sig().effects(), EffRow::Empty)
            })
        })
    {
        return analysis.decline("a cleanup beside an abort clause that performs effects");
    }
    // An operation whose clause leaves through a further-out abort aborts
    // wherever it is performed, because the handler answers it by not
    // returning. The relation is transitive, so it is closed to a fixpoint.
    let mut taint: BTreeMap<Sym, BTreeSet<Sym>> = BTreeMap::new();
    {
        let mut raises: BTreeMap<Sym, BTreeSet<Sym>> = BTreeMap::new();
        for h in &handles {
            let TypedCompKind::Handle { ops: arms, .. } = h.kind() else {
                return None;
            };
            for arm in arms
                .arms()
                .iter()
                .filter(|arm| !aborts.contains(&arm.name()))
            {
                let mut performed = BTreeSet::new();
                latent::latent(arm.body(), latent, &mut performed);
                raises.entry(arm.name()).or_default().extend(
                    performed
                        .into_iter()
                        .map(|m| m.id)
                        .filter(|op| ops.contains(op)),
                );
            }
        }
        loop {
            let mut changed = false;
            for (op, performed) in &raises {
                let mut found = BTreeSet::new();
                for p in performed {
                    if aborts.contains(p) {
                        found.insert(*p);
                    }
                    if let Some(through) = taint.get(p) {
                        found.extend(through.iter().copied());
                    }
                }
                found.remove(op);
                if !found.is_empty() && taint.get(op) != Some(&found) {
                    taint.insert(*op, found);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    let mut by_value = BTreeSet::new();
    // The aborts admitted beside an accumulator, kept so the answer convention
    // decided below can refuse the one shape they have no room in.
    let mut folded_aborts: BTreeSet<Sym> = BTreeSet::new();
    let mut stepped: BTreeMap<Sym, Sym> = BTreeMap::new();
    for component in components(groups) {
        if !component
            .iter()
            .any(|op| classes.get(op).is_some_and(|c| stateful(*c)))
        {
            by_value.extend(component);
            continue;
        }
        // An abort beside an accumulator still takes no accumulator: it never
        // resumes, so its clause answers a step over the payload it carries,
        // which is the value channel's clause. The two travel together, the
        // threaded accumulator becoming a step whose done payload is the
        // abort's.
        let raised: Vec<Sym> = component
            .iter()
            .copied()
            .filter(|op| aborts.contains(op))
            .collect();
        match raised.as_slice() {
            [] => {}
            // A take decides what the one step over the accumulator means, and
            // an abort would need a second.
            [op] if takes > 0 => {
                return analysis.decline(format!(
                    "abort `{}` in a program that stops early",
                    op.as_str()
                ))
            }
            // A fold handler answering its own abort keeps that arm on the
            // state channel; one answered further out never sees the
            // accumulator, so its clause is the value channel's.
            [op] => {
                if !folded_stops.contains(op) {
                    by_value.insert(*op);
                }
                folded_aborts.insert(*op);
                stepped.extend(component.iter().map(|o| (*o, *op)));
            }
            [first, ..] => {
                return analysis.decline(format!(
                    "several aborts from `{}` share a channel with a fold",
                    first.as_str()
                ))
            }
        }
    }

    // A direct clause takes no accumulator: it resumes in tail position with a
    // value of its own and leaves the state exactly as it found it. So an
    // operation whose every clause is direct rides the value channel even where
    // a fold shares its component, as an abort does, and only one still bound
    // to the state channel by a clause of its own decides anything about the
    // convention there.
    let mut folded_directs: BTreeSet<Sym> = BTreeSet::new();
    {
        for (op, kind) in directs {
            if matches!(classes.get(&op), Some(ClauseClass::Direct(_))) {
                if by_value.insert(op) {
                    folded_directs.insert(op);
                }
                continue;
            }
            if let Some(kind) = kind.filter(|_| !by_value.contains(&op)) {
                kinds.entry(op).or_insert(kind);
            }
        }
    }

    let Some(pins) = pins(&kinds, env) else {
        return analysis.decline("fold clauses pin one accumulator to different types");
    };
    let mut plan = FoldPlan {
        pins,
        ops,
        kinds,
        answer,
        early: if takes > 0 {
            EarlyExitMode::ShortCircuit
        } else {
            EarlyExitMode::Continue
        },
        aborts,
        taint,
        by_value,
        folded_aborts,
        stepped,
        folded_directs,
        entry: analysis.entry.clone(),
        reified,
    };

    // A producer-answer program whose fold body does not answer with the
    // accumulator carries the value beside it instead of rebuilding it. The
    // accumulator-only conventions stay where they hold, because the pair costs
    // a product at every scope boundary that crosses a function.
    let needs_pair =
        plan.answer == StateAnswerMode::Producer && !coincides(&plan, fns, &handles, analysis);
    if needs_pair && !plan.early.short_circuits() {
        plan.answer = StateAnswerMode::Pair;
    }

    // A clause resuming with a value of its own decides the same thing on its
    // own: the accumulator cannot stand for that value at the perform site, so
    // every scope carries the two together. A take decides what the one step
    // over the accumulator means, and a resumed value would need a second.
    if plan.kinds.values().any(|kind| *kind == FoldAKind::Value) {
        if plan.early.short_circuits() {
            return analysis.decline("a clause resuming with a value beside a take");
        }
        plan.answer = StateAnswerMode::Pair;
    }

    // So does a scope that binds the value of a producing head which is
    // neither a read nor a write of a fused operation and goes on to read it:
    // a forced thunk carrying a read, a call answering with a value of its own.
    // A read is rebuilt as the prior accumulator and a write as unit, but
    // nothing recreates such a value from the accumulator, so the scope
    // carries the two together.
    if plan.answer != StateAnswerMode::Pair
        && !plan.early.short_circuits()
        && reads_produced_value(fns, &plan, latent, flow)
    {
        plan.answer = StateAnswerMode::Pair;
    }

    // Every producer must have an expressible threaded signature, which is where
    // typing the one accumulator it threads is decided: chains that share no
    // producer are free to disagree on the accumulator, and do.
    for f in fns {
        // A reified operation threads nothing, so its producers have no
        // threaded signature to check for it.
        let ops = &producer_ops(f.name(), &plan.ops, latent) - &plan.reified;
        if !ops.is_empty() {
            let Some(named) = name_ambient(f, &ops, &plan, ids) else {
                return analysis.decline(format!("`{}`: no ambient row", f.name().as_str()));
            };
            if let Err(why) = plan_producer(&named, &ops, &plan, ids, fns, latent, env) {
                return analysis.decline(format!("`{}`: {why}", f.name().as_str()));
            }
        }
    }

    // Preserve the order of decline reasons. A short-circuiting fold cannot
    // carry a separate producer answer through its existing step protocol.
    if plan.ops.iter().any(|op| ids.id(*op).is_none()) {
        return analysis.decline("an operation without an id");
    }
    if needs_pair && plan.answer == StateAnswerMode::Producer {
        return analysis.decline("a fold body whose answer is not the accumulator");
    }
    Some(plan)
}

/// Whether a clause of this class threads the accumulator.
const fn stateful(class: ClauseClass) -> bool {
    matches!(class, ClauseClass::Fold(_) | ClauseClass::Take)
}

/// The connected components of `groups` under sharing a member.
fn components(groups: Vec<BTreeSet<Sym>>) -> Vec<BTreeSet<Sym>> {
    let mut out: Vec<BTreeSet<Sym>> = Vec::new();
    for group in groups {
        let mut merged = group;
        let (touching, rest): (Vec<_>, Vec<_>) =
            out.into_iter().partition(|c| !c.is_disjoint(&merged));
        for c in touching {
            merged.extend(c);
        }
        out = rest;
        out.push(merged);
    }
    out
}

/// A `stake`-style early-terminating handler: a parameter-passing clause that
/// re-emits and resumes on one branch but drops the continuation on the other, so
/// the threaded state gains a `Step` wrapper the producer can stop on.
pub(super) fn is_take(arm: &TypedHandleOp, latent: &Latent) -> bool {
    let TypedCompKind::Return(v) = arm.body().kind() else {
        return false;
    };
    let TypedValueKind::Thunk(t) = &peel(v).kind else {
        return false;
    };
    let TypedCompKind::Lam(ps, inner) = t.kind() else {
        return false;
    };
    if ps.len() != 1 {
        return false;
    }
    let Some((b1, b2)) = tail_if(inner) else {
        return false;
    };
    let aliases = BTreeSet::from([arm.resume().name()]);
    folds_op(inner, arm.name(), latent)
        && branch_resumes(b1, &aliases) != branch_resumes(b2, &aliases)
}

/// The branches of a take clause's tail `if`, skipping its leading counter-test
/// binds. `None` when the clause is not that shape.
fn tail_if(mut c: &TypedComp) -> Option<(&TypedComp, &TypedComp)> {
    while let TypedCompKind::Bind(_, _, n) = c.kind() {
        c = n;
    }
    match c.kind() {
        TypedCompKind::If(_, t, e) => Some((t, e)),
        _ => None,
    }
}

/// Whether a branch uses a resume alias, so it resumes rather than dropping it.
pub(super) fn branch_resumes(c: &TypedComp, aliases: &BTreeSet<Sym>) -> bool {
    !free_comp_vars(c).is_disjoint(aliases)
}

/// Whether a computation is latent in one operation, so it is a producer body.
pub(super) fn folds_op(c: &TypedComp, op: Sym, latent: &Latent) -> bool {
    let mut s = Sig::new();
    latent::latent(c, latent, &mut s);
    s.iter().any(|m| m.id == op)
}

/// The operations a parameter carries at some call and not at another. A
/// threaded callee has one signature, with one evidence binder per operation
/// its parameter carries. Even two effectful arguments may disagree on
/// one operation. Reify only the missing operations before closing over
/// handlers that share their calling convention.
fn mixed_slots(
    fns: &[TypedCoreFn],
    ops: &BTreeSet<Sym>,
    latent: &Latent,
    flow: &ThunkFlow,
) -> BTreeSet<Sym> {
    let mut mixed = BTreeSet::new();
    for f in fns {
        let loc: Loc = flow::param_loc(f, flow);
        mixed_call(f.body(), &loc, ops, latent, flow, &mut mixed);
    }
    mixed
}

/// Collect the operations required by a parameter but absent at this call.
fn mixed_call(
    c: &TypedComp,
    loc: &Loc,
    ops: &BTreeSet<Sym>,
    latent: &Latent,
    flow: &ThunkFlow,
    mixed: &mut BTreeSet<Sym>,
) {
    Stack::new()
        .enter(|stk| mixed_call_step(stk, c, loc, ops, latent, flow, mixed))
        .finish();
}

async fn mixed_call_step(
    stk: &mut Stk,
    c: &TypedComp,
    loc: &Loc,
    ops: &BTreeSet<Sym>,
    latent: &Latent,
    flow: &ThunkFlow,
    mixed: &mut BTreeSet<Sym>,
) {
    let carried = |sig: &Sig| -> BTreeSet<Sym> {
        sig.iter()
            .map(|m| m.id)
            .filter(|op| ops.contains(op))
            .collect()
    };
    match c.kind() {
        TypedCompKind::Call { callee, args, .. } => {
            for body in thunks_then_subcomps(c) {
                stk.descend(|stk| mixed_call_step(stk, body, loc, ops, latent, flow, mixed))
                    .await;
            }
            if let Some(slots) = flow.param.get(callee) {
                for (slot, a) in slots.iter().zip(args) {
                    let slot = carried(slot);
                    if !slot.is_empty() {
                        let actual = carried(&flow::value_sig_in(a, loc, latent, flow));
                        mixed.extend(slot.difference(&actual).copied());
                    }
                }
            }
        }
        TypedCompKind::Bind(m, x, n) => {
            stk.descend(|stk| mixed_call_step(stk, m, loc, ops, latent, flow, mixed))
                .await;
            let loc2 = flow::bind_loc(m, x, loc, latent, flow);
            stk.descend(|stk| mixed_call_step(stk, n, &loc2, ops, latent, flow, mixed))
                .await;
        }
        _ => {
            for child in thunks_then_subcomps(c) {
                stk.descend(|stk| mixed_call_step(stk, child, loc, ops, latent, flow, mixed))
                    .await;
            }
        }
    }
}
