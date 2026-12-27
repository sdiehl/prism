//! Whole-program orchestration for state threading.

use crate::core::typed::inline::calls_in;
use crate::core::typed::specialize_support::free_comp_vars;
use prism_common::fresh::Fresh;
use prism_common::scc::tarjan_scc;
use prism_common::worklist::{Descend, Stack, Stk};

use super::super::super::verify::{row_included, union_rows};
use super::super::abi;
use super::super::checks::kind_name;
use super::super::latent;
use super::super::walk;
use super::super::{as_var, peel};
use super::reify;
use super::reify::analysis::{self, DriverSites};
use super::retype::innermost;
use super::thread::thunk_row;
use super::thread::Threader;
use super::uniformity::producer_ops;
use super::{
    binds_ambient, flow, name_ambient, names, plan_producer, residual_row, returned_ambient,
    threaded_thunk_type, widen_buried, widen_stored, BTreeMap, BTreeSet, CompSig, CoreFnSig,
    CoreQuantifier, CoreType, DriftLog, EffRow, FoldPlan, Latent, ProducerPlan, Retyped, Sig,
    StateAnalysis, Sym, ThunkFlow, TypedBinder, TypedComp, TypedCoreFn, TypedValue, VerifyEnv,
};
use crate::core::typed::traverse::{Rewrite, Visit};
use crate::core::typed::{TypedCompKind, TypedValueKind};
use crate::types::ty::Label;
use prism_syntax::names::ENTRY_POINT;

/// Preserve mask depths for the signature as well as the operation set for
/// the body. A returned closure needs one evidence argument per depth.
fn returned_ops(
    f: &TypedCoreFn,
    plan: &FoldPlan,
    latent: &Latent,
    flow: &ThunkFlow,
) -> (BTreeSet<Sym>, Sig) {
    let returned = flow::result_sig_in(f.body(), &flow::param_loc(f, flow), latent, flow);
    let ops = returned
        .iter()
        .map(|m| m.id)
        .filter(|id| plan.ops.contains(id))
        .collect();
    (ops, returned)
}

/// Whether a carrying position takes evidence as a parameter of its own.
///
/// A carrier buried in data is widened where it sits, so the position holding
/// it takes none: the type the pattern recovers is what says which evidence its
/// force site hands it. A position spelled as a thunk of a function is not
/// buried but is the carrier itself, so that one is threaded.
fn threads_at_position(declared: &CoreType) -> bool {
    matches!(declared, CoreType::Thunk(inner)
            if matches!(inner.result(), CoreType::Function(_)))
}

/// A thunk position no fused operation reaches, at the row it keeps: every
/// fused effect is carried as evidence wherever it is performed, so a label
/// the declared row spells for one is answered by nothing and names nothing.
pub(super) fn stripped_type(
    declared: &CoreType,
    plan: &FoldPlan,
    env: &VerifyEnv,
    ambient: Option<&EffRow>,
) -> CoreType {
    if !threads_at_position(declared) {
        return declared.clone();
    }
    Stack::new()
        .enter(|stk| stripped_type_step(stk, declared, plan, env, ambient))
        .finish()
}

async fn stripped_type_step(
    stk: &mut Stk,
    declared: &CoreType,
    plan: &FoldPlan,
    env: &VerifyEnv,
    ambient: Option<&EffRow>,
) -> CoreType {
    let CoreType::Thunk(inner) = declared else {
        return declared.clone();
    };
    let CoreType::Function(fun) = inner.result() else {
        return declared.clone();
    };
    let row = residual_row(fun.body().effects(), &plan.ops, env);
    // A mapper can receive the recursive call itself as a callback. Both
    // run under the producer's ambient row when the callback captures its
    // evidence. Other labels stay in the residual row.
    let mut params = Vec::with_capacity(fun.params().len());
    for ty in fun.params() {
        params.push(if threads_at_position(ty) {
            stk.descend(|stk| stripped_type_step(stk, ty, plan, env, ambient))
                .await
        } else {
            ty.clone()
        });
    }
    let row = if row == *fun.body().effects() {
        row
    } else {
        ambient
            .and_then(|a| union_rows(&row, a).ok())
            .unwrap_or(row)
    };
    if row == *fun.body().effects() && params == fun.params() {
        return declared.clone();
    }
    CoreType::Thunk(Box::new(CompSig::new(
        CoreType::Function(Box::new(CoreFnSig::new(
            fun.quantifiers().to_vec(),
            params,
            CompSig::new(fun.body().result().clone(), row),
        ))),
        inner.effects().clone(),
    )))
}

/// A threaded program together with the environment it was threaded under.
///
/// Every constructor field is read and built at its stored convention, so
/// the environment that declares those conventions is part of the candidate:
/// the verifier checks the functions against this declaration and nothing
/// downstream derives it again. Widening a field is not idempotent, a
/// widened carrier's row is polymorphic and refuses a second pass, so a
/// consumer that recomputed the environment from the plan would read a
/// different declaration than the one the functions were built against.
#[derive(Debug)]
pub struct Threaded {
    pub functions: Vec<TypedCoreFn>,
    pub env: VerifyEnv,
}

pub fn thread_program(
    fns: &[TypedCoreFn],
    plan: &FoldPlan,
    analysis: &StateAnalysis<'_>,
    drift: &DriftLog,
    fresh: &mut Fresh,
) -> Option<Threaded> {
    let StateAnalysis {
        ids, latent, flow, ..
    } = analysis;
    // Every constructor field is read and built at its stored convention.
    let widened_env = analysis.widened_env(plan);
    let env = &widened_env;
    // An operation's parameter is not a store position. A carrier handed
    // through one reads back in the clause at the row the clause was
    // elaborated at, while the store that keeps it and the perform sites that
    // hand it name their own, and widened carriers at different rows are
    // different types with no subtyping between them: the evidence they take
    // sits on both sides of their arrows. The shape is refused here by name
    // rather than at whichever site first reads the payload at the other row.
    for op in &plan.ops {
        let Some(sig) = env.operation(*op) else {
            continue;
        };
        for param in sig.params() {
            if let Ok(widened) = widen_stored(param, plan, ids, env) {
                if widened != *param {
                    return analysis.decline(format!(
                        "`{op}` payload expected {param}, storage requires {widened}"
                    ));
                }
            }
        }
    }
    // A value producer with an open declared row names its ambient before
    // anything reads its signature. A reified operation threads nothing, so
    // it does not decide whether its producer names an ambient, exactly as it
    // does not when the producer's signature is planned.
    let name_all = |credited: &Latent| -> Option<Vec<TypedCoreFn>> {
        fns.iter()
            .map(|f| {
                let threaded = &producer_ops(f.name(), &plan.ops, credited) - &plan.reified;
                name_ambient(f, &threaded, plan, ids).or_else(|| {
                    analysis.decline(format!("`{}`: no ambient row", f.name().as_str()))
                })
            })
            .collect()
    };
    // The reified rewrite hands cells thunks to drivers that force them with
    // nothing in hand, so what such a thunk performs is credited to the
    // function that built it, and that function's ambient names it. Which
    // thunks become cells is the rewrite's own decision, and the rewrite does
    // not depend on how the rows it spells are named: a rehearsal over the
    // plainly named program says what every function is credited with, and
    // the program is then named and rewritten once more on that answer.
    // Ambient naming changes only row variables. Both rewrites see the
    // same handlers, parameter positions and flow of operations.
    let sites = DriverSites::collect(fns, &plan.reified, flow);
    let credited: Latent = if plan.reified.is_empty() {
        (*latent).clone()
    } else {
        let named = name_all(latent)?;
        let rehearsed =
            reified_program(&named, plan, analysis, &sites, latent, &mut fresh.clone())?;
        minted_analysis(&rehearsed, latent, flow).0
    };
    let named = name_all(&credited)?;
    let fns = &named[..];

    // An operation no parameter can carry is reified instead of threaded: its
    // performers answer with a cell and its handle sites drive the queue. The
    // operations that remain are threaded over that tree, so a performer of
    // both answers with a cell that carries the accumulator. The parameter
    // positions the island drives are decided once here, and the reified
    // rewrite and the threader both read that decision.
    let answered = plan.reified.clone();
    let reified;
    let remaining;
    let minted;
    let (fns, plan, latent, flow) = if plan.reified.is_empty() {
        (fns, plan, *latent, *flow)
    } else {
        reified = reified_program(fns, plan, analysis, &sites, &credited, fresh)?;
        remaining = plan.threaded();
        minted = minted_analysis(&reified, latent, flow);
        (&reified[..], &remaining, &minted.0, &minted.1)
    };
    let folded = StateAnalysis::new(ids, latent, flow, env, analysis.entry.clone());

    // The canonical evidence name per fused operation. A forwarding handler
    // shadows one of these for its source; nothing else rebinds them.
    let mut evs: BTreeMap<Sym, Sym> = BTreeMap::new();
    for op in &plan.ops {
        evs.insert(*op, Sym::from(names::ev(ids.id(*op)?)));
    }

    let mut threader = Threader {
        plan,
        ids,
        env,
        declared: analysis.env,
        latent,
        flow,
        drift,
        retyped: Retyped::new(),
        evidence_types: BTreeMap::new(),
        shadows: BTreeMap::new(),
        signatures: BTreeMap::new(),
        cells: sites.cells,
        reified: answered,
        step: None,
        abort: None,
        row: EffRow::Empty,
        returning: false,
        scheme_row: None,
        why: None,
        fresh,
    };
    // Signature prepass: every call site rebuilds from its callee's
    // transformed signature, so those signatures exist before any body does.
    let sign = |f: &TypedCoreFn, own: Option<&BTreeSet<Sym>>| {
        threaded_signature(f, fns, plan, &folded, &threader.cells, own)
            .map_err(|why| format!("`{}`: {why}", f.name().as_str()))
    };
    let mut bodies = Vec::with_capacity(fns.len());
    for f in fns {
        let (sig, params, body) = match sign(f, None) {
            Ok(sig) => sig,
            Err(why) => return analysis.decline(why),
        };
        threader.signatures.insert(f.name(), sig);
        bodies.push((params, body));
    }
    // Which callbacks bind their own ambient is known once every result type
    // is; a function taking one is then signed again with it so typed.
    let own = own_ambients(fns, plan, &folded, &threader.cells, &threader.signatures);
    for (f, planned) in fns.iter().zip(&mut bodies) {
        let Some(own) = own.get(&f.name()) else {
            continue;
        };
        let (sig, params, body) = match sign(f, Some(own)) {
            Ok(sig) => sig,
            Err(why) => return analysis.decline(why),
        };
        threader.signatures.insert(f.name(), sig);
        *planned = (params, body);
    }
    // The free-monad combinators reified cells call join the program after
    // threading and thread nothing themselves; a continuation handed to one
    // of them has its parameter as the receiver.
    for f in [abi::ebind_fn(), abi::qapply_fn()] {
        threader
            .signatures
            .entry(f.name())
            .or_insert_with(|| f.sig().clone());
    }

    let mut out = Vec::with_capacity(fns.len());
    for (f, (params, body)) in fns.iter().zip(bodies) {
        threader.why = None;
        let Some(lowered) = thread_function(&mut threader, f, params, body, &evs) else {
            let why = threader
                .why
                .take()
                .unwrap_or_else(|| format!("cannot thread {}", kind_name(f.body().kind())));
            return analysis.decline(format!("`{}`: {why}", f.name().as_str()));
        };
        // A function's threaded row is its declared row with the fused labels
        // subtracted, which assumes the fold reaches every site that performs
        // them. A site the fold cannot reach, a force of an arrow a data
        // declaration owns, leaves its label in the body and refutes that
        // assumption. The engine's contract is to lower or to decline, never to
        // hand back a body its own signature disagrees with, so the mismatch is
        // asked about here rather than left for the verifier to find.
        if !row_included(
            lowered.body().sig().effects(),
            lowered.sig().body().effects(),
        ) {
            return analysis.decline(format!(
                "`{}` body expected a subrow of {}, got {}",
                f.name(),
                lowered.sig().body().effects().show(),
                lowered.body().sig().effects().show()
            ));
        }
        out.push(lowered);
    }
    Some(Threaded {
        functions: out,
        env: widened_env,
    })
}

#[derive(Clone)]
struct CellIsland {
    row: EffRow,
    masks: bool,
    cleanups: bool,
}

// A library has no common driver. Join residual labels only across
// connected cell producers, handlers and their callers. Ordinary shared
// pure helpers must not give unrelated handlers a common ambient row.
fn cell_groups(fns: &[TypedCoreFn], members: &BTreeSet<Sym>) -> Vec<Vec<usize>> {
    if fns.iter().any(|f| f.name().as_str() == ENTRY_POINT) {
        return vec![(0..fns.len()).collect()];
    }
    let index: BTreeMap<_, _> = fns.iter().enumerate().map(|(i, f)| (f.name(), i)).collect();
    let mut callers = vec![Vec::new(); fns.len()];
    let mut edges = vec![Vec::new(); fns.len()];
    let mut pending = Vec::new();
    for (i, f) in fns.iter().enumerate() {
        if members.contains(&f.name()) {
            pending.push(i);
        }
        for callee in calls_in(f.body())
            .into_iter()
            .chain(free_comp_vars(f.body()))
        {
            if let Some(&j) = index.get(&callee) {
                callers[j].push(i);
            }
        }
    }
    let mut seen = BTreeSet::new();
    while let Some(i) = pending.pop() {
        if seen.insert(i) {
            for &caller in &callers[i] {
                edges[i].push(caller);
                edges[caller].push(i);
                pending.push(caller);
            }
        }
    }
    tarjan_scc(&edges)
}

// A driver drains pending cleanups and accounts for masking only if that
// protocol can reach its cells. A disconnected handler must retain its
// direct clause convention even if another library exports a bracket.
fn cell_islands(
    fns: &[TypedCoreFn],
    members: &BTreeSet<Sym>,
    labels: &BTreeMap<Sym, BTreeSet<Label>>,
) -> BTreeMap<Sym, CellIsland> {
    let mut rows = BTreeMap::new();
    for group in cell_groups(fns, members) {
        let all: BTreeSet<_> = group
            .iter()
            .flat_map(|&i| labels[&fns[i].name()].iter().cloned())
            .collect();
        let island = CellIsland {
            row: EffRow::canonical(all, EffRow::Empty),
            masks: group.iter().any(|&i| walk::contains_mask(fns[i].body())),
            cleanups: group.iter().any(|&i| walk::contains_cleanup(fns[i].body())),
        };
        for i in group {
            rows.insert(fns[i].name(), island.clone());
        }
    }
    rows
}

/// Lower a program whose operations are reified.
///
/// The island is the functions that perform one: they answer with cells. Every
/// other function keeps its shape, except that a handle over a reified
/// operation becomes a call to the driver that reads those cells.
fn reified_program(
    fns: &[TypedCoreFn],
    plan: &FoldPlan,
    analysis: &StateAnalysis<'_>,
    sites: &DriverSites,
    credited: &Latent,
    fresh: &mut Fresh,
) -> Option<Vec<TypedCoreFn>> {
    let StateAnalysis {
        ids, latent, env, ..
    } = analysis;
    // Every performer in the island answers over one row, so the cells, their
    // queues and the driver all agree on it: the labels the program's
    // operations leave behind, threaded and reified alike. A member's own row
    // variable is not part of it; a caller instantiates that away, and the
    // cells it answers with are what every instantiation shares.
    // A function answers cells when its declared row says an operation cell
    // may leave it: the row spells a reified effect, or is tailed by a
    // reifying quantifier, one some caller instantiates at such an effect.
    // Every reader of the function then reads a cell, whether it drives the
    // cell itself or answers cells in turn. The entry is read by the runtime,
    // which reads no cell: what its row spells is faulted by the handle
    // wrapped around its body, a driver.
    let effects = analysis::reified_effects(&plan.reified, env);
    let reifying = analysis::reifying_quantifiers(fns, &effects, env);
    let entry = Sym::new(ENTRY_POINT);
    let members: BTreeSet<Sym> = fns
        .iter()
        .filter(|f| {
            let row = f.sig().body().effects();
            !producer_ops(f.name(), &plan.reified, latent).is_empty()
                || (f.name() != entry
                    && row
                        .labels()
                        .into_iter()
                        .any(|label| effects.contains(&label.name)))
                || matches!(
                    row.tail(),
                    EffRow::Var(v) if reifying.get(&f.name()).is_some_and(|own| own.contains(v))
                )
        })
        .map(TypedCoreFn::name)
        .collect();
    // A thunk literal handed to a cells position is a member without a name:
    // its body is rebuilt as cells too, so what that body performs beyond
    // the fused operations is the island's as well.
    let mut handed = HandedThunks {
        effects: &effects,
        sites,
        ops: &plan.ops,
        env,
        bound: BTreeMap::new(),
        labels: BTreeSet::new(),
    };
    let mut labels = BTreeMap::new();
    for f in fns {
        handed.bound.clear();
        handed.walk_function(f);
        let mut own = std::mem::take(&mut handed.labels);
        if members.contains(&f.name()) {
            let residual = residual_row(f.sig().body().effects(), &plan.ops, env);
            own.extend(residual.labels().into_iter().cloned());
        }
        labels.insert(f.name(), own);
    }
    let islands = cell_islands(fns, &members, &labels);
    // A function the threader runs at a gained ambient performs its threaded
    // operations through evidence typed over that ambient, and so do the
    // cells it builds, since a cells thunk reads the evidence of the scope
    // that built it: its cells row is the island's labels over that ambient,
    // spelled with the name the threader will append, so the two passes
    // agree without a cast. One that threads nothing but installs a handler
    // the threader answers builds its cells at its own declared row, where
    // the evidence that handler makes is typed; any other keeps the island's
    // closed row, which a wider reader widens.
    let threaded: BTreeSet<Sym> = plan.ops.difference(&plan.reified).copied().collect();
    // A caller of an extended function answers at the extended row as well,
    // so its declared row grows by the island labels it does not spell, and
    // so on up to a caller whose row already spells them: what a driver
    // performs when it resumes a cell is performed by whoever ran it. The
    // entry keeps its row; the runtime reads it.
    let mut extending: BTreeSet<Sym> = fns
        .iter()
        .filter(|f| members.contains(&f.name()) || sites.handles(f.name(), &plan.reified))
        .map(TypedCoreFn::name)
        .collect();
    let candidates = fns.iter().filter(|f| f.name() != entry).filter(|f| {
        let declared: BTreeSet<Sym> = f
            .sig()
            .body()
            .effects()
            .labels()
            .into_iter()
            .map(|label| label.name)
            .collect();
        islands[&f.name()]
            .row
            .labels()
            .into_iter()
            .any(|label| !declared.contains(&label.name))
    });
    analysis::extend_callers(candidates, &effects, &mut extending);
    let ambients: BTreeMap<Sym, EffRow> = fns
        .iter()
        .filter_map(|f| {
            let mut numbered: Vec<i64> = producer_ops(f.name(), &threaded, credited)
                .iter()
                .filter_map(|op| ids.id(*op))
                .collect();
            (!numbered.is_empty()).then(|| {
                numbered.sort_unstable();
                let tail = EffRow::Var(Sym::from(names::evidence_row(&numbered)));
                (
                    f.name(),
                    EffRow::canonical(islands[&f.name()].row.labels().into_iter().cloned(), tail),
                )
            })
        })
        .collect();
    // Members and hosts are read at their extended rows everywhere, the
    // types their callers hand arguments at included.
    let extended: Vec<TypedCoreFn> = fns
        .iter()
        .map(|f| {
            if extending.contains(&f.name()) {
                reify::extend_tail(f, &islands[&f.name()].row, &plan.ops, env)
            } else {
                f.clone()
            }
        })
        .collect();
    let sigs: BTreeMap<Sym, CoreFnSig> = extended
        .iter()
        .map(|f| (f.name(), f.sig().clone()))
        .collect();
    let widened_tails: BTreeMap<Sym, CoreFnSig> = fns
        .iter()
        .zip(&extended)
        .filter(|(before, after)| before.sig() != after.sig())
        .map(|(before, _)| (before.name(), before.sig().clone()))
        .collect();
    let mut reifier = reify::Reifier {
        row: EffRow::Empty,
        island: EffRow::Empty,
        home: EffRow::Empty,
        ambients: &ambients,
        open: false,
        answering: None,
        ambient: EffRow::Empty,
        reified: &plan.reified,
        fused: &plan.ops,
        members: &members,
        env,
        ids,
        sites,
        sigs: &sigs,
        extended: &widened_tails,
        extending: &extending,
        latent: credited,
        names: BTreeMap::new(),
        reifying_quantifiers: &reifying,
        reifying: BTreeSet::new(),
        masks: false,
        cleanups: false,
        drivers: Vec::new(),
        answer: None,
        quantifiers: Vec::new(),
        fresh,
        why: None,
    };

    let mut out = Vec::with_capacity(fns.len());
    let mut generated = Vec::new();
    let mut widened: BTreeMap<Sym, CoreFnSig> = BTreeMap::new();
    for f in &extended {
        let island = &islands[&f.name()];
        let row = &island.row;
        reifier.masks = island.masks;
        reifier.cleanups = island.cleanups;
        reifier.island = row.clone();
        // A member answering cells over its row quantifier (the tail of its
        // declared row, extended by the island and given no ambient) answers
        // them over the island's labels ahead of that quantifier, as a
        // threaded one does ahead of its ambient: a caller in closed cells
        // instantiates the quantifier away, and one at its own quantifier
        // hands it through, so the values the body types over the quantifier
        // meet its own calls.
        let cells = match ambients.get(&f.name()) {
            Some(cells) => cells.clone(),
            None if reifier.answering_quantifier(f.name()).is_some() => EffRow::canonical(
                row.labels().into_iter().cloned(),
                f.sig().body().effects().tail().clone(),
            ),
            None if members.contains(&f.name())
                || sites.handles(f.name(), &plan.reified)
                || !sites.handles(f.name(), &threaded) =>
            {
                row.clone()
            }
            None => {
                let declared = residual_row(f.sig().body().effects(), &plan.ops, env);
                match union_rows(&declared, row) {
                    Ok(cells) => cells,
                    Err(why) => {
                        return analysis.decline(format!(
                            "`{}`: a row the island's row does not join ({why})",
                            f.name().as_str()
                        ))
                    }
                }
            }
        };
        reifier.row = cells.clone();
        if members.contains(&f.name()) {
            let Some(body) = reifier
                .enter(f)
                .and_then(|()| reifier.comp_at(f.body(), Some(f.sig().body().result())))
            else {
                return analysis.decline(format!(
                    "`{}`: {}",
                    f.name().as_str(),
                    reifier
                        .why
                        .unwrap_or_else(|| format!("cannot reify {}", kind_name(f.body().kind())))
                ));
            };
            // The member declares what it still performs after its reified
            // labels are gone, joined with the island's row its cells code runs
            // at; the threader subtracts the rest.
            let declared = reifier.ambient.clone();
            generated.append(&mut reifier.drivers);
            out.push(TypedCoreFn::new(
                f.name(),
                f.params().to_vec(),
                body,
                reify::producer_signature(f, reifier.residual_params(f), &cells, declared),
                f.dict_arity(),
            ));
            continue;
        }
        let Some((lowered, mut minted)) =
            reify::reify_handles(f, extending.contains(&f.name()), &mut reifier)
        else {
            return analysis.decline(format!(
                "`{}`: {}",
                f.name().as_str(),
                reifier
                    .why
                    .unwrap_or_else(|| format!("cannot reify {}", kind_name(f.body().kind())))
            ));
        };
        // Call sites must see the widened row through intermediate callers too.
        if widened_tails.contains_key(&f.name()) || lowered.sig() != f.sig() || !minted.is_empty() {
            widened.insert(lowered.name(), lowered.sig().clone());
        }
        generated.append(&mut minted);
        out.push(lowered);
    }
    out.append(&mut generated);
    // Every row in the program is read at its residual once the island's
    // members answer cells: what a member's caller hands it is typed by the
    // caller's declaration, which still spells the reified labels.
    if !widened.is_empty() || !members.is_empty() {
        let mut resign = reify::Resign {
            widened: &widened,
            reified: &plan.reified,
            env,
            fresh,
        };
        out = out.iter().map(|f| resign.function(f, &())).collect();
    }
    Some(out)
}

/// The labels the bodies of thunk literals handed to cells positions keep
/// beyond the fused operations.
struct HandedThunks<'a> {
    sites: &'a DriverSites,
    effects: &'a BTreeSet<Sym>,
    ops: &'a BTreeSet<Sym>,
    env: &'a VerifyEnv,
    /// Names bound directly to a thunk literal, with the literal's row.
    bound: BTreeMap<Sym, EffRow>,
    labels: BTreeSet<Label>,
}

impl Visit for HandedThunks<'_> {
    // A returned or stored thunk can answer with cells without ever being
    // passed as a call argument. Its own residual effects belong to the
    // continuation even when constructing the thunk is pure.
    fn value(&mut self, value: &TypedValue) -> bool {
        if let Some(row) = literal_thunk_row(value) {
            if row.labels().iter().any(|l| self.effects.contains(&l.name)) {
                let residual = residual_row(row, self.ops, self.env);
                self.labels.extend(residual.labels().into_iter().cloned());
            }
        }
        true
    }

    fn comp(&mut self, comp: &TypedComp) -> bool {
        match comp.kind() {
            TypedCompKind::Bind(first, binder, _) => {
                if let TypedCompKind::Return(value) = first.kind() {
                    if let Some(row) = literal_thunk_row(value) {
                        self.bound.insert(binder.name(), row.clone());
                    }
                }
            }
            TypedCompKind::Call { callee, args, .. } => {
                for (position, arg) in args.iter().enumerate() {
                    if !self.sites.may_carry(*callee, position) {
                        continue;
                    }
                    let row = match &arg.kind {
                        TypedValueKind::Var { name, .. } => self.bound.get(name),
                        _ => literal_thunk_row(arg),
                    };
                    if let Some(row) = row {
                        let residual = residual_row(row, self.ops, self.env);
                        self.labels.extend(residual.labels().into_iter().cloned());
                    }
                }
            }
            _ => {}
        }
        true
    }
}

/// The row a thunk literal's body runs at, wrappers peeled.
fn literal_thunk_row(value: &TypedValue) -> Option<&EffRow> {
    let inner = peel(value);
    if !matches!(inner.kind, TypedValueKind::Thunk(_)) {
        return None;
    }
    match inner.ty() {
        CoreType::Thunk(sig) => Some(thunk_row(inner.ty()).unwrap_or_else(|| sig.effects())),
        _ => None,
    }
}

/// The analysis the threader reads once the reified rewrite has minted its
/// drivers. A driver's clauses call what the handler's clauses called, so a
/// driver reaching a threaded operation is a producer of it and its callers
/// hand it evidence; its own parameters, cells and queues, carry nothing. The
/// functions the analysis already saw keep their answers, which the rewrite
/// narrows where it answers with cells and widens where it hands a cell a
/// thunk: that thunk is forced with nothing, so what it performs reads the
/// evidence of the function that built it.
fn minted_analysis(fns: &[TypedCoreFn], latent: &Latent, flow: &ThunkFlow) -> (Latent, ThunkFlow) {
    let bodies: BTreeMap<Sym, &TypedComp> = fns.iter().map(|f| (f.name(), f.body())).collect();
    let seed: Latent = fns
        .iter()
        .map(|f| (f.name(), latent.get(&f.name()).cloned().unwrap_or_default()))
        .collect();
    let extended = prism_common::fixpoint::least_fixpoint(seed, |name, cur| {
        let mut set = latent.get(name).cloned().unwrap_or_default();
        latent::latent(bodies[name], cur, &mut set);
        set
    });
    let mut param = flow.param.clone();
    let mut ret = flow.ret.clone();
    let mut fresh = BTreeSet::new();
    for f in fns {
        param
            .entry(f.name())
            .or_insert_with(|| vec![Sig::new(); f.params().len()]);
        if let std::collections::btree_map::Entry::Vacant(entry) = ret.entry(f.name()) {
            entry.insert(Sig::new());
            fresh.insert(f.name());
        }
    }
    let mut flow = ThunkFlow {
        ret,
        param,
        carriers: flow.carriers.clone(),
    };
    // A driver answers with what its handler's clauses answered with: a
    // lambda among them performs what its body performs, and the driver's
    // callers force it with that evidence.
    loop {
        let mut changed = false;
        for f in fns.iter().filter(|f| fresh.contains(&f.name())) {
            let sig = flow::result_sig_in(f.body(), &flow::param_loc(f, &flow), &extended, &flow);
            let slot = flow.ret.entry(f.name()).or_default();
            let before = slot.len();
            slot.extend(sig);
            changed |= slot.len() != before;
        }
        if !changed {
            break;
        }
    }
    (extended, flow)
}

/// Whether `ty` is a carrier whose own residual row is closed: the one shape
/// that, kept past the scope building it, binds the row it is forced at.
fn closed_carrier(ty: &CoreType, plan: &FoldPlan, env: &VerifyEnv) -> bool {
    let CoreType::Thunk(inner) = ty else {
        return false;
    };
    let CoreType::Function(fun) = inner.result() else {
        return false;
    };
    matches!(
        residual_row(fun.body().effects(), &plan.ops, env).tail(),
        EffRow::Empty
    )
}

/// A carrier a direct call hands a callee position.
type Handed = (Sym, usize, BTreeSet<Sym>);

/// What one function does with the carriers it builds and is handed, each
/// taken as the names forcing it forces: a lambda the names its body does, a
/// read of a name that name.
///
/// A lambda stored in data, or returned at a type that binds its ambient, is
/// forced at a row its force site names and takes its evidence there. A
/// callback it forces receives that evidence, so the callback cannot be typed
/// at the one row the function itself runs at.
struct Kept<'a> {
    plan: &'a FoldPlan,
    env: &'a VerifyEnv,
    /// Each name bound to a carrier.
    bound: BTreeMap<Sym, BTreeSet<Sym>>,
    /// The carriers a store or the result holds.
    held: BTreeSet<Sym>,
    handed: Vec<Handed>,
}

impl Kept<'_> {
    fn carrier(&self, v: &TypedValue) -> Option<BTreeSet<Sym>> {
        let v = peel(innermost(v));
        let TypedValueKind::Thunk(c) = &v.kind else {
            return as_var(v).map(|name| BTreeSet::from([name]));
        };
        let closed = matches!(c.kind(), TypedCompKind::Lam(..))
            && closed_carrier(v.ty(), self.plan, self.env);
        closed.then(|| {
            let forced = walk::subterms(c).filter_map(|sub| match sub.kind() {
                TypedCompKind::App { callee, .. } => match callee.kind() {
                    TypedCompKind::Force(v) => as_var(innermost(v)),
                    _ => None,
                },
                _ => None,
            });
            forced.collect()
        })
    }

    /// Every name forcing `carrier` forces, read through each binding.
    fn forced(&self, carrier: &BTreeSet<Sym>) -> BTreeSet<Sym> {
        let mut pending: Vec<Sym> = carrier.iter().copied().collect();
        let mut forced = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if forced.insert(name) {
                pending.extend(self.bound.get(&name).into_iter().flatten());
            }
        }
        forced
    }

    /// What the carriers `f` keeps force, and what each carrier it hands a
    /// callee position does; `returned` says its result binds its own ambient.
    fn callbacks(
        f: &TypedCoreFn,
        plan: &FoldPlan,
        env: &VerifyEnv,
        returned: bool,
    ) -> (BTreeSet<Sym>, Vec<Handed>) {
        let mut kept = Kept {
            plan,
            env,
            bound: BTreeMap::new(),
            held: BTreeSet::new(),
            handed: Vec::new(),
        };
        kept.walk_comp(f.body());
        let mut tails = if returned { vec![f.body()] } else { Vec::new() };
        while let Some(c) = tails.pop() {
            match c.kind() {
                TypedCompKind::Bind(_, _, n) => tails.push(n),
                TypedCompKind::If(_, t, e) => tails.extend([t.as_ref(), e.as_ref()]),
                TypedCompKind::Case(_, arms) => tails.extend(arms.iter().map(|(_, b)| b)),
                TypedCompKind::Return(v) => kept.held.extend(kept.carrier(v).unwrap_or_default()),
                _ => {}
            }
        }
        let handed = kept.handed.iter();
        let handed = handed.map(|(callee, index, carrier)| (*callee, *index, kept.forced(carrier)));
        (kept.forced(&kept.held), handed.collect())
    }
}

impl Visit for Kept<'_> {
    fn value(&mut self, value: &TypedValue) -> bool {
        let fields: Vec<&TypedValue> = match &value.kind {
            TypedValueKind::NewtypeRepr { value, .. } => vec![value],
            TypedValueKind::Ctor { fields, .. }
            | TypedValueKind::Tuple(fields)
            | TypedValueKind::UnboxedTuple(fields) => fields.iter().collect(),
            TypedValueKind::UnboxedRecord(fields) => fields.iter().map(|(_, v)| v).collect(),
            _ => Vec::new(),
        };
        for field in fields {
            self.held.extend(self.carrier(field).unwrap_or_default());
        }
        true
    }

    fn comp(&mut self, comp: &TypedComp) -> bool {
        match comp.kind() {
            TypedCompKind::Bind(first, binder, _) => {
                if let TypedCompKind::Return(value) = first.kind() {
                    if let Some(carrier) = self.carrier(value) {
                        self.bound.insert(binder.name(), carrier);
                    }
                }
            }
            TypedCompKind::Call { callee, args, .. } => {
                for (index, arg) in args.iter().enumerate() {
                    if let Some(carrier) = self.carrier(arg) {
                        self.handed.push((*callee, index, carrier));
                    }
                }
            }
            _ => {}
        }
        true
    }
}

/// The callback parameters of each function that bind their own ambient.
///
/// A parameter does when a carrier the function keeps forces it, and when the
/// function hands it, or a lambda forcing it, to a position that itself does.
/// `signatures` are those every parameter running at its function's row gives.
fn own_ambients(
    fns: &[TypedCoreFn],
    plan: &FoldPlan,
    analysis: &StateAnalysis<'_>,
    cells: &BTreeMap<Sym, BTreeSet<usize>>,
    signatures: &BTreeMap<Sym, CoreFnSig>,
) -> BTreeMap<Sym, BTreeSet<Sym>> {
    let StateAnalysis { flow, env, .. } = analysis;
    let named = |f: &TypedCoreFn, index: usize| f.params().get(index).map(TypedBinder::name);
    // Only a carrier with a closed residual of its own binds an ambient.
    let eligible = |f: &TypedCoreFn, name: Sym| {
        f.params()
            .iter()
            .position(|parameter| parameter.name() == name)
            .is_some_and(|index| {
                let carries = flow.param.get(&f.name()).and_then(|sigs| sigs.get(index));
                carries.is_some_and(|sig| sig.iter().any(|m| plan.ops.contains(&m.id)))
                    && !cells.get(&f.name()).is_some_and(|at| at.contains(&index))
                    && closed_carrier(&f.sig().params()[index], plan, env)
            })
    };
    let by_name: BTreeMap<Sym, &TypedCoreFn> = fns.iter().map(|f| (f.name(), f)).collect();
    let mut own: BTreeMap<Sym, BTreeSet<Sym>> = BTreeMap::new();
    let mut handed = Vec::new();
    for f in fns {
        if !f.sig().params().iter().any(threads_at_position) {
            continue;
        }
        let returned = signatures
            .get(&f.name())
            .is_some_and(|sig| binds_ambient(sig.body().result()));
        let (mut kept, hands) = Kept::callbacks(f, plan, env, returned);
        kept.retain(|name| eligible(f, *name));
        if !kept.is_empty() {
            own.insert(f.name(), kept);
        }
        handed.extend(hands.into_iter().map(|hand| (f, hand)));
    }
    let mut grew = !own.is_empty();
    while grew {
        grew = false;
        for (f, (callee, index, names)) in &handed {
            let keeps = by_name
                .get(callee)
                .and_then(|callee| named(callee, *index))
                .is_some_and(|name| own.get(callee).is_some_and(|kept| kept.contains(&name)));
            for name in names.iter().filter(|name| keeps && eligible(f, **name)) {
                grew |= own.entry(f.name()).or_default().insert(*name);
            }
        }
    }
    own
}

/// The signature pass commits the evidence layout and returned operations.
/// Body construction must not infer either again from the rewritten terms.
enum BodyPlan {
    Unchanged,
    Consumer(BTreeSet<Sym>),
    Producer(Box<ProducerPlan>),
}

/// The signature a function declares once its fused operations are threaded.
///
/// A consumer's declared row is its original row with the discharged effects
/// subtracted, not whatever its rewritten tail locally reports: the handle
/// removed exactly those labels, and every call site's expectation is computed
/// from this signature. A producer's is the residual it was planned under.
fn threaded_signature(
    f: &TypedCoreFn,
    fns: &[TypedCoreFn],
    plan: &FoldPlan,
    analysis: &StateAnalysis<'_>,
    cells: &BTreeMap<Sym, BTreeSet<usize>>,
    own: Option<&BTreeSet<Sym>>,
) -> Result<(CoreFnSig, Vec<TypedBinder>, BodyPlan), String> {
    let StateAnalysis {
        ids,
        latent,
        flow,
        env,
        ..
    } = analysis;
    // A function the analysis never saw was minted by the reified rewrite
    // and performs nothing the threader answers; it keeps its shape.
    let Some(sigs) = flow.param.get(&f.name()) else {
        return Ok((f.sig().clone(), Vec::new(), BodyPlan::Unchanged));
    };
    let ops = producer_ops(f.name(), &plan.ops, latent);
    let producer = if ops.is_empty() {
        None
    } else {
        Some(plan_producer(f, &ops, plan, ids, fns, latent, env)?)
    };
    let row = producer.as_ref().map_or_else(
        || residual_row(f.sig().body().effects(), &plan.ops, env),
        |producer| producer.row.clone(),
    );
    let mut params = f.params().to_vec();
    let mut param_tys: Vec<CoreType> = f.sig().params().to_vec();
    for (index, sig) in sigs.iter().enumerate() {
        let carried: BTreeSet<Sym> = sig
            .iter()
            .map(|m| m.id)
            .filter(|id| plan.ops.contains(id))
            .collect();
        let declared = param_tys
            .get(index)
            .ok_or("more parameters in the flow than declared")?;
        if cells
            .get(&f.name())
            .is_some_and(|positions| positions.contains(&index))
        {
            continue;
        }
        // A callback a kept lambda forces is forced at the row that lambda
        // binds, so it binds its own the same way; any other runs at the
        // row this function does.
        let own = params
            .get(index)
            .is_some_and(|parameter| own.is_some_and(|own| own.contains(&parameter.name())));
        let transform = |ty: &CoreType| {
            let buried = widen_buried(ty, plan, ids, env)?;
            if carried.is_empty() || !threads_at_position(&buried) {
                Ok(stripped_type(
                    &buried,
                    plan,
                    env,
                    producer.as_ref().map(|p| &p.row),
                ))
            } else {
                let ambient = (!own || !closed_carrier(&buried, plan, env)).then_some(&row);
                threaded_thunk_type(
                    &buried,
                    &carried,
                    plan,
                    ids,
                    env,
                    ambient,
                    Some(f.sig().body().effects()),
                    Some(sig),
                )
            }
        };
        // A callback can be exposed at a closed row while its lexical
        // binder still refers to the enclosing row. Preserve both views.
        let parameter = params
            .get_mut(index)
            .ok_or("more parameters in the flow than bound")?;
        let public = transform(declared)?;
        let local = if parameter.ty() == declared {
            public.clone()
        } else {
            transform(parameter.ty())?
        };
        *parameter = TypedBinder::new(parameter.name(), local);
        param_tys[index] = public;
    }
    match producer {
        // A consumer's result follows its returned thunk when the flow says
        // the result carries fused operations.
        None => {
            let (ret_ops, returned) = returned_ops(f, plan, latent, flow);
            let declared = widen_buried(f.sig().body().result(), plan, ids, env)?;
            let mut quantifiers = f.sig().quantifiers().to_vec();
            let result = if ret_ops.is_empty() || !threads_at_position(&declared) {
                stripped_type(&declared, plan, env, None)
            } else {
                let ambient = returned_ambient(&declared, &ret_ops, plan, ids, env).map(|name| {
                    quantifiers.push(CoreQuantifier::Row(name));
                    EffRow::Var(name)
                });
                threaded_thunk_type(
                    &declared,
                    &ret_ops,
                    plan,
                    ids,
                    env,
                    ambient.as_ref(),
                    Some(f.sig().body().effects()),
                    Some(&returned),
                )?
            };
            Ok((
                CoreFnSig::new(quantifiers, param_tys, CompSig::new(result, row)),
                params,
                BodyPlan::Consumer(ret_ops),
            ))
        }
        Some(producer) => {
            // A value-threaded producer returning a fused thunk would need its
            // declared result widened; nothing does that yet.
            if producer.accumulator.is_none()
                && flow
                    .ret
                    .get(&f.name())
                    .is_some_and(|s| s.iter().any(|m| plan.ops.contains(&m.id)))
            {
                return Err("a value producer returning a thunk that carries".into());
            }
            let mut all = param_tys;
            all.extend(producer.evidence.iter().map(|b| b.ty().clone()));
            all.extend(producer.accumulator.iter().map(|b| b.ty().clone()));
            Ok((
                CoreFnSig::new(
                    producer.quantifiers.clone(),
                    all,
                    CompSig::new(producer.result.clone(), producer.row.clone()),
                ),
                params,
                BodyPlan::Producer(Box::new(producer)),
            ))
        }
    }
}

/// Thread one function under the plan, against the signatures the prepass
/// declared for every function.
fn thread_function(
    threader: &mut Threader<'_>,
    f: &TypedCoreFn,
    mut params: Vec<TypedBinder>,
    body_plan: BodyPlan,
    evs: &BTreeMap<Sym, Sym>,
) -> Option<TypedCoreFn> {
    let loc = flow::param_loc(f, threader.flow);
    threader.evidence_types.clear();
    threader.shadows.clear();
    // Source binder names are lexical, so the retype map is
    // declaration-local: a widened `g` from one instance method must not
    // leak into the next method's differently-shaped `g`.
    threader.retyped = Retyped::new();
    // A thunk-valued parameter that performs a fused operation arrives
    // already threaded whoever receives it, producer or consumer: its
    // declared type is the threaded thunk type, and every read of that
    // parameter follows it.
    let signature = threader.signatures.get(&f.name())?;
    for (param, original) in params.iter().zip(f.params()) {
        if param.ty() != original.ty() {
            threader.retyped.insert(param.name(), param.ty().clone());
        }
    }
    let row = signature.body().effects().clone();
    let quantifiers = signature.quantifiers().to_vec();
    threader.row = row.clone();
    let body = match body_plan {
        BodyPlan::Unchanged => return Some(f.clone()),
        BodyPlan::Consumer(ret_ops) => {
            let result_row = thunk_row(signature.body().result())
                .filter(|_| !ret_ops.is_empty())
                .cloned();
            // The function already binds this row. A returned lambda may not
            // quantify it again.
            threader.scheme_row = result_row
                .as_ref()
                .and_then(|row| match row.tail() {
                    EffRow::Var(name) => Some(*name),
                    _ => None,
                })
                .filter(|name| {
                    quantifiers
                        .iter()
                        .any(|q| matches!(q, CoreQuantifier::Row(bound) if bound == name))
                });
            let body = match result_row {
                Some(result_row) => {
                    threader.rewrite_tail(f.body(), &loc, evs, &result_row, &ret_ops)
                }
                None => threader.rewrite(f.body(), &loc, evs),
            };
            threader.scheme_row = None;
            body
        }
        BodyPlan::Producer(producer) => {
            for binder in &producer.evidence {
                threader
                    .evidence_types
                    .insert(binder.name(), binder.ty().clone());
            }
            // Each handler's evidence hides the next one out: a mask in the body
            // reads through this chain to the handler it reaches.
            for outer in &producer.evidence {
                if let Some(inner) = names::ev_inner(outer.name().as_str()) {
                    threader.shadows.insert(Sym::from(inner), outer.name());
                }
            }
            // A top-level producer in an early-exit program threads a stepped
            // accumulator, and its guards consume the same one Step decision a
            // handle scope would have published for it. A value producer
            // threads under its own abort, if any.
            let body = if let Some(accumulator) = &producer.accumulator {
                threader.step.clone_from(&producer.step);
                let body = threader.thread_st(f.body(), evs, &loc, accumulator);
                threader.step = None;
                body
            } else {
                threader.abort.clone_from(&producer.abort);
                let early = producer.abort.is_some();
                let body = threader.thread_val(f.body(), evs, &loc, early);
                threader.abort = None;
                body
            };
            let body = body?;
            // A producer's declared row is its ambient, and its body has to end
            // there. A call to a consumer of the effect this function also
            // produces keeps the function's own declared residual instead, which
            // is a second open tail beside the ambient, and no rule unions two.
            if let (EffRow::Var(ambient), EffRow::Var(tail)) =
                (producer.row.tail(), body.sig().effects().tail())
            {
                if ambient != tail {
                    return threader.bail(
                        "a consumer called where its residual row is not this scope's ambient",
                    );
                }
            }
            params = producer.params(&params);
            Some(body)
        }
    };
    threader.row = EffRow::Empty;
    let body = body?;
    let sig = CoreFnSig::new(
        quantifiers,
        params.iter().map(|p| p.ty().clone()).collect(),
        CompSig::new(body.sig().result().clone(), row),
    );
    Some(TypedCoreFn::new(
        f.name(),
        params,
        body,
        sig,
        f.dict_arity(),
    ))
}
