//! Typed scope-directed arena lowering: the `Elaborated -> ArenaPrepared`
//! transition.
//!
//! Constructors built under `with_arena` become allocations followed by in-place
//! initialization:
//!
//! ```text
//!   let cell = alloc(|fields|) in init_at(cell, Ctor(C, fields))
//! ```
//!
//! The direct call graph defines `arena_only` as
//! `arena_reachable \ otherwise_reachable`.
//!
//! The rewrite introduces `alloc`, invalidating the affected rows from
//! elaboration. This phase rewrites terms and re-establishes those witnesses.
//!
//! Terms and rows propagate differently:
//!
//!   - **Terms** are rewritten only in `arena_only` functions, and never inside a
//!     thunk because a closure's layout is not `init_at`-shaped.
//!   - **Rows** widen wherever the new operation becomes reachable, including
//!     unchanged functions. A thunk passed to `with_arena` gains the label even
//!     when its enclosing function does not.
//!
//! `Widen` adds the label only where a node's checking rule derives it. `Return`
//! remains pure even when it suspends an effectful computation.
//!
//! Widening stops at the `with_arena` thunk, whose type already includes `Alloc`.
//! Programs whose `alloc` escapes all matching handlers are rejected.

use prism_common::worklist::{self, Stk};
use std::collections::{BTreeMap, BTreeSet};
use std::{iter, ptr};

use crate::core::builtins::Builtin;
use crate::core::OpGrades;
use crate::types::ty::{EffRow, Label};
use crate::types::Type;
use prism_common::fresh::Fresh;
use prism_common::sym::Sym;
use prism_syntax::ast::Grade;
use prism_syntax::error::TypedCoreEffectLoweringFailure;
use prism_syntax::names::{self, ALLOC_OP, ENTRY_POINT};

use super::super::specialize_support::Rewrite;
use super::super::verify::VerifyEnv;
use super::super::{
    verify, ArenaPrepared, CompSig, CoreFnSig, CoreInstantiation, CoreQuantifier, CoreType,
    TypedBinder, TypedComp, TypedCompKind, TypedCore, TypedCoreFn, TypedHandler, TypedValue,
    TypedValueKind, UncheckedTypedCore,
};
use super::peel;
use super::walk::{any_subcomp, each_subcomp, each_value, subcomps};

/// The binder hint for a cell an allocator handed out.
const ARENA_CELL: &str = "arena_cell";

/// The binder hint for the region token `arena_enter` returns.
const ARENA_TOK: &str = "arena_tok";

/// The binder hint for a handler activation's result, promoted by `arena_exit`.
const ARENA_OUT: &str = "arena_out";

/// The type quantifier of the `arena_exit` verifier signature.
const ARENA_EXIT_QUANTIFIER: &str = "arena_a@";

/// Seed the verifier signatures of the region hook builtins this pass emits.
///
/// `arena_enter : () -> Int` is the activation-depth token; `arena_exit :
/// forall a. (Int, a) -> a` threads token and result through, so the bracket is
/// data-dependent and no flow-respecting simplification can separate or drop
/// it. Neither is surface-callable, so overrides are their only signature
/// source.
pub fn insert_builtin_sigs(env: &mut VerifyEnv) {
    let int = CoreType::Source(Type::Int);
    env.insert_builtin_override(
        Builtin::ArenaEnter,
        CoreFnSig::new(
            Vec::new(),
            Vec::new(),
            CompSig::new(int.clone(), EffRow::Empty),
        ),
    );
    let a = Sym::from(ARENA_EXIT_QUANTIFIER);
    let var = CoreType::Source(Type::Var(a));
    env.insert_builtin_override(
        Builtin::ArenaExit,
        CoreFnSig::new(
            vec![CoreQuantifier::Type(a)],
            vec![int, var.clone()],
            CompSig::new(var, EffRow::Empty),
        ),
    );
}

/// Rewrite constructors built under a `with_arena` scope into `alloc` +
/// `init_at`, re-establishing every witness the new operation invalidates.
///
/// A no-op on a program that installs no `Alloc` handler (the common case): the
/// tree is unchanged and only the phase marker moves. That path is verified too,
/// so the marker is never a claim about an unchecked tree.
///
/// # Errors
/// [`TypedCoreEffectLoweringFailure::Verification`] if the prepared tree does not
/// verify.
pub fn prepare(
    fns: Vec<TypedCoreFn>,
    env: &VerifyEnv,
) -> Result<TypedCore<ArenaPrepared>, TypedCoreEffectLoweringFailure> {
    prepare_graded(fns, env, &OpGrades::new(), true)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Lifetime {
    Closed,
    Aborting,
    Suspending,
}

// An installer can be shared by several instantiations. Use its least
// restrictive caller. Only a never-resumed operation can unwind a live
// stack region. Resumable calls and open rows require ordinary storage.
fn lifetime(
    fns: &[TypedCoreFn],
    installers: &BTreeSet<Sym>,
    env: &VerifyEnv,
    grades: &OpGrades,
) -> Lifetime {
    let arities: BTreeMap<_, _> = fns
        .iter()
        .filter(|f| installers.contains(&f.name()))
        .map(|f| (f.name(), f.params().len()))
        .collect();
    let mut mode = Lifetime::Closed;
    for f in fns {
        walk_arena(
            f.body(),
            |_| true,
            |c| {
                let TypedCompKind::Call { callee, args, .. } = c.kind() else {
                    return;
                };
                if !installers.contains(callee) || mode == Lifetime::Suspending {
                    return;
                }
                let row = c.sig().effects();
                if arities.get(callee) != Some(&args.len()) || !matches!(row.tail(), EffRow::Empty)
                {
                    mode = Lifetime::Suspending;
                    return;
                }
                for label in row.labels() {
                    let mut ops = env
                        .operations()
                        .iter()
                        .filter(|(_, sig)| sig.effect().name == label.name)
                        .peekable();
                    if ops.peek().is_none()
                        || !ops.all(|(op, _)| grades.get(op) == Some(&Grade::Never))
                    {
                        mode = Lifetime::Suspending;
                        return;
                    }
                    mode = Lifetime::Aborting;
                }
            },
        );
    }
    mode
}

pub(super) fn prepare_graded(
    mut fns: Vec<TypedCoreFn>,
    env: &VerifyEnv,
    grades: &OpGrades,
    specialize: bool,
) -> Result<TypedCore<ArenaPrepared>, TypedCoreEffectLoweringFailure> {
    let installers = installers(&fns);
    if installers.is_empty() {
        return finish(fns, env);
    }
    // The cell type and the row label are read from the checked declaration of
    // the operation being performed, never named here: `init_at` is the proof
    // that this allocator's cell now holds this constructor, so the node and the
    // declaration must agree by construction rather than by coincidence.
    let Some(alloc) = env.operation(Sym::new(ALLOC_OP)) else {
        return finish(fns, env);
    };
    let alloc = Alloc {
        cell: alloc.result().clone(),
        label: alloc.effect().clone(),
    };
    let roots = arena_roots(&fns, &installers);
    let lifetime = lifetime(&fns, &installers, env, grades);
    if lifetime == Lifetime::Suspending {
        return finish(fns, env);
    }
    let graph = direct_graph(&fns);
    let arena_reachable = closure(&roots, &graph);
    let otherwise = closure(
        &iter::once(Sym::new(ENTRY_POINT)).collect(),
        &otherwise_graph(&fns, &installers),
    );
    // An error payload can outlive the activation without passing through
    // its return clause. Keep constructors on the heap in this case. Scratch
    // storage still requires a proof that it dies before any transfer.
    let mut arena_only: BTreeSet<Sym> = if lifetime == Lifetime::Closed {
        arena_reachable.difference(&otherwise).copied().collect()
    } else {
        BTreeSet::new()
    };

    let graph = if specialize && specialize_builder(&mut fns, &mut arena_only, &otherwise) {
        direct_graph(&fns)
    } else {
        graph
    };
    let gains = gains(&fns, &arena_only, &graph);
    let mut widen = Widen {
        lifetime,
        alloc: &alloc,
        gains: &gains,
        fresh: Fresh::new(),
        locals: BTreeMap::new(),
    };
    let fns = fns
        .iter()
        .map(|f| {
            let cx = Cx {
                rewriting: arena_only.contains(&f.name()),
                installer: installers.contains(&f.name()),
            };
            let body = widen.comp(f.body(), &cx);
            let sig = fn_sig_for(f.sig(), gains.contains(&f.name()), &alloc);
            TypedCoreFn::new(f.name(), f.params().to_vec(), body, sig, f.dict_arity())
        })
        .collect();
    finish(fns, env)
}

// One small recursive builder per program. Recursion justifies the code
// budget: the additional body can remove a heap allocation on every step.
const BUILDER_LIMIT: usize = 64;
const BUILDER_NAME: &str = "arena_helper";

struct Redirect {
    arity: usize,
    from: Sym,
    to: Sym,
}

impl Rewrite for Redirect {
    type Ctx = ();

    fn after_comp(&mut self, _: &TypedComp, mut c: TypedComp, (): &()) -> TypedComp {
        if let TypedCompKind::Call { callee, args, .. } = &mut c.kind {
            if *callee == self.from && args.len() == self.arity {
                *callee = self.to;
            }
        }
        c
    }
}

// A call under a closure may run after the region has closed. Exclude
// such owners entirely rather than widening the closure's convention.
fn direct_body(f: &TypedCoreFn) -> bool {
    let mut direct = true;
    walk_arena(
        f.body(),
        |_| {
            direct = false;
            false
        },
        |_| {},
    );
    direct && !installs_handler(f.body())
}

fn specialize_builder(
    fns: &mut Vec<TypedCoreFn>,
    arena_only: &mut BTreeSet<Sym>,
    ordinary: &BTreeSet<Sym>,
) -> bool {
    // A caller returning a graph might promote the entire clone's output,
    // paying for every cell twice. Only divert direct scalar consumers.
    let consumes = |f: &TypedCoreFn| {
        arena_only.contains(&f.name())
            && matches!(
                f.sig().body().result(),
                CoreType::Source(Type::Int | Type::Float | Type::Bool | Type::Unit)
            )
            && direct_body(f)
    };
    let mut targets = BTreeSet::new();
    for f in fns.iter().filter(|f| consumes(f)) {
        all_calls(f.body(), &mut targets);
    }
    let Some(builder) = fns.iter().find(|f| {
        targets.contains(&f.name())
            && ordinary.contains(&f.name())
            && f.sig().quantifiers().is_empty()
            && f.sig().body().effects() == &EffRow::Empty
            && subcomps(f.body()).take(BUILDER_LIMIT + 1).count() <= BUILDER_LIMIT
            && direct_body(f)
            && rewrites(f.body())
            && subcomps(f.body()).any(|c| {
                matches!(c.kind(),
                TypedCompKind::Call { callee, .. } if *callee == f.name())
            })
    }) else {
        return false;
    };
    let to = Sym::from(names::lowered(BUILDER_NAME, 0));
    if fns.iter().any(|f| f.name() == to) {
        return false;
    }
    let mut redirect = Redirect {
        arity: builder.params().len(),
        from: builder.name(),
        to,
    };
    let mut version = redirect.rewrite_function_from_hooks(builder, &());
    version.name = to;
    for f in fns.iter_mut().filter(|f| consumes(f)) {
        f.body = redirect.rewrite_comp_from_hooks(f.body(), &());
    }
    arena_only.insert(to);
    fns.push(version);
    true
}

/// The checked declaration of the operation this pass performs.
struct Alloc {
    /// What the allocator hands out (`Arena.Cell`).
    cell: CoreType,
    /// The row label the operation carries (`Alloc`).
    label: Label,
}

// Verify, then stamp. The marker is never forged around an unverified tree.
fn finish(
    fns: Vec<TypedCoreFn>,
    env: &VerifyEnv,
) -> Result<TypedCore<ArenaPrepared>, TypedCoreEffectLoweringFailure> {
    match verify(UncheckedTypedCore::<ArenaPrepared>::new(fns), env) {
        Ok(out) => Ok(out),
        Err(violations) => Err(TypedCoreEffectLoweringFailure::Verification {
            first: violations
                .first()
                .map_or_else(String::new, ToString::to_string),
            count: violations.len(),
        }),
    }
}

/// Functions whose body installs an `Alloc` handler. Recognized structurally, so
/// no handler name is hardcoded.
fn installers(fns: &[TypedCoreFn]) -> BTreeSet<Sym> {
    fns.iter()
        .filter(|f| handles_alloc(f.body()))
        .map(TypedCoreFn::name)
        .collect()
}

/// Whether `c` (or a sub-computation) is a `Handle` whose clauses include
/// `alloc`. Shared with higher-order specialization, which declines to clone a
/// function this recognizes so an installer's callable stays a distinct thunk
/// argument for [`arena_roots`] to find.
pub(crate) fn handles_alloc(c: &TypedComp) -> bool {
    any_subcomp(c, nested_alloc_handler)
}

/// Whether `c` (or a sub-computation) installs a handler, i.e. is a `Handle`.
/// The superset of [`handles_alloc`] over every effect label, not just `alloc`.
/// Higher-order specialization declines to clone a function this recognizes: a
/// handler installer's handled computation is a thunk argument, and the
/// effect-lowering passes recognize the installer by that thunk -- arena routes
/// region roots through it, and the reified state lowering keys its handler
/// frames on it. Splicing a constant callable into the clone
/// inlines the thunk away, which the erasures fuse over on the fast tiers but
/// which faults on the reified tier, so the clone would make a tier observable.
pub(crate) fn installs_handler(c: &TypedComp) -> bool {
    any_subcomp(c, |node| {
        matches!(node.kind(), TypedCompKind::Handle { .. })
    })
}

// Arena discovery follows thunks stored in boxed data. An installer
// entry may be excluded without excluding other uses of the same name.
fn walk_arena<'a>(
    root: &'a TypedComp,
    mut include: impl FnMut(&TypedComp) -> bool,
    mut visit: impl FnMut(&'a TypedComp),
) {
    enum Node<'a> {
        C(&'a TypedComp),
        V(&'a TypedValue),
    }
    worklist::visit(Node::C(root), |node, pending| {
        let start = pending.len();
        match node {
            Node::C(c) => {
                visit(c);
                each_value(c, &mut |v| pending.push(Node::V(v)));
                each_subcomp(c, &mut |child| pending.push(Node::C(child)));
            }
            Node::V(v) => match v.kind() {
                TypedValueKind::Thunk(body) if include(body) => pending.push(Node::C(body)),
                TypedValueKind::Reinterpret(inner)
                | TypedValueKind::NewtypeRepr { value: inner, .. } => pending.push(Node::V(inner)),
                TypedValueKind::Ctor { fields, .. } | TypedValueKind::Tuple(fields) => {
                    pending.extend(fields.iter().map(Node::V));
                }
                _ => {}
            },
        }
        pending[start..].reverse();
    });
}

/// The arena roots: the entry functions of the thunks passed to an installer at
/// each of its call sites. ANF binds the thunk to a variable and passes the
/// variable, so each function first maps its `var -> thunk` bindings, then
/// resolves each installer argument against that map. A thunk that does not
/// monomorphically name a function contributes nothing, leaving that site
/// un-reified.
fn arena_roots(fns: &[TypedCoreFn], installers: &BTreeSet<Sym>) -> BTreeSet<Sym> {
    let mut roots = BTreeSet::new();
    for f in fns {
        let mut thunks: BTreeMap<Sym, &TypedComp> = BTreeMap::new();
        thunk_bindings(f.body(), &mut thunks);
        collect_roots(f.body(), installers, &thunks, &mut roots);
    }
    roots
}

/// Map every var bound to a thunk literal to that thunk's body, so an installer
/// call passing the variable can be resolved. Descends into thunk values too: a
/// binding inside a loop body or closure (elaborated as a suspended
/// computation) is as resolvable as one at the top of the function, and
/// post-elaboration binder names are fresh, so one flat map per function cannot
/// collide across scopes.
fn thunk_bindings<'a>(c: &'a TypedComp, out: &mut BTreeMap<Sym, &'a TypedComp>) {
    walk_arena(
        c,
        |_| true,
        |c| {
            if let TypedCompKind::Bind(m, x, _) = c.kind() {
                if let TypedCompKind::Return(v) = m.kind() {
                    if let TypedValueKind::Thunk(body) = &peel(v).kind {
                        out.insert(x.name(), body);
                    }
                }
            }
        },
    );
}

/// Find installer calls anywhere in `c`, descending into thunk values: a
/// `with_arena` call inside a loop body or closure installs its handler exactly
/// as one written at the top of the function does.
fn collect_roots<'a>(
    c: &'a TypedComp,
    installers: &BTreeSet<Sym>,
    thunks: &BTreeMap<Sym, &'a TypedComp>,
    out: &mut BTreeSet<Sym>,
) {
    walk_arena(
        c,
        |_| true,
        |c| {
            if let TypedCompKind::Call { callee, args, .. } = c.kind() {
                if installers.contains(callee) {
                    for a in args {
                        match &peel(a).kind {
                            TypedValueKind::Thunk(body) => calls_deep(body, out),
                            TypedValueKind::Var { name, .. } => {
                                if let Some(body) = thunks.get(name) {
                                    calls_deep(body, out);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        },
    );
}

/// Every direct call head anywhere in `c`, descending through thunks (unlike
/// [`all_calls`]), so a root nested in a lambda inside the thunk is still found.
fn calls_deep(c: &TypedComp, out: &mut BTreeSet<Sym>) {
    walk_arena(
        c,
        |_| true,
        |c| {
            if let TypedCompKind::Call { callee, .. } = c.kind() {
                out.insert(*callee);
            }
        },
    );
}

/// Every direct call head in `c`'s own body, not descending into thunk values (a
/// thunk is a deferred computation, not a call the enclosing function makes).
fn all_calls(c: &TypedComp, out: &mut BTreeSet<Sym>) {
    worklist::visit(c, |c, pending| {
        if let TypedCompKind::Call { callee, .. } = c.kind() {
            out.insert(*callee);
        }
        each_subcomp(c, &mut |child| pending.push(child));
    });
}

/// The direct call graph.
fn direct_graph(fns: &[TypedCoreFn]) -> BTreeMap<Sym, BTreeSet<Sym>> {
    fns.iter()
        .map(|f| {
            let mut callees = BTreeSet::new();
            all_calls(f.body(), &mut callees);
            (f.name(), callees)
        })
        .collect()
}

/// The non-arena call graph, for the `otherwise_reachable` side of the
/// subtraction: every named call head in a function's body, descending into
/// thunk values (a loop body or closure runs in its creator's own context),
/// EXCEPT the entry thunks passed to installers, which run under the installed
/// handler and are precisely the arena side. Without the carve-out every arena
/// entry would also count as otherwise-reachable and nothing could be reified;
/// without the thunk descent a function called from an ordinary loop body would
/// be invisible here and could be misclassified arena-only.
fn otherwise_graph(
    fns: &[TypedCoreFn],
    installers: &BTreeSet<Sym>,
) -> BTreeMap<Sym, BTreeSet<Sym>> {
    fns.iter()
        .map(|f| {
            let mut thunks = BTreeMap::new();
            thunk_bindings(f.body(), &mut thunks);
            let mut skip = BTreeSet::new();
            installer_entry_bodies(f.body(), installers, &thunks, &mut skip);
            let mut callees = BTreeSet::new();
            calls_outside_arenas(f.body(), &skip, &mut callees);
            (f.name(), callees)
        })
        .collect()
}

/// The identity of one thunk body, for the installer-entry carve-out. The
/// var-bound case resolves to the literal at its binding site, so the address
/// identifies the same body either way it is reached.
fn body_id(body: &TypedComp) -> usize {
    ptr::from_ref::<TypedComp>(body) as usize
}

/// The body identities of every thunk passed to an installer call in `c`.
fn installer_entry_bodies<'a>(
    c: &'a TypedComp,
    installers: &BTreeSet<Sym>,
    thunks: &BTreeMap<Sym, &'a TypedComp>,
    out: &mut BTreeSet<usize>,
) {
    walk_arena(
        c,
        |_| true,
        |c| {
            if let TypedCompKind::Call { callee, args, .. } = c.kind() {
                if installers.contains(callee) {
                    for a in args {
                        match &peel(a).kind {
                            TypedValueKind::Thunk(body) => {
                                out.insert(body_id(body));
                            }
                            TypedValueKind::Var { name, .. } => {
                                if let Some(body) = thunks.get(name) {
                                    out.insert(body_id(body));
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        },
    );
}

/// Every named call head in `c`, descending into thunk values except the
/// carved-out installer entries.
fn calls_outside_arenas(c: &TypedComp, skip: &BTreeSet<usize>, out: &mut BTreeSet<Sym>) {
    walk_arena(
        c,
        |body| !skip.contains(&body_id(body)),
        |c| {
            if let TypedCompKind::Call { callee, .. } = c.kind() {
                out.insert(*callee);
            }
        },
    );
}

/// Transitive closure of `roots` over `graph`.
fn closure(roots: &BTreeSet<Sym>, graph: &BTreeMap<Sym, BTreeSet<Sym>>) -> BTreeSet<Sym> {
    let mut visited: BTreeSet<Sym> = BTreeSet::new();
    let mut stack: Vec<Sym> = roots.iter().copied().collect();
    while let Some(n) = stack.pop() {
        if !visited.insert(n) {
            continue;
        }
        if let Some(succ) = graph.get(&n) {
            stack.extend(succ.iter().copied());
        }
    }
    visited
}

/// The functions whose row gains the label: those the rewrite makes perform the
/// operation directly, plus their transitive direct callers. A least fixpoint
/// over the direct call graph, which is the propagation rows themselves follow: a
/// call in computation position carries its callee's row, while a call suspended
/// under a thunk carries it only into that thunk's witness.
fn gains(
    fns: &[TypedCoreFn],
    arena_only: &BTreeSet<Sym>,
    graph: &BTreeMap<Sym, BTreeSet<Sym>>,
) -> BTreeSet<Sym> {
    let op = Sym::new(ALLOC_OP);
    let seed: BTreeMap<Sym, BTreeSet<Sym>> = fns
        .iter()
        .map(|f| {
            let mut own = BTreeSet::new();
            if arena_only.contains(&f.name()) && rewrites(f.body()) {
                own.insert(op);
            }
            (f.name(), own)
        })
        .collect();
    prism_common::fixpoint::least_fixpoint(seed, |name, cur| {
        let mut s = BTreeSet::new();
        for callee in graph.get(name).into_iter().flatten() {
            if cur.get(callee).is_some_and(|c| !c.is_empty()) {
                s.insert(op);
            }
        }
        s
    })
    .into_iter()
    .filter(|(_, ops)| !ops.is_empty())
    .map(|(name, _)| name)
    .collect()
}

/// Whether [`Widen`] has a rewrite site in this body: the same recursion it
/// performs, so the two never disagree about who allocates.
fn rewrites(c: &TypedComp) -> bool {
    let mut pending = vec![c];
    while let Some(node) = pending.pop() {
        if is_rewrite_site(node) {
            return true;
        }
        if !nested_alloc_handler(node) {
            each_subcomp(node, &mut |child| pending.push(child));
        }
    }
    false
}

/// `Return` of a boxed constructor or boxed tuple: the shape an allocator can
/// hand out a cell for.
fn is_rewrite_site(c: &TypedComp) -> bool {
    match c.kind() {
        TypedCompKind::Return(v) => matches!(
            peel(v).kind,
            TypedValueKind::Ctor { .. } | TypedValueKind::Tuple(_)
        ),
        _ => false,
    }
}

/// A nested `alloc` handler re-services allocation, so its subtree belongs to
/// that handler rather than being reified twice.
fn nested_alloc_handler(c: &TypedComp) -> bool {
    matches!(c.kind(), TypedCompKind::Handle { ops, .. }
        if ops.arms().iter().any(|op| op.name().as_str() == ALLOC_OP))
}

/// A function's declared signature after the rewrite. The body's row must be a
/// subrow of the declared one, so a body that gained the label forces the
/// declaration to carry it. Everything else is left exactly as elaboration wrote
/// it: the parameters, because the rewrite never changes what a function is
/// handed, and the result, because the body is checked against it by subtyping
/// and a rewrite would discard the generality elaboration proved.
fn fn_sig_for(sig: &CoreFnSig, gained: bool, alloc: &Alloc) -> CoreFnSig {
    if !gained {
        return sig.clone();
    }
    CoreFnSig::new(
        sig.quantifiers().to_vec(),
        sig.params().to_vec(),
        CompSig::new(
            sig.body().result().clone(),
            alloc.widen(sig.body().effects()),
        ),
    )
}

impl Alloc {
    fn present(&self, row: &EffRow) -> bool {
        row.labels().iter().any(|l| l.name == self.label.name)
    }

    /// Add the one label the rewrite introduced, leaving every other row exactly
    /// as elaboration wrote it. Rows are unions of leaf rows, so a union with the
    /// singleton is precisely the widened row.
    fn widen(&self, row: &EffRow) -> EffRow {
        if self.present(row) {
            return row.clone();
        }
        EffRow::canonical(
            row.labels()
                .into_iter()
                .cloned()
                .chain(iter::once(self.label.clone())),
            row.tail().clone(),
        )
    }

    /// Whether forcing a thunk with this witness now performs the operation.
    ///
    /// Only the thunk's own row counts. A thunk whose result is a closure that
    /// allocates performs nothing when forced: forcing hands back the closure,
    /// and the operation is the caller's at the application that runs it.
    fn in_thunk(&self, ty: &CoreType) -> bool {
        match ty {
            CoreType::Thunk(sig) => self.present(sig.effects()),
            _ => false,
        }
    }

    /// Carry the introduced label from a rewritten operand into the type a
    /// representation-preserving coercion converts it to.
    ///
    /// Elaboration inserts such a coercion wherever a value's own witness and
    /// the witness its position expects differ only by a row relabelling. The
    /// rewrite widens the operand, and the target must follow it in the same
    /// positions or the coercion claims a purity the operand no longer has,
    /// which is a laundering the verifier refuses. Only the label this pass
    /// introduces moves, and only where the operand carries it; every other
    /// part of the target is left exactly as elaboration wrote it.
    fn widen_like(&self, target: &CoreType, operand: &CoreType) -> CoreType {
        // Only the answer of each signature is paired with the operand's, so
        // the two types are walked down that one spine and rebuilt back up it.
        let (mut target, mut operand) = (target, operand);
        let mut spine = Vec::new();
        loop {
            let (below, beside, function) = match (target, operand) {
                (CoreType::Thunk(target), CoreType::Thunk(operand)) => {
                    (&**target, &**operand, None)
                }
                (CoreType::Function(target), CoreType::Function(operand))
                    if target.params().len() == operand.params().len() =>
                {
                    (target.body(), operand.body(), Some(&**target))
                }
                _ => break,
            };
            spine.push((self.widen_effects_like(below, beside), function));
            (target, operand) = (below.result(), beside.result());
        }
        spine
            .into_iter()
            .rev()
            .fold(target.clone(), |result, (effects, function)| {
                let sig = CompSig::new(result, effects);
                match function {
                    Some(function) => CoreType::Function(Box::new(CoreFnSig::new(
                        function.quantifiers().to_vec(),
                        function.params().to_vec(),
                        sig,
                    ))),
                    None => CoreType::Thunk(Box::new(sig)),
                }
            })
    }

    fn widen_effects_like(&self, target: &CompSig, operand: &CompSig) -> EffRow {
        if self.present(operand.effects()) {
            self.widen(target.effects())
        } else {
            target.effects().clone()
        }
    }

    /// Whether a closure witness now abstracts the operation.
    fn in_function(&self, ty: &CoreType) -> bool {
        match ty {
            CoreType::Function(sig) => self.present(sig.body().effects()),
            _ => false,
        }
    }
}

/// Whether this function's terms are rewritten. Rows widen everywhere; terms
/// only inside `arena_only`; region brackets only around the alloc-handling
/// `Handle` nodes of installer functions.
struct Cx {
    rewriting: bool,
    installer: bool,
}

struct Widen<'a> {
    lifetime: Lifetime,
    alloc: &'a Alloc,
    gains: &'a BTreeSet<Sym>,
    fresh: Fresh,
    /// The rewritten type of each `let`-bound name currently in scope.
    ///
    /// A binder holds what its computation returns, so a bound closure whose
    /// body now allocates changes type at the binder. Every reference to it
    /// must change with it, and a reference is visited long after the binder
    /// that gave it its type, so the new type is carried down here rather than
    /// discovered at the occurrence.
    locals: BTreeMap<Sym, CoreType>,
}

impl Rewrite for Widen<'_> {
    type Ctx = Cx;

    /// A thunk's witness is its body's signature exactly, so a thunk whose body
    /// widened must be re-witnessed here. This is the step that carries the label
    /// out of a rewritten function and into the closure a caller passes around,
    /// which is how it reaches `with_arena`'s parameter without ever entering the
    /// row of the function that builds the thunk.
    ///
    /// A coercion's target follows its operand for the same reason: a let-bound
    /// closure whose body allocates reaches its binder through a
    /// representation-preserving relabelling, and a target left at the row
    /// elaboration wrote would coerce the widened closure back to a pure one.
    async fn value_step(&mut self, stk: &mut Stk, value: &TypedValue, cx: &Cx) -> TypedValue {
        let out = self.descend_value_step(stk, value, cx).await;
        match &out.kind {
            TypedValueKind::Thunk(body) => TypedValue::new(
                CoreType::Thunk(Box::new(body.sig().clone())),
                out.into_parts().1,
            ),
            TypedValueKind::Reinterpret(operand) => {
                let ty = self.alloc.widen_like(out.ty(), operand.ty());
                TypedValue::new(ty, out.into_parts().1)
            }
            // A reference is witnessed by its binder, so one naming a binder
            // this pass retyped follows it. Only the introduced label moves:
            // the occurrence keeps whatever instantiation elaboration wrote,
            // which is why the binder's type is carried into the stored one
            // rather than replacing it.
            TypedValueKind::Var { name, .. } => match self.locals.get(name) {
                Some(bound) => {
                    let ty = self.alloc.widen_like(out.ty(), bound);
                    TypedValue::new(ty, out.into_parts().1)
                }
                None => out,
            },
            _ => out,
        }
    }

    async fn comp_step(&mut self, stk: &mut Stk, comp: &TypedComp, cx: &Cx) -> TypedComp {
        if cx.rewriting && is_rewrite_site(comp) {
            let TypedCompKind::Return(ctor) = comp.kind() else {
                unreachable!("a rewrite site is a Return by construction")
            };
            return self.split_alloc(ctor);
        }
        // A nested `alloc` handler owns its subtree's allocations. Rows inside it
        // still widen: a call it makes to a rewritten function performs that
        // function's operation, which this scope does not service.
        let inner = Cx {
            rewriting: cx.rewriting && !nested_alloc_handler(comp),
            installer: cx.installer,
        };
        let out = match comp.kind() {
            TypedCompKind::Bind(..) => self.bind(stk, comp, &inner).await,
            _ => self.descend_comp_step(stk, comp, &inner).await,
        };
        let out = self.retype(out);
        // Each alloc-handling `Handle` in an installer is one region activation:
        // bracket it with the runtime enter/exit hooks.
        if cx.installer && nested_alloc_handler(&out) {
            return self.bracket_region(out);
        }
        out
    }
}

impl Widen<'_> {
    /// Bracket one alloc-handling `Handle` with the runtime region hooks:
    ///
    /// ```text
    ///   let tok = arena_enter() in
    ///   let out = handle ... in
    ///   arena_exit(tok, out)
    /// ```
    ///
    /// One region per handler activation. The token makes the bracket
    /// data-dependent (enter feeds exit, exit produces the activation's
    /// result), so no flow-respecting simplification can drop or reorder it,
    /// and the runtime traps on any unbalanced pairing. `arena_exit` promotes
    /// whatever escapes the activation before the region is reclaimed, so it
    /// must see the final result, which is why the bracket wraps the whole
    /// `Handle` (return clause included) rather than editing its clauses.
    ///
    /// An exotic handler whose result is not a source type cannot carry the
    /// exit instantiation; it is left unbracketed, which is sound because
    /// `bump` without an open region delegates to the ordinary allocator.
    fn bracket_region(&mut self, handle: TypedComp) -> TypedComp {
        let CoreType::Source(result_src) = handle.sig().result() else {
            return handle;
        };
        let result_src = result_src.clone();
        let result = handle.sig().result().clone();
        let effects = handle.sig().effects().clone();
        let int = CoreType::Source(Type::Int);
        let tok = TypedBinder::new(
            Sym::from(names::lowered(ARENA_TOK, self.fresh.bump())),
            int.clone(),
        );

        let enter = TypedComp::new(
            CompSig::new(int.clone(), EffRow::Empty),
            TypedCompKind::StrBuiltin {
                op: Builtin::ArenaEnter,
                instantiation: Vec::new(),
                args: Vec::new(),
            },
        );
        if self.lifetime == Lifetime::Aborting {
            // No constructor is region-owned here. Release on both normal
            // completion and abandonment, leaving the actual result untouched.
            let unit = CoreType::Source(Type::Unit);
            let cleanup = TypedComp::new(
                CompSig::new(unit.clone(), EffRow::Empty),
                TypedCompKind::StrBuiltin {
                    op: Builtin::ArenaExit,
                    instantiation: vec![CoreInstantiation::Type(Type::Unit)],
                    args: vec![
                        super::abi::var(tok.name().as_str(), int),
                        TypedValue::new(unit, TypedValueKind::Unit),
                    ],
                },
            );
            // Keep the allocation driver separate from the cleanup bracket.
            let guarded = TypedComp::new(
                handle.sig().clone(),
                TypedCompKind::Handle {
                    body: Box::new(handle),
                    return_binder: None,
                    return_body: None,
                    finally_body: Some(Box::new(cleanup)),
                    ops: TypedHandler::new(Vec::new()).expect("empty handler"),
                },
            );
            return TypedComp::new(
                CompSig::new(result, effects),
                TypedCompKind::Bind(Box::new(enter), tok, Box::new(guarded)),
            );
        }
        let out = TypedBinder::new(
            Sym::from(names::lowered(ARENA_OUT, self.fresh.bump())),
            result.clone(),
        );
        let exit = TypedComp::new(
            CompSig::new(result.clone(), EffRow::Empty),
            TypedCompKind::StrBuiltin {
                op: Builtin::ArenaExit,
                instantiation: vec![CoreInstantiation::Type(result_src)],
                args: vec![
                    TypedValue::new(
                        int,
                        TypedValueKind::Var {
                            name: tok.name(),
                            instantiation: Vec::new(),
                        },
                    ),
                    TypedValue::new(
                        result.clone(),
                        TypedValueKind::Var {
                            name: out.name(),
                            instantiation: Vec::new(),
                        },
                    ),
                ],
            },
        );
        let after = TypedComp::new(
            CompSig::new(result.clone(), effects.clone()),
            TypedCompKind::Bind(Box::new(handle), out, Box::new(exit)),
        );
        TypedComp::new(
            CompSig::new(result, effects),
            TypedCompKind::Bind(Box::new(enter), tok, Box::new(after)),
        )
    }

    /// `return ctor` becomes `let cell = alloc(arity) in init_at(cell, ctor)`.
    /// The replacement's row is exactly the operation's: `alloc` performs it and
    /// the in-place write is pure.
    fn split_alloc(&mut self, ctor: &TypedValue) -> TypedComp {
        let arity = match &peel(ctor).kind {
            TypedValueKind::Ctor { fields, .. } | TypedValueKind::Tuple(fields) => fields.len(),
            _ => unreachable!("split_alloc called on a non-constructor value"),
        };
        let row = EffRow::canonical([self.alloc.label.clone()], EffRow::Empty);
        let cell = TypedBinder::new(
            Sym::from(names::lowered(ARENA_CELL, self.fresh.bump())),
            self.alloc.cell.clone(),
        );
        let size = TypedValue::new(
            CoreType::Source(Type::Int),
            TypedValueKind::Int(i64::try_from(arity).unwrap_or(i64::MAX)),
        );
        let perform = TypedComp::new(
            CompSig::new(self.alloc.cell.clone(), row.clone()),
            TypedCompKind::Do {
                operation: Sym::new(ALLOC_OP),
                instantiation: Vec::new(),
                args: vec![size],
            },
        );
        let init = TypedComp::new(
            CompSig::new(ctor.ty().clone(), EffRow::Empty),
            TypedCompKind::InitAt(
                TypedValue::new(
                    self.alloc.cell.clone(),
                    TypedValueKind::Var {
                        name: cell.name(),
                        instantiation: Vec::new(),
                    },
                ),
                ctor.clone(),
            ),
        );
        TypedComp::new(
            CompSig::new(ctor.ty().clone(), row),
            TypedCompKind::Bind(Box::new(perform), cell, Box::new(init)),
        )
    }

    /// Rewrite a `Bind`, binding the name to what its rewritten computation
    /// returns before the body that reads it is visited.
    ///
    /// A binder holds exactly what its computation returns, so a binder whose
    /// computation was rewritten follows it, and this is the one place that
    /// happens. Correcting it after the fact instead would leave every
    /// reference inside the body witnessed by a type the binder no longer has,
    /// which the verifier refuses; ordering the two is the whole point of
    /// handling this form here rather than in the generic descent.
    async fn bind(&mut self, stk: &mut Stk, comp: &TypedComp, cx: &Cx) -> TypedComp {
        let TypedCompKind::Bind(first, binder, rest) = comp.kind() else {
            unreachable!("bind called on a non-Bind computation")
        };
        let first = self.comp_child(stk, first, cx).await;
        let binder = TypedBinder::new(binder.name(), first.sig().result().clone());
        let shadowed = self.locals.insert(binder.name(), binder.ty().clone());
        let rest = self.comp_child(stk, rest, cx).await;
        match shadowed {
            Some(ty) => self.locals.insert(binder.name(), ty),
            None => self.locals.remove(&binder.name()),
        };
        TypedComp::new(
            comp.sig().clone(),
            TypedCompKind::Bind(Box::new(first), binder, Box::new(rest)),
        )
    }

    /// Re-establish one node's signature from its rewritten children.
    ///
    /// Only the introduced label moves. A node gains it exactly when its own
    /// checking rule now derives it from a child, which is why `Return` is
    /// absent: it is pure by rule, and the thunk it suspends carries the label in
    /// its witness instead.
    fn retype(&self, comp: TypedComp) -> TypedComp {
        let (sig, kind) = comp.into_parts();
        let widened = match &kind {
            // A direct call's row is exactly its callee's declared row.
            TypedCompKind::Call { callee, .. } => self.gains.contains(callee),
            // A composite carries the union of the rows its children run.
            TypedCompKind::Bind(m, _, n) => {
                self.alloc.present(m.sig().effects()) || self.alloc.present(n.sig().effects())
            }
            TypedCompKind::If(_, t, e) => {
                self.alloc.present(t.sig().effects()) || self.alloc.present(e.sig().effects())
            }
            TypedCompKind::Case(_, arms) => arms
                .iter()
                .any(|(_, b)| self.alloc.present(b.sig().effects())),
            TypedCompKind::Mask(labels, b) => {
                self.alloc.present(b.sig().effects()) && !labels.contains(&self.alloc.label.name)
            }
            // Forcing a thunk runs what it suspends.
            TypedCompKind::Force(v) => self.alloc.in_thunk(v.ty()),
            // Applying a computed closure runs that closure's body.
            TypedCompKind::App { callee, .. } => {
                self.alloc.present(callee.sig().effects())
                    || self.alloc.in_function(callee.sig().result())
            }
            // `Handle` discharges its own operations, so an `alloc` its body
            // performs is this scope's to service and does not escape it.
            _ => false,
        };
        let effects = if widened {
            self.alloc.widen(sig.effects())
        } else {
            sig.effects().clone()
        };
        let result = self.result_for(&sig, &kind);
        TypedComp::new(CompSig::new(result, effects), kind)
    }

    /// A node's result type after its children were rewritten.
    ///
    /// Rebuilt only where the checking rule is an equality and a child is the
    /// authority for it. Everywhere else the stored type is kept: those rules
    /// check the child against the stored type by *subtyping*, so a stored type
    /// that was already general stays general, and re-deriving it from a child
    /// would silently discard the row variable elaboration proved.
    fn result_for(&self, sig: &CompSig, kind: &TypedCompKind) -> CoreType {
        match kind {
            // A return's witness is its value's, exactly.
            TypedCompKind::Return(v) => v.ty().clone(),
            // A lambda's declared body row may legitimately be wider than the
            // body's own, so widen it rather than replace it.
            TypedCompKind::Lam(_, body) if self.alloc.present(body.sig().effects()) => {
                match sig.result() {
                    CoreType::Function(f) => CoreType::Function(Box::new(CoreFnSig::new(
                        f.quantifiers().to_vec(),
                        f.params().to_vec(),
                        CompSig::new(
                            f.body().result().clone(),
                            self.alloc.widen(f.body().effects()),
                        ),
                    ))),
                    other => other.clone(),
                }
            }
            _ => sig.result().clone(),
        }
    }
}
