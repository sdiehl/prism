//! The gentle simplifier for typed Core: fixed-point local rewrites that
//! preserve every result/effect witness through each reduction.
//!
//! The rule set is case-of-known-constructor (including an unconditionally
//! matching first arm and a scrutinee an enclosing arm refined), trivial
//! copy-propagation, dead-let elimination, constant folding, branch
//! selection and refinement on `if`, projection from a known unboxed record,
//! used-once-thunk inlining, and bounded case-of-case. Typed Core adds representation transparency: a
//! [`TypedValueKind::Reinterpret`], [`TypedValueKind::LoweredRepr`], or
//! [`TypedValueKind::NewtypeRepr`] wrapper still surrounds its inner value at
//! this phase (it erases away only at [`TypedCore::erase`]). Every
//! classification decision below therefore looks through such a wrapper via
//! [`peel`] before deciding whether a value is known, copyable, or
//! pattern-matchable, while every rewrite still carries forward the original
//! (possibly wrapped) value unchanged.
//!
//! Value classification and the binder environment live in the shared
//! optimizer fact domain (`facts`); this pass owns only the rewrites that
//! consume those facts.

use std::collections::BTreeSet;

use crate::core::builtins::Builtin;
use crate::core::{fv, CoreOp};
use crate::types::ty::EffRow;
use prism_common::sym::Sym;
use prism_syntax::error::TypedCoreSimplifyFailure;

use super::facts::{classify, discriminable, peel, FactEnv, FactKind, RefinedCtor};
use super::specialize_support::{free_comp_vars, free_value_vars, Rewrite};
use super::verify::{instantiate_value_scheme, union_rows};
use super::{
    on_core_stack, CompSig, TypedBinder, TypedComp, TypedCompKind, TypedHandleOp, TypedHandler,
    TypedPattern, TypedValue, TypedValueKind, UncheckedTypedCore,
};

// A runaway guard: a correct fixed point converges far below this, so exceeding
// it means a rewrite is fighting itself.
const MAX_TICKS: u64 = 5_000_000;

/// Rewrite counts for typed simplification.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SimplifyStats {
    ticks: u64,
}

impl SimplifyStats {
    /// Total rewrites fired across every fixed-point round.
    pub const fn ticks(self) -> u64 {
        self.ticks
    }
}

/// Simplify typed Core to a fixed point, preserving every witness.
///
/// # Errors
/// [`TypedCoreSimplifyFailure::RunawayRewrite`] when the rewrite count passes
/// the runaway guard, which means a rule is fighting itself rather than
/// converging.
pub fn simplify<P>(
    core: UncheckedTypedCore<P>,
) -> Result<(UncheckedTypedCore<P>, SimplifyStats), TypedCoreSimplifyFailure> {
    on_core_stack(|| simplify_on_core_stack(core))
}

fn simplify_on_core_stack<P>(
    core: UncheckedTypedCore<P>,
) -> Result<(UncheckedTypedCore<P>, SimplifyStats), TypedCoreSimplifyFailure> {
    let mut current = core;
    let mut total = 0u64;
    loop {
        let mut pass = Simplifier { ticks: 0 };
        current = UncheckedTypedCore::new(
            current
                .functions()
                .iter()
                .map(|function| pass.function(function, &Env::new()))
                .collect(),
        );
        total += pass.ticks;
        if total > MAX_TICKS {
            return Err(TypedCoreSimplifyFailure::RunawayRewrite { ticks: total });
        }
        if pass.ticks == 0 {
            break;
        }
    }
    Ok((current, SimplifyStats { ticks: total }))
}

// The binder facts live for the region where they are still true.
type Env = FactEnv;

struct Simplifier {
    ticks: u64,
}

// Rebuild a remembered trivial alias at one local occurrence. A higher-rank
// binder is stored at its scheme, but each use carries both its monomorphic
// witness and explicit scheme arguments. Copying the scheme-valued alias over
// that use would retain the wrapper around the occurrence while replacing its
// inner witness with `forall`, producing an illegal representation coercion.
// Direct variable aliases can instead inherit the occurrence's instantiation;
// every other type mismatch simply declines copy propagation.
fn alias_at(alias: &TypedValue, occurrence: &TypedValue) -> Option<TypedValue> {
    if alias.ty() == occurrence.ty() {
        return Some(alias.clone());
    }
    let TypedValueKind::Var {
        instantiation: use_instantiation,
        ..
    } = occurrence.kind()
    else {
        return None;
    };
    let TypedValueKind::Var {
        name,
        instantiation: alias_instantiation,
    } = alias.kind()
    else {
        return None;
    };
    if !alias_instantiation.is_empty() {
        return None;
    }
    let ty = instantiate_value_scheme(alias.ty(), use_instantiation).ok()?;
    (ty == *occurrence.ty()).then(|| {
        TypedValue::new(
            ty,
            TypedValueKind::Var {
                name: *name,
                instantiation: use_instantiation.clone(),
            },
        )
    })
}

fn pattern_binder_names(pattern: &TypedPattern) -> Vec<Sym> {
    match pattern {
        TypedPattern::Wild => Vec::new(),
        TypedPattern::Var(binder) => vec![binder.name],
        TypedPattern::Ctor { fields, .. } | TypedPattern::Tuple(fields) => {
            fields.iter().flatten().map(|binder| binder.name).collect()
        }
    }
}

// Bindings produced by matching `pat` against the known value `kv`, or `None`
// if the pattern cannot match it. Binders carry their declared typed shape so
// `build_arm` can construct a properly typed `Bind`.
fn pat_match(pat: &TypedPattern, kv: &TypedValue) -> Option<Vec<(TypedBinder, TypedValue)>> {
    let fields_binds = |binders: &[Option<TypedBinder>], fields: &[TypedValue]| {
        binders
            .iter()
            .zip(fields)
            .filter_map(|(b, f)| b.clone().map(|b| (b, f.clone())))
            .collect()
    };
    match (pat, &peel(kv).kind) {
        (TypedPattern::Wild, _) => Some(Vec::new()),
        (TypedPattern::Var(binder), _) => Some(vec![(binder.clone(), kv.clone())]),
        (
            TypedPattern::Ctor { name, fields, .. },
            TypedValueKind::Ctor {
                name: name2,
                fields: vfields,
                ..
            },
        ) if name == name2 && fields.len() == vfields.len() => Some(fields_binds(fields, vfields)),
        (
            TypedPattern::Tuple(fields),
            TypedValueKind::Tuple(vfields) | TypedValueKind::UnboxedTuple(vfields),
        ) if fields.len() == vfields.len() => Some(fields_binds(fields, vfields)),
        _ => None,
    }
}

// Fold a `Prim` over float literals, mirroring the evaluator's
// `dispatch_float_op` exactly. `Divf` by zero yields inf (not a trap), so
// unlike integer `Div` it folds.
#[allow(clippy::float_cmp)]
fn const_fold_float(op: CoreOp, x: f64, y: f64) -> Option<TypedValueKind> {
    Some(match op {
        CoreOp::Addf => TypedValueKind::Float(x + y),
        CoreOp::Subf => TypedValueKind::Float(x - y),
        CoreOp::Mulf => TypedValueKind::Float(x * y),
        CoreOp::Divf => TypedValueKind::Float(x / y),
        CoreOp::Eqf => TypedValueKind::Bool(x == y),
        CoreOp::Nef => TypedValueKind::Bool(x != y),
        CoreOp::Ltf => TypedValueKind::Bool(x < y),
        CoreOp::Lef => TypedValueKind::Bool(x <= y),
        CoreOp::Gtf => TypedValueKind::Bool(x > y),
        CoreOp::Gef => TypedValueKind::Bool(x >= y),
        _ => return None,
    })
}

// Fold a `Prim` over integer literals, mirroring the evaluator's i64 fast path
// (`dispatch_int_op`). Comparisons fold always; arithmetic folds only when the
// result is representable as a tagged immediate, i.e. it neither overflows i64
// nor leaves the tagged-immediate range the elaborator uses (`small_int`). A
// `Div`/`Rem` by zero never folds (the runtime error must still raise). Float
// operands fold via `const_fold_float`; machine-int (`I64`/`U64`) operands are
// left alone, so the fold is parity-exact.
fn const_fold(op: CoreOp, a: &TypedValue, b: &TypedValue) -> Option<TypedValueKind> {
    let (pa, pb) = (peel(a), peel(b));
    if let (TypedValueKind::Float(x), TypedValueKind::Float(y)) = (&pa.kind, &pb.kind) {
        return const_fold_float(op, *x, *y);
    }
    let (TypedValueKind::Int(x), TypedValueKind::Int(y)) = (&pa.kind, &pb.kind) else {
        return None;
    };
    let (x, y) = (*x, *y);
    // The immediate (untagged 63-bit) range a `TypedValueKind::Int` may hold,
    // matching `small_int` in elaboration.
    let imm = |r: i64| {
        ((-(1i64 << 62))..(1i64 << 62))
            .contains(&r)
            .then_some(TypedValueKind::Int(r))
    };
    match op {
        CoreOp::Eq => Some(TypedValueKind::Bool(x == y)),
        CoreOp::Ne => Some(TypedValueKind::Bool(x != y)),
        CoreOp::Lt => Some(TypedValueKind::Bool(x < y)),
        CoreOp::Le => Some(TypedValueKind::Bool(x <= y)),
        CoreOp::Gt => Some(TypedValueKind::Bool(x > y)),
        CoreOp::Ge => Some(TypedValueKind::Bool(x >= y)),
        CoreOp::Add => x.checked_add(y).and_then(imm),
        CoreOp::Sub => x.checked_sub(y).and_then(imm),
        CoreOp::Mul => x.checked_mul(y).and_then(imm),
        CoreOp::Div if y != 0 => x.checked_div(y).and_then(imm),
        CoreOp::Rem if y != 0 => imm(x.wrapping_rem(y)),
        _ => None,
    }
}

// The byte-level string builtins fold over literals with exactly the
// runtime's semantics. `byte_at` and `byte_len` are byte operations, not
// Unicode-codepoint operations: folding indexes and measures `str::as_bytes`,
// including UTF-8 continuation bytes, and preserves the runtime's `-1` result
// for every invalid index. `str_eq` over two literals is content equality,
// matching `prism_str_cmp`'s zero case. Every mention of a keyword-table
// literal in the self-hosted lexer's guards reaches one of these.
fn const_fold_str_builtin(op: Builtin, args: &[TypedValue]) -> Option<TypedValueKind> {
    match op {
        Builtin::ByteAt => {
            let [text, index] = args else {
                return None;
            };
            let (TypedValueKind::Str(text), TypedValueKind::Int(index)) =
                (&peel(text).kind, &peel(index).kind)
            else {
                return None;
            };
            let byte = usize::try_from(*index)
                .ok()
                .and_then(|index| text.as_bytes().get(index))
                .map_or(-1, |byte| i64::from(*byte));
            Some(TypedValueKind::Int(byte))
        }
        Builtin::ByteLen => {
            let [text] = args else {
                return None;
            };
            let TypedValueKind::Str(text) = &peel(text).kind else {
                return None;
            };
            let length = i64::try_from(text.len()).ok()?;
            Some(TypedValueKind::Int(length))
        }
        Builtin::StrEq => {
            let [left, right] = args else {
                return None;
            };
            let (TypedValueKind::Str(left), TypedValueKind::Str(right)) =
                (&peel(left).kind, &peel(right).kind)
            else {
                return None;
            };
            Some(TypedValueKind::Bool(left == right))
        }
        _ => None,
    }
}

// The stored effect row of a branching computation is derived data: the
// verifier demands it EQUAL the canonical union of its branch rows, while a
// collapse inside one branch may legitimately narrow that branch (a selected
// arm carries only its own effects). Recompute the union from the rebuilt
// branches so the stamp stays the derivation rather than a stale clone. A
// pair the canonical union cannot combine keeps the original stamp and
// leaves the judgment to the verifier.
fn branch_row<'a>(original: &EffRow, branches: impl IntoIterator<Item = &'a TypedComp>) -> EffRow {
    let mut branches = branches.into_iter();
    let Some(first) = branches.next() else {
        return original.clone();
    };
    let mut row = first.sig.effects().clone();
    for branch in branches {
        match union_rows(&row, branch.sig.effects()) {
            Ok(union) => row = union,
            Err(_) => return original.clone(),
        }
    }
    row
}

// The selected arm: bind each matched field with its declared type, then the
// original body. `Return(v)` is always effect-`Empty`, so the verified
// `Bind` sig-construction rule collapses to exactly `out`'s existing sig.
fn build_arm(binds: Vec<(TypedBinder, TypedValue)>, body: &TypedComp) -> TypedComp {
    // The bindings are simultaneous (all the fields of one matched value), but
    // they lower to a chain of `Bind`s, so an earlier binder is in scope for a
    // later value. That is sound only when no bound value mentions a sibling
    // binder: every value here is a projection of the already-elaborated
    // scrutinee, closed over the group's own binders. Enforce the invariant
    // rather than silently misbind `{a = b, b = a}`. It fails closed in release,
    // not `debug_assert`, because a violation emits a wrong program, not an ICE.
    let group: BTreeSet<Sym> = binds.iter().map(|(binder, _)| binder.name).collect();
    assert!(
        binds
            .iter()
            .all(|(_, value)| free_value_vars(value).is_disjoint(&group)),
        "build_arm: a simultaneous binding's value references a sibling binder, \
         which the sequential Bind lowering would misbind"
    );
    let mut out = body.clone();
    for (binder, value) in binds.into_iter().rev() {
        let ty = value.ty.clone();
        out = TypedComp::new(
            out.sig.clone(),
            TypedCompKind::Bind(
                Box::new(TypedComp::new(
                    CompSig::new(ty, EffRow::Empty),
                    TypedCompKind::Return(value),
                )),
                binder,
                Box::new(out),
            ),
        );
    }
    out
}

// The arm a constructor-refined scrutinee provably selects, built by
// rebinding the enclosing arm's field binders (never by substituting a
// fabricated constructor value). Scanning arms in order is sound here because
// typed patterns have no literal form: a constructor arm with a different
// name is a PROOF of mismatch, and a wildcard or variable arm matches
// unconditionally. `None` when the proof is incomplete: a needed field the
// enclosing pattern left unbound, a field binder whose type differs from the
// enclosing one's (a differing instantiation), a tuple pattern that cannot
// co-occur with a refined constructor, or a rebinding that would misbind
// under `build_arm`'s sequential lowering.
fn select_refined(
    refined: &RefinedCtor,
    scrut: &TypedValue,
    arms: &[(TypedPattern, TypedComp)],
) -> Option<TypedComp> {
    for (pat, body) in arms {
        match pat {
            TypedPattern::Wild => return Some(body.clone()),
            TypedPattern::Var(binder) => {
                return Some(build_arm(vec![(binder.clone(), scrut.clone())], body));
            }
            TypedPattern::Ctor { name, fields, .. } if *name == refined.name => {
                if fields.len() != refined.fields.len() {
                    return None;
                }
                let mut binds = Vec::new();
                for (inner, outer) in fields.iter().zip(&refined.fields) {
                    let Some(inner) = inner else { continue };
                    let outer = outer.as_ref()?;
                    if inner.ty() != outer.ty() {
                        return None;
                    }
                    binds.push((
                        inner.clone(),
                        TypedValue::new(
                            outer.ty().clone(),
                            TypedValueKind::Var {
                                name: outer.name(),
                                instantiation: Vec::new(),
                            },
                        ),
                    ));
                }
                // Decline (rather than let `build_arm` assert) if hygiene
                // ever produced an inner binder spelled like an enclosing
                // field binder; the sequential lowering would misbind it.
                let group: BTreeSet<Sym> = binds.iter().map(|(binder, _)| binder.name()).collect();
                if binds
                    .iter()
                    .any(|(_, value)| !free_value_vars(value).is_disjoint(&group))
                {
                    return None;
                }
                return Some(build_arm(binds, body));
            }
            TypedPattern::Ctor { .. } => {}
            TypedPattern::Tuple(_) => return None,
        }
    }
    None
}

// The node budget a case-of-case continuation may have. The bound is what
// keeps duplication (each scrutinee arm gets the continuation branch it
// selects) finite.
const COC_SIZE_LIMIT: usize = 48;

// A bounded node count of `c`, for the case-of-case size guard.
fn comp_nodes(c: &TypedComp) -> usize {
    1 + match &c.kind {
        TypedCompKind::Bind(a, _, b) => comp_nodes(a) + comp_nodes(b),
        TypedCompKind::Case(_, arms) => arms.iter().map(|(_, b)| comp_nodes(b)).sum(),
        TypedCompKind::If(_, t, e) => comp_nodes(t) + comp_nodes(e),
        TypedCompKind::Lam(_, b) | TypedCompKind::Mask(_, b) => comp_nodes(b),
        TypedCompKind::App { callee, .. } => comp_nodes(callee),
        TypedCompKind::WithReuse { body, .. } => comp_nodes(body),
        TypedCompKind::Handle {
            body,
            return_body,
            ops,
            ..
        } => {
            comp_nodes(body)
                + return_body.as_ref().map_or(0, |b| comp_nodes(b))
                + ops.arms.iter().map(|o| comp_nodes(&o.body)).sum::<usize>()
        }
        _ => 0,
    }
}

// A continuation `K` that immediately scrutinizes the let-bound `x` and
// nothing else: either `case x of <arms>` or `if x then .. else ..`. Used by
// case-of-case to compute, per scrutinee arm, the branch a known value
// selects.
enum Cont<'a> {
    Case(&'a [(TypedPattern, TypedComp)]),
    If(&'a TypedComp, &'a TypedComp),
}

// View `body` as a continuation on `x`: it must scrutinize `x` at its head and
// use `x` nowhere else (so dropping the `let x = ...` cannot leave `x`
// dangling).
fn cont_on(x: Sym, body: &TypedComp) -> Option<Cont<'_>> {
    match &body.kind {
        TypedCompKind::Case(scrut, arms) => {
            let is_x = matches!(&peel(scrut).kind, TypedValueKind::Var { name, .. } if *name == x);
            (is_x && !arms.iter().any(|(_, b)| free_comp_vars(b).contains(&x)))
                .then_some(Cont::Case(arms))
        }
        TypedCompKind::If(scrut, t, e) => {
            let is_x = matches!(&peel(scrut).kind, TypedValueKind::Var { name, .. } if *name == x);
            (is_x && !free_comp_vars(t).contains(&x) && !free_comp_vars(e).contains(&x))
                .then_some(Cont::If(t, e))
        }
        _ => None,
    }
}

impl Cont<'_> {
    // The branch this continuation takes when `x` is the known value `kv`,
    // fully collapsed (the inner scrutinee is gone). `None` if no branch is
    // selected, in which case case-of-case must not fire (collapse is not
    // guaranteed).
    fn select(&self, kv: &TypedValue) -> Option<TypedComp> {
        match self {
            Self::Case(arms) => {
                // Selecting an arm by scanning in order is sound only when every
                // earlier arm's failure to match is a PROOF of mismatch, which
                // needs a discriminable head (a constructor, tuple, or literal).
                // A bare variable is `known` for copy-propagation but its runtime
                // constructor is unknown: a preceding constructor arm returning
                // no match is ignorance, not proof, and skipping to a wildcard
                // arm would statically select the default for a value that may
                // match `Doing(..)` at run time (the filtered-optic miscompile).
                // For a non-discriminable value only an unconditionally matching
                // FIRST arm (wildcard or variable pattern) may be selected.
                if discriminable(kv) {
                    arms.iter().find_map(|(pat, body)| {
                        pat_match(pat, kv).map(|binds| build_arm(binds, body))
                    })
                } else {
                    arms.first().and_then(|(pat, body)| {
                        matches!(pat, TypedPattern::Wild | TypedPattern::Var(_))
                            .then(|| pat_match(pat, kv).map(|binds| build_arm(binds, body)))
                            .flatten()
                    })
                }
            }
            Self::If(t, e) => match &peel(kv).kind {
                TypedValueKind::Bool(true) => Some((*t).clone()),
                TypedValueKind::Bool(false) => Some((*e).clone()),
                _ => None,
            },
        }
    }
}

// `Return(v)` with `v` a known value, the shape every arm/branch of a
// case-of-case scrutinee must have.
fn ret_known(c: &TypedComp) -> Option<TypedValue> {
    if let TypedCompKind::Return(v) = &c.kind {
        classify(v).is_some().then(|| v.clone())
    } else {
        None
    }
}

// Case-of-case, terminating-by-construction form. Floats `let x = E in K`
// into E's arms only when the float is guaranteed to immediately collapse and
// strictly remove a join: `E` is a `Case`/`If` whose every arm/branch is
// `Return(known)`, `K` immediately scrutinizes `x` (and uses it nowhere
// else), and `K` is within the size bound. Each arm becomes the K-branch that
// arm's known value selects, computed here, so the inner scrutinee vanishes
// with no later pass and no growth beyond K's bounded size. `None` when any
// precondition fails. Uses `body.sig`, not `rhs.sig`: the collapsed branches
// are `body`'s own continuation branches, not the scrutinee's result.
fn case_of_case(x: &TypedBinder, rhs: &TypedComp, body: &TypedComp) -> Option<TypedComp> {
    if !matches!(&rhs.kind, TypedCompKind::Case(..) | TypedCompKind::If(..)) {
        return None;
    }
    let cont = cont_on(x.name, body)?;
    if comp_nodes(body) > COC_SIZE_LIMIT {
        return None;
    }
    match &rhs.kind {
        TypedCompKind::Case(scrut, arms) => {
            // `K` is floated under each arm's pattern binders; a binder that
            // shadows a free var of `K` would capture it, so bail in that case.
            let kfv: BTreeSet<Sym> = free_comp_vars(body)
                .into_iter()
                .filter(|v| *v != x.name)
                .collect();
            let mut out = Vec::with_capacity(arms.len());
            for (pat, abody) in arms {
                if pattern_binder_names(pat).iter().any(|b| kfv.contains(b)) {
                    return None;
                }
                out.push((pat.clone(), cont.select(&ret_known(abody)?)?));
            }
            let row = branch_row(body.sig.effects(), out.iter().map(|(_, arm)| arm));
            Some(TypedComp::new(
                CompSig::new(body.sig.result.clone(), row),
                TypedCompKind::Case(scrut.clone(), out),
            ))
        }
        TypedCompKind::If(scrut, t, e) => {
            let tb = cont.select(&ret_known(t)?)?;
            let eb = cont.select(&ret_known(e)?)?;
            let row = branch_row(body.sig.effects(), [&tb, &eb]);
            Some(TypedComp::new(
                CompSig::new(body.sig.result.clone(), row),
                TypedCompKind::If(scrut.clone(), Box::new(tb), Box::new(eb)),
            ))
        }
        _ => None,
    }
}

// Consume a known result after an effectful sequence without materializing
// its temporary product. Only the bind spine moves; effects retain their
// order and no handler, branch or suspension boundary is crossed.
fn case_of_sequence(x: &TypedBinder, rhs: &TypedComp, body: &TypedComp) -> Option<TypedComp> {
    let cont = cont_on(x.name, body)?;
    let mut free = free_comp_vars(body);
    free.remove(&x.name);
    let mut prefix = Vec::new();
    let mut result = rhs;
    while let TypedCompKind::Bind(head, binder, rest) = result.kind() {
        if free.contains(&binder.name()) {
            return None;
        }
        prefix.push((head, binder));
        result = rest;
    }
    if prefix.is_empty() {
        return None;
    }
    let mut out = cont.select(&ret_known(result)?)?;
    for (head, binder) in prefix.into_iter().rev() {
        let row = union_rows(head.sig().effects(), out.sig().effects()).ok()?;
        out = TypedComp::new(
            CompSig::new(out.sig().result().clone(), row),
            TypedCompKind::Bind(head.clone(), binder.clone(), Box::new(out)),
        );
    }
    Some(out)
}

impl Rewrite for Simplifier {
    type Ctx = Env;

    fn value(&mut self, v: &TypedValue, env: &Env) -> TypedValue {
        if let TypedValueKind::Var { name, .. } = &v.kind {
            if let Some(fact) = env.fact(*name) {
                if matches!(fact.kind, FactKind::Constant | FactKind::Alias) {
                    if let Some(alias) = alias_at(fact.value, v) {
                        self.ticks += 1;
                        return alias;
                    }
                }
            }
        }
        if let TypedValueKind::Thunk(body) = &v.kind {
            // The thunk witness ties the value's stored type to the body's
            // root sig exactly, so a rewrite that changes that sig (a
            // collapse narrowing the root's row) would falsify the type of
            // every binder naming this thunk. Keep such a body unrewritten
            // instead: failing closed on the rare root-narrowing rewrite
            // beats restamping a type that has already propagated.
            let ticks = self.ticks;
            let body2 = self.comp(body, env);
            if body2.sig == body.sig {
                return TypedValue::new(v.ty.clone(), TypedValueKind::Thunk(Box::new(body2)));
            }
            self.ticks = ticks;
            return v.clone();
        }
        self.descend_value(v, env)
    }

    fn comp(&mut self, comp: &TypedComp, env: &Env) -> TypedComp {
        self.with_suffix(comp, env, &mut None)
    }
}

impl Simplifier {
    // Only a chain of retained binds can propagate the rewritten suffix's
    // free names. Branches and replacements start their own lazy scan.
    #[allow(clippy::too_many_lines)]
    fn with_suffix(
        &mut self,
        comp: &TypedComp,
        env: &Env,
        suffix: &mut Option<fv::Set>,
    ) -> TypedComp {
        // Bind spines recurse per node ahead of the shared descent; grow
        // stack segments inside the recursion, same discipline as
        // `descend_comp`.
        on_core_stack(|| match &comp.kind {
            TypedCompKind::Bind(rhs, x, body) => {
                let rhs2 = self.comp(rhs, env);
                let mut benv = env.narrow(&[x.name]);
                if let TypedCompKind::Return(v) = &rhs2.kind {
                    benv.bind(x.name, v);
                }
                let body2 = self.with_suffix(body, &benv, suffix);
                if let Some(sequence) = case_of_sequence(x, &rhs2, &body2) {
                    self.ticks += 1;
                    *suffix = None;
                    return sequence;
                }
                // Case-of-case (terminating-by-construction): when `rhs` is a
                // case/if of known returns and `body` immediately scrutinizes
                // `x`, float into the arms, collapsing the inner scrutinee on
                // the spot.
                if let Some(coc) = case_of_case(x, &rhs2, &body2) {
                    self.ticks += 1;
                    *suffix = None;
                    return coc;
                }
                // Used-once-thunk inlining (canonical immediate-force shape):
                // a thunk bound and then immediately forced once collapses to
                // its computation, dropping the allocation. Sound because
                // Prism thunks are not memoized, so the inline runs it
                // exactly as often; `x` not free in `rest` confirms the force
                // was the only use.
                if let TypedCompKind::Return(v) = &rhs2.kind {
                    if let TypedValueKind::Thunk(c) = &peel(v).kind {
                        if let TypedCompKind::Bind(forced, y, rest) = &body2.kind {
                            let forces_x = matches!(
                                &forced.kind,
                                TypedCompKind::Force(fv)
                                    if matches!(&peel(fv).kind, TypedValueKind::Var { name, .. } if *name == x.name)
                            );
                            if forces_x && !free_comp_vars(rest).contains(&x.name) {
                                self.ticks += 1;
                                *suffix = None;
                                return TypedComp::new(
                                    body2.sig.clone(),
                                    TypedCompKind::Bind(c.clone(), y.clone(), rest.clone()),
                                );
                            }
                        }
                    }
                }
                if matches!(rhs2.kind, TypedCompKind::Return(_))
                    && !suffix
                        .get_or_insert_with(|| free_comp_vars(&body2))
                        .contains(&x.name)
                {
                    self.ticks += 1; // dead-let
                    body2
                } else {
                    if let Some(free) = suffix {
                        fv::prepend_bind(free, x.name, free_comp_vars(&rhs2));
                    }
                    TypedComp::new(
                        comp.sig.clone(),
                        TypedCompKind::Bind(Box::new(rhs2), x.clone(), Box::new(body2)),
                    )
                }
            }
            TypedCompKind::Case(scrut, arms) => {
                // A first arm that matches unconditionally selects itself
                // whatever the scrutinee holds; every later arm is
                // unreachable. `pat_match` on a wildcard or variable pattern
                // never fails, so this needs no shape knowledge at all.
                if let Some((pat @ (TypedPattern::Wild | TypedPattern::Var(_)), body)) =
                    arms.first()
                {
                    if let Some(binds) = pat_match(pat, scrut) {
                        self.ticks += 1;
                        return build_arm(binds, body);
                    }
                }
                // The same soundness rule `Cont::select` carries: selecting an
                // arm by scanning in order treats every earlier arm's failed
                // match as a proof of mismatch, which only a discriminable
                // head provides. `known_shape` returns only such values today;
                // the guard makes that obligation this rule's own rather than
                // an invariant inherited from what the env happens to store.
                if let Some(kv) = env.known_shape(scrut).filter(discriminable) {
                    for (pat, body) in arms {
                        if let Some(binds) = pat_match(pat, &kv) {
                            self.ticks += 1; // case-of-known-constructor
                            return build_arm(binds, body);
                        }
                    }
                }
                // A scrutinee an enclosing arm already refined collapses
                // without a known value: the refinement proves the
                // constructor, and the enclosing arm's field binders stand in
                // for the fields.
                if let TypedValueKind::Var { name, .. } = &peel(scrut).kind {
                    if let Some(selected) = env
                        .refinement(*name)
                        .and_then(|refined| select_refined(refined, scrut, arms))
                    {
                        self.ticks += 1;
                        return selected;
                    }
                }
                let scrut2 = self.value(scrut, env);
                let arms2: Vec<(TypedPattern, TypedComp)> = arms
                    .iter()
                    .map(|(p, b)| {
                        let binders = pattern_binder_names(p);
                        let mut e = env.narrow(&binders);
                        // Inside a constructor arm the scrutinee variable is
                        // provably that constructor with these field binders;
                        // record the refinement for nested scrutinies of the
                        // same variable.
                        if let TypedPattern::Ctor {
                            name: ctor, fields, ..
                        } = p
                        {
                            if let TypedValueKind::Var { name, .. } = &peel(&scrut2).kind {
                                if !binders.contains(name) {
                                    e.refine_ctor(
                                        *name,
                                        RefinedCtor {
                                            name: *ctor,
                                            fields: fields.clone(),
                                        },
                                    );
                                }
                            }
                        }
                        (p.clone(), self.comp(b, &e))
                    })
                    .collect();
                let row = branch_row(comp.sig.effects(), arms2.iter().map(|(_, body)| body));
                TypedComp::new(
                    CompSig::new(comp.sig.result.clone(), row),
                    TypedCompKind::Case(scrut2, arms2),
                )
            }
            TypedCompKind::If(scrut, t, e) => {
                let scrut2 = self.value(scrut, env);
                // A literal condition selects its branch outright. The
                // condition is a value, so discarding the untaken branch
                // drops no effect.
                if let TypedValueKind::Bool(b) = &peel(&scrut2).kind {
                    self.ticks += 1;
                    return if *b { (**t).clone() } else { (**e).clone() };
                }
                // A bare monomorphic variable condition is provably `true` in
                // the then branch and `false` in the else branch; recording
                // that as a constant fact lets later uses and nested
                // conditions on the same variable fold. A wrapped or
                // instantiated occurrence declines: the fabricated literal
                // would not carry the variable's own type.
                let refined = |b: bool| {
                    let mut branch_env = env.clone();
                    if let TypedValueKind::Var {
                        name,
                        instantiation,
                    } = &scrut2.kind
                    {
                        if instantiation.is_empty() {
                            branch_env.bind(
                                *name,
                                &TypedValue::new(scrut2.ty.clone(), TypedValueKind::Bool(b)),
                            );
                        }
                    }
                    branch_env
                };
                let t2 = self.comp(t, &refined(true));
                let e2 = self.comp(e, &refined(false));
                let row = branch_row(comp.sig.effects(), [&t2, &e2]);
                TypedComp::new(
                    CompSig::new(comp.sig.result.clone(), row),
                    TypedCompKind::If(scrut2, Box::new(t2), Box::new(e2)),
                )
            }
            TypedCompKind::UnboxedProject(value, field) => {
                let value2 = self.value(value, env);
                // Projecting from a record whose construction is in view
                // returns the stored field value directly. The type guard
                // declines a projection whose result type differs from the
                // stored field's (a differing instantiation), failing closed.
                if let Some(kv) = env.known_shape(&value2) {
                    if let TypedValueKind::UnboxedRecord(fields) = &peel(&kv).kind {
                        if let Some((_, fv)) = fields.iter().find(|(name, _)| name == field) {
                            if fv.ty == comp.sig.result {
                                self.ticks += 1;
                                return TypedComp::new(
                                    comp.sig.clone(),
                                    TypedCompKind::Return(fv.clone()),
                                );
                            }
                        }
                    }
                }
                TypedComp::new(
                    comp.sig.clone(),
                    TypedCompKind::UnboxedProject(value2, *field),
                )
            }
            TypedCompKind::Lam(ps, b) => {
                let names: Vec<Sym> = ps.iter().map(|p| p.name).collect();
                let e = env.narrow(&names);
                TypedComp::new(
                    comp.sig.clone(),
                    TypedCompKind::Lam(ps.clone(), Box::new(self.comp(b, &e))),
                )
            }
            TypedCompKind::Handle {
                body,
                return_binder,
                return_body,
                finally_body,
                ops,
            } => {
                let body2 = Box::new(self.comp(body, env));
                let return_body2 = return_body.as_ref().map(|b| {
                    let names: Vec<Sym> = return_binder.iter().map(|rb| rb.name).collect();
                    let e = env.narrow(&names);
                    Box::new(self.comp(b, &e))
                });
                let finally_body2 = finally_body.as_ref().map(|b| Box::new(self.comp(b, env)));
                let ops2 = TypedHandler {
                    arms: ops
                        .arms
                        .iter()
                        .map(|o| {
                            let mut bs: Vec<Sym> = o.params.iter().map(|p| p.name).collect();
                            bs.push(o.resume.name);
                            let e = env.narrow(&bs);
                            TypedHandleOp {
                                name: o.name,
                                instantiation: o.instantiation.clone(),
                                params: o.params.clone(),
                                resume: o.resume.clone(),
                                body: self.comp(&o.body, &e),
                            }
                        })
                        .collect(),
                    forwarded: ops.forwarded.clone(),
                };
                TypedComp::new(
                    comp.sig.clone(),
                    TypedCompKind::Handle {
                        body: body2,
                        return_binder: return_binder.clone(),
                        return_body: return_body2,
                        finally_body: finally_body2,
                        ops: ops2,
                    },
                )
            }
            TypedCompKind::WithReuse { token, freed, body } => {
                let freed2 = self.value(freed, env);
                let e = env.narrow(&[token.name]);
                let body2 = Box::new(self.comp(body, &e));
                // The stored sig here is derived data: the verifier demands
                // it EQUAL the body's, which a collapse inside the body may
                // have narrowed. Restamp from the rebuilt body.
                TypedComp::new(
                    body2.sig.clone(),
                    TypedCompKind::WithReuse {
                        token: token.clone(),
                        freed: freed2,
                        body: body2,
                    },
                )
            }
            TypedCompKind::Prim(op, a, b) => {
                let a2 = self.value(a, env);
                let b2 = self.value(b, env);
                if let Some(folded) = const_fold(*op, &a2, &b2) {
                    self.ticks += 1;
                    TypedComp::new(
                        comp.sig.clone(),
                        TypedCompKind::Return(TypedValue::new(comp.sig.result.clone(), folded)),
                    )
                } else {
                    TypedComp::new(comp.sig.clone(), TypedCompKind::Prim(*op, a2, b2))
                }
            }
            TypedCompKind::StrBuiltin {
                op,
                instantiation,
                args,
            } => {
                let args2 = args
                    .iter()
                    .map(|arg| self.value(arg, env))
                    .collect::<Vec<_>>();
                if let Some(folded) = const_fold_str_builtin(*op, &args2) {
                    self.ticks += 1;
                    TypedComp::new(
                        comp.sig.clone(),
                        TypedCompKind::Return(TypedValue::new(comp.sig.result.clone(), folded)),
                    )
                } else {
                    TypedComp::new(
                        comp.sig.clone(),
                        TypedCompKind::StrBuiltin {
                            op: *op,
                            instantiation: instantiation.clone(),
                            args: args2,
                        },
                    )
                }
            }
            _ => self.descend_comp(comp, env),
        })
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::slice;

    use crate::core::{EffectStrategy, OpGrades};
    use crate::flags::DynFlags;
    use crate::types::ty::Label;
    use crate::types::Type;

    use super::super::effect_lower::lower_effects;
    use super::super::verify::{ConstructorSig, OperationSig, VerifyEnv};
    use super::super::{
        verify, CoreFnSig, CoreQuantifier, CoreType, EffectLowered, Elaborated, TypedCore,
        TypedCoreFn, UncheckedTypedCore,
    };
    use super::*;

    fn sym(name: &str) -> Sym {
        Sym::new(name)
    }

    fn source(ty: Type) -> CoreType {
        CoreType::Source(ty)
    }

    fn pure(result: CoreType) -> CompSig {
        CompSig::new(result, EffRow::Empty)
    }

    fn var(name: &str, ty: CoreType) -> TypedValue {
        TypedValue::new(
            ty,
            TypedValueKind::Var {
                name: sym(name),
                instantiation: Vec::new(),
            },
        )
    }

    fn int(n: i64) -> TypedValue {
        TypedValue::new(source(Type::Int), TypedValueKind::Int(n))
    }

    fn string(value: &str) -> TypedValue {
        TypedValue::new(source(Type::Str), TypedValueKind::Str(value.to_string()))
    }

    fn ret(v: TypedValue) -> TypedComp {
        TypedComp::new(pure(v.ty.clone()), TypedCompKind::Return(v))
    }

    fn one_fn(body: TypedComp) -> Vec<TypedCoreFn> {
        vec![TypedCoreFn::new(
            sym("f"),
            Vec::new(),
            body.clone(),
            CoreFnSig::new(Vec::new(), Vec::new(), body.sig),
            0,
        )]
    }

    fn run_simplify(functions: Vec<TypedCoreFn>, env: &VerifyEnv) -> (TypedCore<Elaborated>, u64) {
        let input = UncheckedTypedCore::new(functions);
        let (actual, stats) = simplify(input).expect("typed simplification");
        let actual = verify(actual, env).unwrap_or_else(|violations| {
            panic!("simplified typed Core is invalid: {violations:#?}")
        });
        (actual, stats.ticks())
    }

    fn lowered_simplify_fixture() -> (UncheckedTypedCore<EffectLowered>, VerifyEnv) {
        let operation = sym("ask");
        let effect = sym("Ask");
        let mut env = VerifyEnv::new();
        env.insert_operation(
            operation,
            OperationSig::new(
                Vec::new(),
                Vec::new(),
                source(Type::Int),
                Label::bare(effect),
            ),
        );
        let effects = EffRow::singleton(effect);
        let main_body = TypedComp::new(
            CompSig::new(source(Type::Int), effects.clone()),
            TypedCompKind::Do {
                operation,
                instantiation: Vec::new(),
                args: Vec::new(),
            },
        );
        let main = TypedCoreFn::new(
            sym("main"),
            Vec::new(),
            main_body,
            CoreFnSig::new(
                Vec::new(),
                Vec::new(),
                CompSig::new(source(Type::Int), effects),
            ),
            0,
        );
        let input = verify(UncheckedTypedCore::<Elaborated>::new(vec![main]), &env).unwrap_or_else(
            |violations| panic!("elaborated late-pass fixture is invalid: {violations:#?}"),
        );
        let flags = DynFlags {
            quiet: true,
            ..DynFlags::default()
        };
        let lowering = lower_effects(input, &env, &BTreeMap::new(), &flags, &OpGrades::new())
            .expect("fixture lowers through the production effect ABI");
        assert_eq!(lowering.strategy(), EffectStrategy::StateFusion);
        let env = lowering.env().clone();
        let lowered = lowering.core().clone();

        let target_body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(ret(int(7))),
                TypedBinder::new(sym("copy"), source(Type::Int)),
                Box::new(ret(var("copy", source(Type::Int)))),
            ),
        );
        let target = TypedCoreFn::new(
            sym("late_simplify_target"),
            Vec::new(),
            target_body,
            CoreFnSig::new(Vec::new(), Vec::new(), pure(source(Type::Int))),
            0,
        );
        let mut functions = lowered.functions().to_vec();
        functions.push(target);
        let core = UncheckedTypedCore::<EffectLowered>::new(functions);
        (core, env)
    }

    #[test]
    fn effect_lowered_simplify_collapses_the_copy_binding() {
        let (input, env) = lowered_simplify_fixture();
        let (actual, stats) = simplify(input).expect("effect-lowered fixture simplifies");
        let actual = verify(actual, &env).unwrap_or_else(|violations| {
            panic!("effect-lowered Simplify output is invalid: {violations:#?}")
        });
        assert!(stats.ticks() >= 2, "the lowered fixture must simplify");
        let target = actual
            .functions()
            .iter()
            .find(|function| function.name() == sym("late_simplify_target"))
            .expect("the late-pass target survives");
        assert!(matches!(
            target.body().kind(),
            TypedCompKind::Return(TypedValue {
                kind: TypedValueKind::Int(7),
                ..
            })
        ));
    }

    #[test]
    fn copy_propagation_reinstantiates_a_row_polymorphic_alias() {
        let row = sym("e");
        let thunk = |quantifiers, effects| {
            CoreType::Thunk(Box::new(CompSig::new(
                CoreType::Function(Box::new(CoreFnSig::new(
                    quantifiers,
                    vec![source(Type::Int)],
                    CompSig::new(source(Type::Int), effects),
                ))),
                EffRow::Empty,
            )))
        };
        let scheme = thunk(vec![CoreQuantifier::Row(row)], EffRow::Var(row));
        let empty = thunk(Vec::new(), EffRow::Empty);
        let io = thunk(Vec::new(), EffRow::singleton("IO"));
        let parameter = TypedBinder::new(sym("h"), scheme.clone());
        let local = TypedBinder::new(sym("t"), scheme.clone());
        let local_at_empty = TypedValue::new(
            empty,
            TypedValueKind::Var {
                name: local.name(),
                instantiation: vec![super::super::CoreInstantiation::Row(EffRow::Empty)],
            },
        );
        let argument = TypedValue::new(
            io.clone(),
            TypedValueKind::Reinterpret(Box::new(local_at_empty)),
        );
        let consume = TypedCoreFn::new(
            sym("consume"),
            vec![TypedBinder::new(sym("g"), io.clone())],
            ret(int(0)),
            CoreFnSig::new(
                Vec::new(),
                vec![io],
                CompSig::new(source(Type::Int), EffRow::Empty),
            ),
            0,
        );
        let tail = TypedComp::new(
            CompSig::new(source(Type::Int), EffRow::Empty),
            TypedCompKind::Call {
                callee: consume.name(),
                instantiation: Vec::new(),
                args: vec![argument],
            },
        );
        let head = TypedComp::new(
            CompSig::new(scheme.clone(), EffRow::Empty),
            TypedCompKind::Return(TypedValue::new(
                scheme.clone(),
                TypedValueKind::Var {
                    name: parameter.name(),
                    instantiation: Vec::new(),
                },
            )),
        );
        let body = TypedComp::new(
            tail.sig().clone(),
            TypedCompKind::Bind(Box::new(head), local, Box::new(tail)),
        );
        let caller = TypedCoreFn::new(
            sym("caller"),
            vec![parameter],
            body,
            CoreFnSig::new(
                Vec::new(),
                vec![scheme],
                CompSig::new(source(Type::Int), EffRow::Empty),
            ),
            0,
        );
        let env = VerifyEnv::new();
        let input = UncheckedTypedCore::<EffectLowered>::new(vec![caller, consume]);

        let (output, stats) = simplify(input).expect("simplification converges");
        assert!(stats.ticks() > 0);
        let output = verify(output, &env).expect("simplified alias fixture verifies");

        // Copy propagation rewrites the `t` occurrence to `h` reinstantiated at
        // the use site's empty row, so the `let t = h` binding is dead and the
        // reinstantiated `h` flows straight into the call under its wrapper.
        let caller = output
            .functions()
            .iter()
            .find(|function| function.name() == sym("caller"))
            .expect("caller survives");
        assert!(!free_comp_vars(caller.body()).contains(&sym("t")));
        let TypedCompKind::Call { args, .. } = caller.body().kind() else {
            panic!("the dead alias binding must be eliminated, leaving the call");
        };
        let [argument] = args.as_slice() else {
            panic!("consume takes exactly its one argument");
        };
        let TypedValueKind::Reinterpret(inner) = &argument.kind else {
            panic!("the argument keeps its representation wrapper");
        };
        assert!(matches!(
            &inner.kind,
            TypedValueKind::Var { name, instantiation }
                if *name == sym("h")
                    && instantiation.as_slice()
                        == [super::super::CoreInstantiation::Row(EffRow::Empty)]
        ));
    }

    // `let sc = Some(v) in match sc { Some(a) => a, None => () }` collapses to
    // `v` end to end via case-of-known-constructor, copy-propagation, and
    // dead-let, exactly like the legacy fixture.
    #[test]
    fn known_constructor_match_collapses_to_the_field() {
        let mut env = VerifyEnv::new();
        env.insert_constructor(
            sym("Some"),
            ConstructorSig::new(Vec::new(), 0, vec![source(Type::Int)], source(Type::Int)),
        );
        env.insert_constructor(
            sym("None"),
            ConstructorSig::new(Vec::new(), 1, Vec::new(), source(Type::Int)),
        );
        let some_v = TypedValue::new(
            source(Type::Int),
            TypedValueKind::Ctor {
                name: sym("Some"),
                tag: 0,
                instantiation: Vec::new(),
                fields: vec![var("v", source(Type::Int))],
            },
        );
        let case = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Case(
                var("sc", source(Type::Int)),
                vec![
                    (
                        TypedPattern::Ctor {
                            name: sym("Some"),
                            instantiation: Vec::new(),
                            fields: vec![Some(TypedBinder::new(sym("a"), source(Type::Int)))],
                        },
                        ret(var("a", source(Type::Int))),
                    ),
                    (
                        TypedPattern::Ctor {
                            name: sym("None"),
                            instantiation: Vec::new(),
                            fields: Vec::new(),
                        },
                        ret(int(0)),
                    ),
                ],
            ),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(ret(some_v)),
                TypedBinder::new(sym("sc"), source(Type::Int)),
                Box::new(case),
            ),
        );
        let functions = vec![TypedCoreFn::new(
            sym("f"),
            vec![TypedBinder::new(sym("v"), source(Type::Int))],
            body.clone(),
            CoreFnSig::new(Vec::new(), vec![source(Type::Int)], body.sig),
            0,
        )];
        let (actual, _) = run_simplify(functions, &env);
        assert_eq!(
            actual.functions()[0].body().kind(),
            &TypedCompKind::Return(var("v", source(Type::Int)))
        );
    }

    // `let x = 2 in let y = 3 in x + y` const-folds through copy-propagation
    // to `Return(Int(5))`, the parity-safe integer boundary.
    #[test]
    fn const_folds_integer_arithmetic_through_copy_propagation() {
        let env = VerifyEnv::new();
        let inner = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Prim(
                CoreOp::Add,
                var("x", source(Type::Int)),
                var("y", source(Type::Int)),
            ),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(ret(int(2))),
                TypedBinder::new(sym("x"), source(Type::Int)),
                Box::new(TypedComp::new(
                    pure(source(Type::Int)),
                    TypedCompKind::Bind(
                        Box::new(ret(int(3))),
                        TypedBinder::new(sym("y"), source(Type::Int)),
                        Box::new(inner),
                    ),
                )),
            ),
        );
        let (actual, _) = run_simplify(one_fn(body), &env);
        assert_eq!(
            actual.functions()[0].body().kind(),
            &TypedCompKind::Return(int(5))
        );
    }

    // An overflowing add is left as a residual `Prim`, matching the legacy
    // non-folding boundary exactly.
    #[test]
    fn overflowing_add_does_not_fold() {
        let env = VerifyEnv::new();
        let big = i64::MAX;
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Prim(CoreOp::Add, int(big), int(big)),
        );
        let (actual, ticks) = run_simplify(one_fn(body), &env);
        assert_eq!(ticks, 0);
        assert!(matches!(
            actual.functions()[0].body().kind(),
            TypedCompKind::Prim(CoreOp::Add, _, _)
        ));
    }

    // Float arithmetic and comparison fold bit-for-bit, matching the
    // evaluator's `dispatch_float_op`.
    #[test]
    fn const_folds_float_arithmetic_and_comparison() {
        let env = VerifyEnv::new();
        let lhs = TypedValue::new(source(Type::Float), TypedValueKind::Float(1.5));
        let rhs = TypedValue::new(source(Type::Float), TypedValueKind::Float(2.5));
        let body = TypedComp::new(
            pure(source(Type::Float)),
            TypedCompKind::Prim(CoreOp::Addf, lhs, rhs),
        );
        let (actual, _) = run_simplify(one_fn(body), &env);
        assert_eq!(
            actual.functions()[0].body().kind(),
            &TypedCompKind::Return(TypedValue::new(
                source(Type::Float),
                TypedValueKind::Float(4.0)
            ))
        );
    }

    // `byte_at` indexes UTF-8 bytes and returns `-1` outside the literal. These
    // are the native runtime's exact semantics, including continuation bytes.
    #[test]
    fn const_folds_byte_at_over_literal_strings() {
        let env = VerifyEnv::new();
        for (index, expected) in [(-1, -1), (0, 0xc3), (1, 0xa9), (2, -1)] {
            let body = TypedComp::new(
                pure(source(Type::Int)),
                TypedCompKind::StrBuiltin {
                    op: Builtin::ByteAt,
                    instantiation: Vec::new(),
                    args: vec![string("é"), int(index)],
                },
            );
            let (actual, ticks) = run_simplify(one_fn(body), &env);
            assert_eq!(ticks, 1);
            assert_eq!(
                actual.functions()[0].body().kind(),
                &TypedCompKind::Return(int(expected))
            );
        }
    }

    // A dynamic index retains the builtin while still simplifying its literal
    // arguments; the fold fires only when both inputs are known.
    #[test]
    fn byte_at_with_dynamic_index_does_not_fold() {
        let env = VerifyEnv::new();
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::StrBuiltin {
                op: Builtin::ByteAt,
                instantiation: Vec::new(),
                args: vec![string("abc"), var("index", source(Type::Int))],
            },
        );
        let functions = vec![TypedCoreFn::new(
            sym("f"),
            vec![TypedBinder::new(sym("index"), source(Type::Int))],
            body.clone(),
            CoreFnSig::new(Vec::new(), vec![source(Type::Int)], body.sig),
            0,
        )];
        let (actual, ticks) = run_simplify(functions, &env);
        assert_eq!(ticks, 0);
        assert!(matches!(
            actual.functions()[0].body().kind(),
            TypedCompKind::StrBuiltin {
                op: Builtin::ByteAt,
                ..
            }
        ));
    }

    fn sequence_case_fixture(capture: bool) -> (TypedComp, VerifyEnv) {
        let effect = sym("Ask");
        let operation = sym("ask");
        let mut env = VerifyEnv::new();
        env.insert_operation(
            operation,
            OperationSig::new(
                Vec::new(),
                Vec::new(),
                source(Type::Int),
                Label::bare(effect),
            ),
        );
        let row = EffRow::singleton(effect);
        let pair = source(Type::UnboxedTuple(vec![Type::Int, Type::Int]));
        let head = TypedComp::new(
            CompSig::new(source(Type::Int), row.clone()),
            TypedCompKind::Do {
                operation,
                instantiation: Vec::new(),
                args: Vec::new(),
            },
        );
        let rhs = TypedComp::new(
            CompSig::new(pair.clone(), row.clone()),
            TypedCompKind::Bind(
                Box::new(head),
                TypedBinder::new(sym("inner"), source(Type::Int)),
                Box::new(ret(TypedValue::new(
                    pair.clone(),
                    TypedValueKind::UnboxedTuple(vec![var("inner", source(Type::Int)), int(0)]),
                ))),
            ),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Case(
                var("pair", pair.clone()),
                vec![(
                    TypedPattern::Tuple(vec![
                        Some(TypedBinder::new(sym("selected"), source(Type::Int))),
                        None,
                    ]),
                    ret(var(
                        if capture { "inner" } else { "selected" },
                        source(Type::Int),
                    )),
                )],
            ),
        );
        (
            TypedComp::new(
                CompSig::new(source(Type::Int), row),
                TypedCompKind::Bind(
                    Box::new(rhs),
                    TypedBinder::new(sym("pair"), pair),
                    Box::new(body),
                ),
            ),
            env,
        )
    }

    #[test]
    fn case_of_sequence_removes_the_product_and_preserves_the_effect() {
        let (body, env) = sequence_case_fixture(false);
        let input = verify(UncheckedTypedCore::<Elaborated>::new(one_fn(body)), &env).unwrap();
        let (actual, _) = run_simplify(input.functions().to_vec(), &env);
        let body = actual.functions()[0].body();
        assert_eq!(body.sig().effects(), &EffRow::singleton(sym("Ask")));
        let TypedCompKind::Bind(head, binder, rest) = body.kind() else {
            panic!("the effectful prefix must remain");
        };
        assert!(
            matches!(head.kind(), TypedCompKind::Do { operation, .. } if *operation == sym("ask"))
        );
        assert_eq!(
            rest.kind(),
            &TypedCompKind::Return(var(binder.name().as_str(), source(Type::Int)))
        );
    }

    #[test]
    fn case_of_sequence_refuses_to_capture_the_continuations_free_variable() {
        let (body, env) = sequence_case_fixture(true);
        let function = TypedCoreFn::new(
            sym("f"),
            vec![TypedBinder::new(sym("inner"), source(Type::Int))],
            body.clone(),
            CoreFnSig::new(Vec::new(), vec![source(Type::Int)], body.sig().clone()),
            0,
        );
        verify(UncheckedTypedCore::<Elaborated>::new(vec![function]), &env).unwrap();
        let TypedCompKind::Bind(rhs, binder, rest) = body.kind() else {
            unreachable!();
        };
        assert!(case_of_sequence(binder, rhs, rest).is_none());
    }

    // `let t = thunk(...) in let r = force t in r` inlines the thunk body
    // directly at its sole force, dropping the allocation.
    #[test]
    fn used_once_thunk_inlines_at_its_force() {
        let env = VerifyEnv::new();
        let thunked = ret(int(9));
        let thunk_value = TypedValue::new(
            CoreType::Thunk(Box::new(thunked.sig.clone())),
            TypedValueKind::Thunk(Box::new(thunked)),
        );
        let force = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Force(var("t", CoreType::Thunk(Box::new(pure(source(Type::Int)))))),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(ret(thunk_value)),
                TypedBinder::new(sym("t"), CoreType::Thunk(Box::new(pure(source(Type::Int))))),
                Box::new(TypedComp::new(
                    pure(source(Type::Int)),
                    TypedCompKind::Bind(
                        Box::new(force),
                        TypedBinder::new(sym("r"), source(Type::Int)),
                        Box::new(ret(var("r", source(Type::Int)))),
                    ),
                )),
            ),
        );
        let (actual, _) = run_simplify(one_fn(body), &env);
        assert_eq!(
            actual.functions()[0].body().kind(),
            &TypedCompKind::Return(int(9))
        );
    }

    // `let x = (if c then Return(1) else Return(2)) in if x then A else B`
    // floats into the branches, collapsing the inner `if` on the spot.
    #[test]
    fn case_of_case_floats_and_collapses_the_inner_scrutinee() {
        let env = VerifyEnv::new();
        let cond = var("c", source(Type::Bool));
        let inner_if = TypedComp::new(
            pure(source(Type::Bool)),
            TypedCompKind::If(
                cond,
                Box::new(ret(TypedValue::new(
                    source(Type::Bool),
                    TypedValueKind::Bool(true),
                ))),
                Box::new(ret(TypedValue::new(
                    source(Type::Bool),
                    TypedValueKind::Bool(false),
                ))),
            ),
        );
        let outer_if = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::If(
                var("x", source(Type::Bool)),
                Box::new(ret(int(1))),
                Box::new(ret(int(2))),
            ),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(inner_if),
                TypedBinder::new(sym("x"), source(Type::Bool)),
                Box::new(outer_if),
            ),
        );
        let functions = vec![TypedCoreFn::new(
            sym("f"),
            vec![TypedBinder::new(sym("c"), source(Type::Bool))],
            body.clone(),
            CoreFnSig::new(Vec::new(), vec![source(Type::Bool)], body.sig),
            0,
        )];
        let (actual, _) = run_simplify(functions, &env);
        assert!(!free_comp_vars(actual.functions()[0].body()).contains(&sym("x")));
    }

    // A shadowing inner binder of the same name invalidates the outer env
    // entry rather than being satisfied by it.
    #[test]
    fn shadowing_only_invalidates_dependent_facts_in_that_branch() {
        let x = sym("x");
        let y = sym("y");
        let mut parent = Env::new();
        parent.bind(y, &var("x", source(Type::Int)));
        parent.refine_ctor(
            sym("v"),
            RefinedCtor {
                name: sym("Some"),
                fields: vec![Some(TypedBinder::new(x, source(Type::Int)))],
            },
        );
        let mut child = parent.narrow(&[x]);
        assert!(child.fact(y).is_none());
        assert!(child.refinement(sym("v")).is_none());
        child.bind(y, &var("x", source(Type::Int)));
        assert!(child.fact(y).is_some());
        assert!(child.narrow(&[x]).fact(y).is_none());
        let sibling = parent.narrow(&[sym("z")]);
        assert!(sibling.fact(y).is_some());
        assert!(sibling.refinement(sym("v")).is_some());
    }

    #[test]
    fn shadowing_binder_narrows_the_outer_env_entry() {
        let env = VerifyEnv::new();
        let inner = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(ret(int(2))),
                TypedBinder::new(sym("x"), source(Type::Int)),
                Box::new(ret(var("x", source(Type::Int)))),
            ),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(ret(int(1))),
                TypedBinder::new(sym("x"), source(Type::Int)),
                Box::new(inner),
            ),
        );
        let (actual, _) = run_simplify(one_fn(body), &env);
        assert_eq!(
            actual.functions()[0].body().kind(),
            &TypedCompKind::Return(int(2))
        );
    }

    // A nested thunk (thunk-of-thunk, forced once at each layer) inlines both
    // layers, matching the legacy pass applied twice at fixed point.
    #[test]
    fn nested_thunk_inlines_at_each_force() {
        let env = VerifyEnv::new();
        let innermost = ret(int(11));
        let inner_thunk = TypedValue::new(
            CoreType::Thunk(Box::new(innermost.sig.clone())),
            TypedValueKind::Thunk(Box::new(innermost)),
        );
        let inner_force = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Force(var("u", CoreType::Thunk(Box::new(pure(source(Type::Int)))))),
        );
        let outer_body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(ret(inner_thunk)),
                TypedBinder::new(sym("u"), CoreType::Thunk(Box::new(pure(source(Type::Int))))),
                Box::new(TypedComp::new(
                    pure(source(Type::Int)),
                    TypedCompKind::Bind(
                        Box::new(inner_force),
                        TypedBinder::new(sym("v"), source(Type::Int)),
                        Box::new(ret(var("v", source(Type::Int)))),
                    ),
                )),
            ),
        );
        let outer_thunk = TypedValue::new(
            CoreType::Thunk(Box::new(outer_body.sig.clone())),
            TypedValueKind::Thunk(Box::new(outer_body)),
        );
        let outer_force = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Force(var("t", CoreType::Thunk(Box::new(pure(source(Type::Int)))))),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(ret(outer_thunk)),
                TypedBinder::new(sym("t"), CoreType::Thunk(Box::new(pure(source(Type::Int))))),
                Box::new(TypedComp::new(
                    pure(source(Type::Int)),
                    TypedCompKind::Bind(
                        Box::new(outer_force),
                        TypedBinder::new(sym("r"), source(Type::Int)),
                        Box::new(ret(var("r", source(Type::Int)))),
                    ),
                )),
            ),
        );
        let (actual, _) = run_simplify(one_fn(body), &env);
        assert_eq!(
            actual.functions()[0].body().kind(),
            &TypedCompKind::Return(int(11))
        );
    }

    // A handled computation whose body simplifies (dead-let elimination
    // inside the handled body, ahead of an unhandled `Do`) descends through
    // `Handle` and its forwarding evidence unchanged.
    #[test]
    fn handler_body_simplifies_and_forwarding_survives() {
        let operation_name = sym("get");
        let effect_name = sym("State");
        let mut env = VerifyEnv::new();
        env.insert_operation(
            operation_name,
            super::super::OperationSig::new(
                Vec::new(),
                Vec::new(),
                source(Type::Int),
                Label::bare(effect_name),
            ),
        );
        env.insert_operation(
            sym("put"),
            super::super::OperationSig::new(
                Vec::new(),
                vec![source(Type::Int)],
                source(Type::Unit),
                Label::bare(effect_name),
            ),
        );
        let do_get = TypedComp::new(
            CompSig::new(source(Type::Int), EffRow::singleton(effect_name)),
            TypedCompKind::Do {
                operation: operation_name,
                instantiation: Vec::new(),
                args: Vec::new(),
            },
        );
        let dead_let = TypedComp::new(
            CompSig::new(source(Type::Int), EffRow::singleton(effect_name)),
            TypedCompKind::Bind(
                Box::new(ret(int(1))),
                TypedBinder::new(sym("_dead"), source(Type::Int)),
                Box::new(do_get),
            ),
        );
        let residual = CompSig::new(source(Type::Int), EffRow::singleton(effect_name));
        let resume = TypedBinder::new(
            sym("resume_partial"),
            CoreType::Thunk(Box::new(pure(CoreType::Function(Box::new(
                CoreFnSig::new(Vec::new(), vec![source(Type::Int)], residual.clone()),
            ))))),
        );
        let arm = TypedHandleOp::new(operation_name, Vec::new(), Vec::new(), resume, ret(int(0)));
        let body = TypedComp::new(
            residual,
            TypedCompKind::Handle {
                body: Box::new(dead_let),
                return_binder: None,
                return_body: None,
                finally_body: None,
                ops: TypedHandler::new(vec![arm]).unwrap().with_forwarded(vec![
                    super::super::TypedForward::new(sym("put"), Label::bare(effect_name)),
                ]),
            },
        );
        let (actual, _) = run_simplify(one_fn(body), &env);
        let TypedCompKind::Handle { body, ops, .. } = actual.functions()[0].body().kind() else {
            panic!("expected a surviving Handle node");
        };
        assert_eq!(
            body.kind(),
            &TypedCompKind::Do {
                operation: operation_name,
                instantiation: Vec::new(),
                args: Vec::new(),
            }
        );
        assert_eq!(ops.forwarded().len(), 1);
    }

    // A type-polymorphic identity call with an explicit instantiation
    // descends unchanged (no rewrite rule touches `App`/`instantiation`);
    // simplification is a no-op fixed point immediately.
    #[test]
    fn type_polymorphic_call_is_left_unchanged() {
        let env = VerifyEnv::new();
        let quantified = sym("a");
        let scheme = CoreFnSig::new(
            vec![CoreQuantifier::Type(quantified)],
            vec![CoreType::Source(Type::Var(quantified))],
            pure(CoreType::Source(Type::Var(quantified))),
        );
        let callee_ty = CoreType::Function(Box::new(scheme));
        let id_ty = CoreType::Thunk(Box::new(pure(callee_ty.clone())));
        let callee = TypedComp::new(
            pure(callee_ty),
            TypedCompKind::Force(var("id", id_ty.clone())),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::App {
                callee: Box::new(callee),
                instantiation: vec![super::super::CoreInstantiation::Type(Type::Int)],
                args: vec![int(1)],
            },
        );
        let functions = vec![TypedCoreFn::new(
            sym("f"),
            vec![TypedBinder::new(sym("id"), id_ty.clone())],
            body.clone(),
            CoreFnSig::new(Vec::new(), vec![id_ty], body.sig),
            0,
        )];
        let (_, ticks) = run_simplify(functions, &env);
        assert_eq!(ticks, 0);
    }

    // A row-polymorphic effect (`Force` of a thunk carrying a residual
    // `EffRow::Var`) cannot be dropped even though its result is unused: the
    // dead-let rule only ever discards a pure `Return` rhs. Simplification
    // therefore leaves the `Bind` and its row-polymorphic sig untouched.
    #[test]
    fn row_polymorphic_sig_survives_simplification() {
        let env = VerifyEnv::new();
        let quantified = sym("e");
        let eff_sig = CompSig::new(source(Type::Int), EffRow::Var(quantified));
        let thunk_ty = CoreType::Thunk(Box::new(eff_sig.clone()));
        let forced = TypedComp::new(
            eff_sig.clone(),
            TypedCompKind::Force(var("k", thunk_ty.clone())),
        );
        let body = TypedComp::new(
            eff_sig,
            TypedCompKind::Bind(
                Box::new(forced),
                TypedBinder::new(sym("_dead"), source(Type::Int)),
                Box::new(ret(int(3))),
            ),
        );
        let functions = vec![TypedCoreFn::new(
            sym("f"),
            vec![TypedBinder::new(sym("k"), thunk_ty.clone())],
            body.clone(),
            CoreFnSig::new(
                vec![CoreQuantifier::Row(quantified)],
                vec![thunk_ty],
                body.sig,
            ),
            0,
        )];
        let (actual, _) = run_simplify(functions, &env);
        assert_eq!(
            actual.functions()[0].body().sig().effects(),
            &EffRow::Var(quantified)
        );
    }

    // A fixture requiring two fixed-point rounds: the first pass folds `1+1`
    // to `2`, only after which the second pass can resolve the case scrutinee
    // that depends on the folded value being remembered.
    #[test]
    fn multi_round_fixed_point_folds_then_resolves_the_case() {
        let mut env = VerifyEnv::new();
        env.insert_constructor(
            sym("Some"),
            ConstructorSig::new(Vec::new(), 0, vec![source(Type::Int)], source(Type::Int)),
        );
        let folded_prim = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Prim(CoreOp::Add, int(1), int(1)),
        );
        let wrapped = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(folded_prim),
                TypedBinder::new(sym("n"), source(Type::Int)),
                Box::new(ret(TypedValue::new(
                    source(Type::Int),
                    TypedValueKind::Ctor {
                        name: sym("Some"),
                        tag: 0,
                        instantiation: Vec::new(),
                        fields: vec![var("n", source(Type::Int))],
                    },
                ))),
            ),
        );
        let case = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Case(
                var("wrapped", source(Type::Int)),
                vec![(
                    TypedPattern::Ctor {
                        name: sym("Some"),
                        instantiation: Vec::new(),
                        fields: vec![Some(TypedBinder::new(sym("field"), source(Type::Int)))],
                    },
                    ret(var("field", source(Type::Int))),
                )],
            ),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(wrapped),
                TypedBinder::new(sym("wrapped"), source(Type::Int)),
                Box::new(case),
            ),
        );
        let (actual, ticks) = run_simplify(one_fn(body), &env);
        assert!(ticks >= 4);
        assert_eq!(
            actual.functions()[0].body().kind(),
            &TypedCompKind::Return(int(2))
        );
    }

    // The literal folds mirror the runtime byte semantics exactly: byte_at
    // indexes bytes with -1 out of range, byte_len measures bytes, str_eq is
    // content equality. A miss on any non-literal argument folds nothing.
    #[test]
    fn string_builtins_fold_over_literals() {
        let text = TypedValue::new(source(Type::Str), TypedValueKind::Str("h\u{e9}".into()));
        let at = |i: i64| {
            const_fold_str_builtin(
                Builtin::ByteAt,
                &[
                    text.clone(),
                    TypedValue::new(source(Type::Int), TypedValueKind::Int(i)),
                ],
            )
        };
        assert_eq!(at(0), Some(TypedValueKind::Int(i64::from(b'h'))));
        assert_eq!(at(1), Some(TypedValueKind::Int(0xC3)));
        assert_eq!(at(3), Some(TypedValueKind::Int(-1)));
        assert_eq!(at(-1), Some(TypedValueKind::Int(-1)));
        assert_eq!(
            const_fold_str_builtin(Builtin::ByteLen, slice::from_ref(&text)),
            Some(TypedValueKind::Int(3))
        );
        assert_eq!(
            const_fold_str_builtin(Builtin::StrEq, &[text.clone(), text.clone()]),
            Some(TypedValueKind::Bool(true))
        );
        let other = TypedValue::new(source(Type::Str), TypedValueKind::Str("he".into()));
        assert_eq!(
            const_fold_str_builtin(Builtin::StrEq, &[text.clone(), other]),
            Some(TypedValueKind::Bool(false))
        );
        let dynamic = var("s", source(Type::Str));
        assert_eq!(const_fold_str_builtin(Builtin::ByteLen, &[dynamic]), None);
    }

    // A well-formed arm: sibling values are closed over the group's binders, so
    // the sequential Bind lowering matches the simultaneous semantics and a body
    // that mentions every binder builds without complaint.
    #[test]
    fn build_arm_accepts_independent_bindings() {
        let a = TypedBinder::new(sym("a"), source(Type::Int));
        let b = TypedBinder::new(sym("b"), source(Type::Int));
        let body = ret(int(0));
        let arm = build_arm(vec![(a, int(1)), (b, int(2))], &body);
        assert!(matches!(arm.kind, TypedCompKind::Bind(..)));
    }

    // The guard the sequential lowering rests on: a bound value that references a
    // sibling binder would be captured by the earlier `Bind`, silently misbinding
    // `{a = b, b = a}`. `build_arm` must reject it, in release as in debug.
    #[test]
    #[should_panic(expected = "references a sibling binder")]
    fn build_arm_rejects_cross_referenced_bindings() {
        let a = TypedBinder::new(sym("a"), source(Type::Int));
        let b = TypedBinder::new(sym("b"), source(Type::Int));
        let body = ret(int(0));
        // b := a and a := b: each value names the other's binder.
        build_arm(
            vec![
                (a, var("b", source(Type::Int))),
                (b, var("a", source(Type::Int))),
            ],
            &body,
        );
    }

    fn boolean(b: bool) -> TypedValue {
        TypedValue::new(source(Type::Bool), TypedValueKind::Bool(b))
    }

    // `let c = true in if c then 1 else 2` selects the then branch outright:
    // copy-propagation makes the condition literal, and the literal condition
    // discards the untaken branch.
    #[test]
    fn if_of_known_bool_selects_the_branch() {
        let env = VerifyEnv::new();
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(ret(boolean(true))),
                TypedBinder::new(sym("c"), source(Type::Bool)),
                Box::new(TypedComp::new(
                    pure(source(Type::Int)),
                    TypedCompKind::If(
                        var("c", source(Type::Bool)),
                        Box::new(ret(int(1))),
                        Box::new(ret(int(2))),
                    ),
                )),
            ),
        );
        let (actual, _) = run_simplify(one_fn(body), &env);
        assert_eq!(
            actual.functions()[0].body().kind(),
            &TypedCompKind::Return(int(1))
        );
    }

    // `if c then (if c then 1 else 2) else 3` folds the nested condition:
    // inside the then branch `c` is provably `true`, so the inner `if`
    // collapses to its then branch.
    #[test]
    fn branch_refinement_folds_a_nested_condition() {
        let env = VerifyEnv::new();
        let inner = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::If(
                var("c", source(Type::Bool)),
                Box::new(ret(int(1))),
                Box::new(ret(int(2))),
            ),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::If(
                var("c", source(Type::Bool)),
                Box::new(inner),
                Box::new(ret(int(3))),
            ),
        );
        let functions = vec![TypedCoreFn::new(
            sym("f"),
            vec![TypedBinder::new(sym("c"), source(Type::Bool))],
            body.clone(),
            CoreFnSig::new(Vec::new(), vec![source(Type::Bool)], body.sig),
            0,
        )];
        let (actual, _) = run_simplify(functions, &env);
        let TypedCompKind::If(_, then_branch, else_branch) = actual.functions()[0].body().kind()
        else {
            panic!("the outer conditional on the unknown parameter survives");
        };
        assert_eq!(then_branch.kind(), &TypedCompKind::Return(int(1)));
        assert_eq!(else_branch.kind(), &TypedCompKind::Return(int(3)));
    }

    // `match s { y => y }` selects the variable arm without any shape
    // knowledge: a first arm that matches unconditionally makes every later
    // arm unreachable and the match itself a rebinding.
    #[test]
    fn unconditional_first_arm_selects_immediately() {
        let env = VerifyEnv::new();
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Case(
                var("s", source(Type::Int)),
                vec![(
                    TypedPattern::Var(TypedBinder::new(sym("y"), source(Type::Int))),
                    ret(var("y", source(Type::Int))),
                )],
            ),
        );
        let functions = vec![TypedCoreFn::new(
            sym("f"),
            vec![TypedBinder::new(sym("s"), source(Type::Int))],
            body.clone(),
            CoreFnSig::new(Vec::new(), vec![source(Type::Int)], body.sig),
            0,
        )];
        let (actual, _) = run_simplify(functions, &env);
        assert_eq!(
            actual.functions()[0].body().kind(),
            &TypedCompKind::Return(var("s", source(Type::Int)))
        );
    }

    // A rematch of a scrutinee inside its own constructor arm collapses via
    // the recorded refinement: the inner `match s` rebinds the outer arm's
    // field binder instead of re-discriminating.
    #[test]
    fn refined_scrutinee_collapses_a_nested_rematch() {
        let mut env = VerifyEnv::new();
        env.insert_constructor(
            sym("Some"),
            ConstructorSig::new(Vec::new(), 0, vec![source(Type::Int)], source(Type::Int)),
        );
        env.insert_constructor(
            sym("None"),
            ConstructorSig::new(Vec::new(), 1, Vec::new(), source(Type::Int)),
        );
        let some_pat = |binder: &str| TypedPattern::Ctor {
            name: sym("Some"),
            instantiation: Vec::new(),
            fields: vec![Some(TypedBinder::new(sym(binder), source(Type::Int)))],
        };
        let none_pat = TypedPattern::Ctor {
            name: sym("None"),
            instantiation: Vec::new(),
            fields: Vec::new(),
        };
        let inner = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Case(
                var("s", source(Type::Int)),
                vec![
                    (some_pat("b"), ret(var("b", source(Type::Int)))),
                    (none_pat.clone(), ret(int(0))),
                ],
            ),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Case(
                var("s", source(Type::Int)),
                vec![(some_pat("a"), inner), (none_pat, ret(int(1)))],
            ),
        );
        let functions = vec![TypedCoreFn::new(
            sym("f"),
            vec![TypedBinder::new(sym("s"), source(Type::Int))],
            body.clone(),
            CoreFnSig::new(Vec::new(), vec![source(Type::Int)], body.sig),
            0,
        )];
        let (actual, _) = run_simplify(functions, &env);
        let TypedCompKind::Case(_, arms) = actual.functions()[0].body().kind() else {
            panic!("the outer match on the unknown parameter survives");
        };
        assert_eq!(
            arms[0].1.kind(),
            &TypedCompKind::Return(var("a", source(Type::Int)))
        );
    }

    // `let r = (x = 7) in r.x` returns the stored field: projection from a
    // record whose construction is in view needs no runtime load.
    #[test]
    fn projection_of_known_record_returns_the_field() {
        let env = VerifyEnv::new();
        let record_ty = source(Type::UnboxedRecord(vec![(sym("x"), Type::Int)]));
        let record = TypedValue::new(
            record_ty.clone(),
            TypedValueKind::UnboxedRecord(vec![(sym("x"), int(7))]),
        );
        let body = TypedComp::new(
            pure(source(Type::Int)),
            TypedCompKind::Bind(
                Box::new(ret(record)),
                TypedBinder::new(sym("r"), record_ty.clone()),
                Box::new(TypedComp::new(
                    pure(source(Type::Int)),
                    TypedCompKind::UnboxedProject(var("r", record_ty), sym("x")),
                )),
            ),
        );
        let (actual, _) = run_simplify(one_fn(body), &env);
        assert_eq!(
            actual.functions()[0].body().kind(),
            &TypedCompKind::Return(int(7))
        );
    }
}
