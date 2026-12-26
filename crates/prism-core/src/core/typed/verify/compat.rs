use std::collections::BTreeMap;

use crate::core::typed::{run_native, Depth};
use crate::types::coeffect::CoeffectFact;
use crate::types::variance::{Variance, Variances};
use prism_common::sym::Sym;
use prism_syntax::names;

use crate::types::ty::{EffRow, Label};
use crate::types::{repr_of_type, Type};

use super::super::violation::RowUnionError;
use super::super::{CompSig, CoreFnSig, CoreInstantiation, CoreQuantifier, CoreType, LoweredType};
use super::subst::{rename_fn_quantifier, substitute_core_type, substitute_sig};

/// The multiset join of two effect rows, which the verifier uses wherever a
/// node's row is the join of its subterms'.
///
/// Rows are multisets, so the join takes each label's maximum multiplicity.
/// This preserves the extra occurrence introduced by `mask<E>`.
///
/// # Errors
/// [`RowUnionError`] showing both tails, when they are distinct open ones: the
/// union of two unknown remainders is not something the checker can prove.
pub fn union_rows(left: &EffRow, right: &EffRow) -> Result<EffRow, RowUnionError> {
    let tail = match (left.tail(), right.tail()) {
        (a, b) if a == b => a.clone(),
        (EffRow::Empty, other) | (other, EffRow::Empty) => other.clone(),
        (a, b) => {
            return Err(RowUnionError::OpenTails {
                left: a.clone(),
                right: b.clone(),
            });
        }
    };
    // Per name: the reconciled label value plus each side's occurrence count.
    let mut names: BTreeMap<Sym, (Label, usize, usize)> = BTreeMap::new();
    for (label, is_left) in left
        .labels()
        .into_iter()
        .map(|l| (l, true))
        .chain(right.labels().into_iter().map(|l| (l, false)))
    {
        match names.get_mut(&label.name) {
            Some((existing, cl, cr)) => {
                // A bare label adopts the other occurrence's arguments; two
                // differently parameterized occurrences conflict. Desugared
                // `var` labels reach the verifier in both bare and typed forms.
                if existing.args != label.args {
                    if existing.args.is_empty() {
                        existing.args.clone_from(&label.args);
                    } else if !label.args.is_empty() {
                        return Err(RowUnionError::Labels {
                            left: existing.clone(),
                            right: label.clone(),
                        });
                    }
                }
                *(if is_left { cl } else { cr }) += 1;
            }
            None => {
                names.insert(
                    label.name,
                    (label.clone(), usize::from(is_left), usize::from(!is_left)),
                );
            }
        }
    }
    let mut out: Vec<Label> = Vec::new();
    for (label, cl, cr) in names.into_values() {
        for _ in 0..cl.max(cr) {
            out.push(label.clone());
        }
    }
    Ok(EffRow::canonical(out, tail))
}

#[must_use]
pub fn core_subtype(actual: &CoreType, expected: &CoreType) -> bool {
    core_subtype_at(actual, expected, 0, None)
}

pub(super) fn core_subtype_at(
    actual: &CoreType,
    expected: &CoreType,
    bound: usize,
    signs: Option<&Variances>,
) -> bool {
    actual == expected
        || run_native(core_subtype_step(
            &mut Depth::native(),
            actual,
            expected,
            bound,
            signs,
        ))
}

async fn core_subtype_step(
    depth: &mut Depth<'_>,
    actual: &CoreType,
    expected: &CoreType,
    bound: usize,
    signs: Option<&Variances>,
) -> bool {
    if actual == expected {
        return true;
    }
    match (actual, expected) {
        (CoreType::Source(actual), CoreType::Source(expected)) => {
            source_subtype(actual, expected, signs)
        }
        (CoreType::Thunk(actual), CoreType::Thunk(expected)) => {
            sig_subtype_step(depth, actual, expected, bound, signs).await
        }
        (CoreType::Function(actual), CoreType::Function(expected)) => {
            fn_sig_subtype_step(depth, actual, expected, bound, signs).await
        }
        // Mutable cells and reuse tokens are invariant in their payload.
        (CoreType::Ref(actual), CoreType::Ref(expected))
        | (CoreType::ReuseToken(actual), CoreType::ReuseToken(expected)) => actual == expected,
        (CoreType::Lowered(actual), CoreType::Lowered(expected)) => actual == expected,
        _ => false,
    }
}

#[must_use]
pub fn lowered_representation_conversion(actual: &CoreType, expected: &CoreType) -> bool {
    let runtime_word = |ty: &CoreType| {
        matches!(
            ty,
            CoreType::Source(ty) if repr_of_type(ty).is_gc_value()
        ) || matches!(
            ty,
            CoreType::Thunk(_) | CoreType::Function(_) | CoreType::Ref(_)
        )
    };
    match (actual, expected) {
        (actual, CoreType::Lowered(LoweredType::Word)) if runtime_word(actual) => true,
        (CoreType::Lowered(LoweredType::Word), expected) if runtime_word(expected) => true,
        // The empty continuation queue IS the unit immediate at runtime: the
        // interpreter's and the native runtime's `taq_uncons` both read the
        // unit/zero word as `TQNil`. This licenses exactly `abi::empty_queue`,
        // which mints the trampoline's initial queue by reinterpreting a
        // source unit rather than allocating a nil cell.
        (CoreType::Source(Type::Unit), CoreType::Lowered(LoweredType::Queue(_))) => true,
        // A cell over a closed row is a cell over any row including it: the
        // operations it may carry are drawn from the narrower set, and its
        // continuations run under the wider row. The other direction would
        // hide an operation, so it is not a conversion.
        (
            CoreType::Lowered(LoweredType::Eff(actual)),
            CoreType::Lowered(LoweredType::Eff(expected)),
        ) => matches!(actual.tail(), EffRow::Empty) && row_included(actual, expected),
        _ => false,
    }
}

#[must_use]
pub fn representation_preserving(actual: &CoreType, expected: &CoreType) -> bool {
    representation_preserving_by(actual, expected, row_reinterpretable)
}

/// The substitution-stable restriction of [`representation_preserving`]: the
/// target row's abstract tail absorbs nothing.
///
/// `row_reinterpretable`'s absorb rule is sound only at verification time,
/// when every remaining row variable is rigid for good; a pass that may still
/// substitute rows through the coercion's types (elaboration solving,
/// specialization, inlining) must not mint a cast a later instantiation can
/// turn into a concrete label vanishing into a smaller concrete row, which the
/// verifier rejects as laundering.
#[must_use]
pub fn representation_preserving_stable(actual: &CoreType, expected: &CoreType) -> bool {
    representation_preserving_by(actual, expected, |actual, expected| {
        // A forwarded callback constrains the fresh row at a call site.
        // Casting here skips subsumption, so the flexible row can default
        // to pure before the caller's rigid tail acquires concrete labels.
        if matches!(actual.tail(), EffRow::Var(_)) && matches!(expected.tail(), EffRow::Exist(_)) {
            return false;
        }
        let closed = EffRow::canonical(actual.labels().into_iter().cloned(), EffRow::Empty);
        row_included(&closed, expected)
    })
}

fn representation_preserving_by(
    actual: &CoreType,
    expected: &CoreType,
    rows: impl Fn(&EffRow, &EffRow) -> bool,
) -> bool {
    if matches!(
        (actual, expected),
        (CoreType::Source(Type::Int), CoreType::Source(Type::Char))
            | (CoreType::Source(Type::Char), CoreType::Source(Type::Int))
    ) {
        return true;
    }
    let (CoreType::Thunk(actual), CoreType::Thunk(expected)) = (actual, expected) else {
        return false;
    };
    let (CoreType::Function(actual_fn), CoreType::Function(expected_fn)) =
        (actual.result(), expected.result())
    else {
        return false;
    };
    let Some((actual_fn, expected_fn)) = alpha_align_fn_sigs(actual_fn, expected_fn, 0) else {
        return false;
    };
    actual.effects() == expected.effects()
        && actual_fn.params() == expected_fn.params()
        && actual_fn.body().result() == expected_fn.body().result()
        && rows(actual_fn.body().effects(), expected_fn.body().effects())
}

/// Whether a representation-preserving coercion may relabel a thunk's inner
/// row from `actual` to `expected`. A target row with an abstract tail
/// absorbs anything. That absorption is sound only for casts minted at
/// effect lowering, where the flow plan is the proof and the threading
/// route's recast relies on it: one consumer does prove purity from an open row's
/// explicit heads (stream fusion's effect witness), so an absorb-blessed cast
/// reaching fusion would hide an effectful thunk behind the tail. Fusion runs
/// strictly before lowering, and every pre-lowering mint or splice site (the
/// typed builder's cast shortcut, inline's post-substitution recheck) uses
/// [`representation_preserving_stable`] instead, which is what keeps the
/// laundering shape out of the trees fusion walks. Against a concrete
/// target, the source's own
/// abstract tail may instantiate away, but every concrete label the source
/// names must survive into the target. The one locally refutable laundering
/// shape, a concrete label vanishing into a smaller concrete row (`{IO}` to
/// `{}`), stays rejected: it would let a later pass treat an effectful thunk
/// as pure.
fn row_reinterpretable(actual: &EffRow, expected: &EffRow) -> bool {
    if matches!(expected.tail(), EffRow::Var(_)) {
        return true;
    }
    let closed = EffRow::canonical(actual.labels().into_iter().cloned(), EffRow::Empty);
    row_included(&closed, expected)
}

async fn fn_sig_subtype_step(
    depth: &mut Depth<'_>,
    actual: &CoreFnSig,
    expected: &CoreFnSig,
    bound: usize,
    signs: Option<&Variances>,
) -> bool {
    let Some((actual, expected)) = alpha_align_fn_sigs(actual, expected, bound)
        .or_else(|| specialize_ambient_row(actual, expected, bound))
    else {
        return false;
    };
    let nested = bound + expected.quantifiers().len();
    params_eq_step(depth, &actual, &expected, nested).await
        && sig_subtype_step(depth, actual.body(), expected.body(), nested, signs).await
}

/// A function polymorphic in the row its body runs at is a subtype of that
/// function at any one row. Rows are erased, so the specialization costs
/// nothing at runtime, and the body's own tail says which quantifier it is:
/// the one trailing row quantifier `actual` binds beyond `expected`'s, which
/// takes whatever `expected`'s body row holds beyond `actual`'s own labels.
/// The quantifiers both sides share are aligned first, so that row may name
/// one of them.
fn specialize_ambient_row(
    actual: &CoreFnSig,
    expected: &CoreFnSig,
    bound: usize,
) -> Option<(CoreFnSig, CoreFnSig)> {
    let shared = expected.quantifiers().len();
    let [CoreQuantifier::Row(ambient)] = actual.quantifiers().get(shared..)? else {
        return None;
    };
    let ambient = *ambient;
    let prefix = CoreFnSig::new(
        actual.quantifiers()[..shared].to_vec(),
        actual.params().to_vec(),
        actual.body().clone(),
    );
    let (prefix, expected) = alpha_align_fn_sigs(&prefix, expected, bound)?;
    let own = prefix.body().effects();
    if own.tail() != &EffRow::Var(ambient) {
        return None;
    }
    let mut remaining: Vec<Label> = expected
        .body()
        .effects()
        .labels()
        .into_iter()
        .cloned()
        .collect();
    for label in own.labels() {
        let position = remaining
            .iter()
            .position(|wanted| wanted.name == label.name)?;
        remaining.remove(position);
    }
    let row = EffRow::canonical(remaining, expected.body().effects().tail().clone());
    let quantifiers = [CoreQuantifier::Row(ambient)];
    let arguments = [CoreInstantiation::Row(row)];
    let specialized = CoreFnSig::new(
        prefix.quantifiers().to_vec(),
        prefix
            .params()
            .iter()
            .map(|ty| substitute_core_type(ty, &quantifiers, &arguments))
            .collect(),
        substitute_sig(prefix.body(), &quantifiers, &arguments),
    );
    Some((specialized, expected))
}

/// Structural equality of Core types up to the spelling of bound quantifiers.
///
/// Substitution renames a quantifier whenever an inserted variable would be
/// captured, so a declared scheme and its instantiated copy can differ only
/// in spelling and still name one type.
#[must_use]
pub fn core_type_eq(actual: &CoreType, expected: &CoreType) -> bool {
    core_type_eq_at(actual, expected, 0)
}

fn core_type_eq_at(actual: &CoreType, expected: &CoreType, bound: usize) -> bool {
    actual == expected
        || run_native(core_type_eq_step(
            &mut Depth::native(),
            actual,
            expected,
            bound,
        ))
}

async fn core_type_eq_step(
    depth: &mut Depth<'_>,
    actual: &CoreType,
    expected: &CoreType,
    bound: usize,
) -> bool {
    if actual == expected {
        return true;
    }
    match (actual, expected) {
        (CoreType::Thunk(actual), CoreType::Thunk(expected)) => {
            sig_eq_step(depth, actual, expected, bound).await
        }
        (CoreType::Function(actual), CoreType::Function(expected)) => {
            fn_sig_eq_step(depth, actual, expected, bound).await
        }
        (CoreType::Ref(actual), CoreType::Ref(expected))
        | (CoreType::ReuseToken(actual), CoreType::ReuseToken(expected)) => {
            depth
                .descend(async |depth| core_type_eq_step(depth, actual, expected, bound).await)
                .await
        }
        _ => false,
    }
}

async fn sig_eq_step(
    depth: &mut Depth<'_>,
    actual: &CompSig,
    expected: &CompSig,
    bound: usize,
) -> bool {
    depth
        .descend(async |depth| {
            core_type_eq_step(depth, actual.result(), expected.result(), bound).await
        })
        .await
        && actual.effects() == expected.effects()
}

async fn fn_sig_eq_step(
    depth: &mut Depth<'_>,
    actual: &CoreFnSig,
    expected: &CoreFnSig,
    bound: usize,
) -> bool {
    let Some((actual, expected)) = alpha_align_fn_sigs(actual, expected, bound) else {
        return false;
    };
    let nested = bound + expected.quantifiers().len();
    params_eq_step(depth, &actual, &expected, nested).await
        && sig_eq_step(depth, actual.body(), expected.body(), nested).await
}

// Parameters remain invariant. Only bound names may differ, including
// inside a polymorphic thunk passed as evidence.
async fn params_eq_step(
    depth: &mut Depth<'_>,
    actual: &CoreFnSig,
    expected: &CoreFnSig,
    bound: usize,
) -> bool {
    if actual.params().len() != expected.params().len() {
        return false;
    }
    for (actual, expected) in actual.params().iter().zip(expected.params()) {
        if !depth
            .descend(async |depth| core_type_eq_step(depth, actual, expected, bound).await)
            .await
        {
            return false;
        }
    }
    true
}

/// Rename corresponding function quantifiers to shared names before a structural
/// comparison. Quantifier spelling is not part of a Core type, and substitution
/// deliberately changes it to avoid capture.
///
/// The rename target is a deterministic per-index binder ([`names::compare_binder`]),
/// not a global fresh symbol: a read-only compatibility check must not mint
/// identities, or the count and order of comparisons the verifier happens to
/// perform would shift every downstream generated name and let a debug and a
/// release build disagree on binder identity. The `%cmp` namespace is disjoint
/// from every source and witness quantifier, so the rename stays capture-free.
/// Start after the enclosing binders so an inner quantifier cannot alias
/// an outer variable referenced from the same signature.
fn alpha_align_fn_sigs(
    actual: &CoreFnSig,
    expected: &CoreFnSig,
    bound: usize,
) -> Option<(CoreFnSig, CoreFnSig)> {
    if actual.quantifiers().len() != expected.quantifiers().len() {
        return None;
    }
    if !actual
        .quantifiers()
        .iter()
        .zip(expected.quantifiers())
        .all(|(actual, expected)| {
            matches!(
                (actual, expected),
                (CoreQuantifier::Type(_), CoreQuantifier::Type(_))
                    | (CoreQuantifier::Row(_), CoreQuantifier::Row(_))
            )
        })
    {
        return None;
    }

    let mut actual = actual.clone();
    let mut expected = expected.clone();
    for index in 0..actual.quantifiers().len() {
        let shared = Sym::new(&names::compare_binder(bound + index));
        actual = rename_fn_quantifier(&actual, index, shared);
        expected = rename_fn_quantifier(&expected, index, shared);
    }
    Some((actual, expected))
}

fn source_subtype(actual: &Type, expected: &Type, signs: Option<&Variances>) -> bool {
    actual == expected
        || run_native(source_subtype_step(
            &mut Depth::native(),
            actual,
            expected,
            signs,
        ))
}

// Pointwise subtyping of two field lists of one length.
async fn source_subtypes_step(
    depth: &mut Depth<'_>,
    actual: &[Type],
    expected: &[Type],
    signs: Option<&Variances>,
) -> bool {
    if actual.len() != expected.len() {
        return false;
    }
    for (actual, expected) in actual.iter().zip(expected) {
        if !depth
            .descend(async |depth| source_subtype_step(depth, actual, expected, signs).await)
            .await
        {
            return false;
        }
    }
    true
}

async fn source_subtype_step(
    depth: &mut Depth<'_>,
    actual: &Type,
    expected: &Type,
    signs: Option<&Variances>,
) -> bool {
    if actual == expected {
        return true;
    }
    match (actual, expected) {
        (Type::Con(n, xs), Type::Con(m, ys)) if n == m && xs.len() == ys.len() => {
            let vs = signs.and_then(|m| m.get(n)).map(Vec::as_slice);
            for (i, (a, b)) in xs.iter().zip(ys).enumerate() {
                let holds = match Variance::at(*n, vs, i) {
                    Variance::Covariant => {
                        depth
                            .descend(async |depth| source_subtype_step(depth, a, b, signs).await)
                            .await
                    }
                    Variance::Contravariant => {
                        depth
                            .descend(async |depth| source_subtype_step(depth, b, a, signs).await)
                            .await
                    }
                    _ => source_repr_eq(a, b),
                };
                if !holds {
                    return false;
                }
            }
            true
        }
        (Type::Coeffect(a, x), Type::Coeffect(b, y)) if x == y => {
            depth
                .descend(async |depth| source_subtype_step(depth, a, b, signs).await)
                .await
        }
        (_, Type::Coeffect(b, row)) if row.is_multiplicity_only() => {
            depth
                .descend(async |depth| source_subtype_step(depth, actual, b, signs).await)
                .await
        }
        (Type::Coeffect(a, row), _)
            if row.is_multiplicity_only() && row.multiplicity() != Some(CoeffectFact::Once) =>
        {
            depth
                .descend(async |depth| source_subtype_step(depth, a, expected, signs).await)
                .await
        }
        (Type::Fun(xs, r, x), Type::Fun(ys, s, y)) => {
            xs.len() == ys.len()
                && row_repr_eq(r, s)
                && source_subtypes_step(depth, ys, xs, signs).await
                && depth
                    .descend(async |depth| source_subtype_step(depth, x, y, signs).await)
                    .await
        }
        (Type::Tuple(xs), Type::Tuple(ys)) | (Type::UnboxedTuple(xs), Type::UnboxedTuple(ys)) => {
            source_subtypes_step(depth, xs, ys, signs).await
        }
        (Type::UnboxedRecord(xs), Type::UnboxedRecord(ys)) => {
            if xs.len() != ys.len() {
                return false;
            }
            for ((n, a), (m, b)) in xs.iter().zip(ys) {
                if n != m
                    || !depth
                        .descend(async |depth| source_subtype_step(depth, a, b, signs).await)
                        .await
                {
                    return false;
                }
            }
            true
        }
        (Type::OrNull(a), Type::OrNull(b)) => {
            depth
                .descend(async |depth| source_subtype_step(depth, a, b, signs).await)
                .await
        }
        _ => source_repr_eq(actual, expected),
    }
}

fn source_repr_eq(actual: &Type, expected: &Type) -> bool {
    actual == expected || run_native(source_repr_eq_step(&mut Depth::native(), actual, expected))
}

// Pointwise representation equality of two field lists of one length.
async fn source_repr_eqs_step(depth: &mut Depth<'_>, actual: &[Type], expected: &[Type]) -> bool {
    if actual.len() != expected.len() {
        return false;
    }
    for (actual, expected) in actual.iter().zip(expected) {
        if !depth
            .descend(async |depth| source_repr_eq_step(depth, actual, expected).await)
            .await
        {
            return false;
        }
    }
    true
}

async fn source_repr_eq_step(depth: &mut Depth<'_>, actual: &Type, expected: &Type) -> bool {
    if actual == expected
        || matches!(
            (actual, expected),
            (Type::Int, Type::Char) | (Type::Char, Type::Int)
        )
    {
        return true;
    }
    match (actual, expected) {
        (Type::Fun(ap, ae, ar), Type::Fun(ep, ee, er)) => {
            source_repr_eqs_step(depth, ap, ep).await
                && row_repr_eq_step(depth, ae, ee).await
                && depth
                    .descend(async |depth| source_repr_eq_step(depth, ar, er).await)
                    .await
        }
        (Type::Con(an, aa), Type::Con(en, ea)) if an == en => {
            source_repr_eqs_step(depth, aa, ea).await
        }
        (Type::App(ah, aa), Type::App(eh, ea)) => {
            depth
                .descend(async |depth| source_repr_eq_step(depth, ah, eh).await)
                .await
                && depth
                    .descend(async |depth| source_repr_eq_step(depth, aa, ea).await)
                    .await
        }
        (Type::Tuple(af), Type::Tuple(ef)) | (Type::UnboxedTuple(af), Type::UnboxedTuple(ef)) => {
            source_repr_eqs_step(depth, af, ef).await
        }
        (Type::UnboxedRecord(af), Type::UnboxedRecord(ef)) => {
            if af.len() != ef.len() {
                return false;
            }
            for ((an, a), (en, e)) in af.iter().zip(ef) {
                if an != en
                    || !depth
                        .descend(async |depth| source_repr_eq_step(depth, a, e).await)
                        .await
                {
                    return false;
                }
            }
            true
        }
        (Type::OrNull(a), Type::OrNull(e)) => {
            depth
                .descend(async |depth| source_repr_eq_step(depth, a, e).await)
                .await
        }
        (Type::Row(a), Type::Row(e)) => row_repr_eq_step(depth, a, e).await,
        (Type::Coeffect(a, ar), Type::Coeffect(e, er)) if ar == er => {
            depth
                .descend(async |depth| source_repr_eq_step(depth, a, e).await)
                .await
        }
        (Type::Forall(an, a), Type::Forall(en, e))
        | (Type::RowForall(an, a), Type::RowForall(en, e))
            if an == en =>
        {
            depth
                .descend(async |depth| source_repr_eq_step(depth, a, e).await)
                .await
        }
        _ => false,
    }
}

fn row_repr_eq(actual: &EffRow, expected: &EffRow) -> bool {
    run_native(row_repr_eq_step(&mut Depth::native(), actual, expected))
}

async fn row_repr_eq_step(depth: &mut Depth<'_>, actual: &EffRow, expected: &EffRow) -> bool {
    if actual.tail() != expected.tail() {
        return false;
    }
    let (actual, expected) = (actual.labels(), expected.labels());
    if actual.len() != expected.len() {
        return false;
    }
    for (a, e) in actual.iter().zip(expected) {
        if a.name != e.name || !source_repr_eqs_step(depth, &a.args, &e.args).await {
            return false;
        }
    }
    true
}

async fn sig_subtype_step(
    depth: &mut Depth<'_>,
    actual: &CompSig,
    expected: &CompSig,
    bound: usize,
    signs: Option<&Variances>,
) -> bool {
    depth
        .descend(async |depth| {
            core_subtype_step(depth, actual.result(), expected.result(), bound, signs).await
        })
        .await
        && row_included(actual.effects(), expected.effects())
}

pub(in crate::core::typed) fn row_included(actual: &EffRow, expected: &EffRow) -> bool {
    if actual == expected || actual == &EffRow::Empty {
        return true;
    }
    let expected_labels = expected.labels();
    for label in actual.labels() {
        // A label matches an occurrence with the same name whose argument
        // lists agree, where a bare spelling agrees with anything (the same
        // two-point join `union_rows` applies, and for the same client: a
        // desugared `var` cell's private label reaches comparisons both bare
        // and carrying its state type). Two *differently* parameterized
        // occurrences never match.
        if !expected_labels.iter().any(|wanted| {
            wanted.name == label.name
                && (wanted.args == label.args || wanted.args.is_empty() || label.args.is_empty())
        }) {
            return false;
        }
    }
    // Closed and rigid upper bounds must cover each label's multiplicity. An
    // existential tail can absorb any surplus occurrence.
    if matches!(expected.tail(), EffRow::Empty | EffRow::Var(_)) {
        let mut demanded: BTreeMap<Sym, usize> = BTreeMap::new();
        for label in actual.labels() {
            *demanded.entry(label.name).or_default() += 1;
        }
        for (name, count) in demanded {
            if count > expected_labels.iter().filter(|w| w.name == name).count() {
                return false;
            }
        }
    }
    match actual.tail() {
        EffRow::Empty => true,
        EffRow::Var(name) => expected.tail() == &EffRow::Var(*name),
        // Existentials are independently rejected by `check_row`; they cannot
        // be evidence for subtyping.
        EffRow::Exist(_) | EffRow::Extend(..) => false,
    }
}
