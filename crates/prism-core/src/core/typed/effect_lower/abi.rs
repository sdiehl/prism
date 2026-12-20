//! Phase-private typed signatures for the reified effect runtime.

use crate::core::builtins::Builtin;
use crate::core::effect_abi::{
    BOUNCE_TAG, EBIND, EBOUNCE, EFF_CTORS, EOP, EPURE, ERESUME, OP_TAG, PEND, PENDING, PEND_TAG,
    PURE_TAG, QAPPLY, RESUME_TAG, TQCONS, TQCONS_TAG, TQNIL, TQNIL_TAG,
};
use crate::types::ty::EffRow;
use crate::types::Type;
use prism_common::sym::Sym;
use prism_syntax::names;

use super::super::traverse::Rewrite;
use super::super::verify::{lowered_representation_conversion, ConstructorSig, VerifyEnv};
use super::super::{
    CompSig, CoreFnSig, CoreInstantiation, CoreQuantifier, CoreType, LoweredType, TypedBinder,
    TypedComp, TypedCompKind, TypedCoreFn, TypedPattern, TypedValue, TypedValueKind,
};
use super::binder_var;

const ABI_ROW: &str = "rho_eff@";

/// Whether a tail answering with this constructor is answering with an effect
/// cell.
///
/// Every cell constructor counts: a resumption and a bounce are cells the
/// runtime drives exactly as it drives a pure or an operation cell.
#[must_use]
pub fn is_monadic_tail_constructor(name: Sym) -> bool {
    EFF_CTORS.contains(&name.as_str())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LoweredReprKind {
    General,
    QueuePack,
    QueueUnpack,
}

/// Construction authority for a phase-private lowered representation node.
///
/// The type is public because typed transformations must preserve the token,
/// but its field is private so only this ABI module can create one. Queue words
/// use distinct evidence: they cross the generic `EPure`/`ebind` payload slot,
/// but are not part of the ordinary source-value representation relation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoweredReprProof(LoweredReprKind);

impl LoweredReprProof {
    pub(in crate::core::typed) fn validates(&self, actual: &CoreType, expected: &CoreType) -> bool {
        match self.0 {
            LoweredReprKind::General => lowered_representation_conversion(actual, expected),
            LoweredReprKind::QueuePack => matches!(
                (actual, expected),
                (
                    CoreType::Lowered(LoweredType::Queue(_)),
                    CoreType::Lowered(LoweredType::Word)
                )
            ),
            LoweredReprKind::QueueUnpack => matches!(
                (actual, expected),
                (
                    CoreType::Lowered(LoweredType::Word),
                    CoreType::Lowered(LoweredType::Queue(_))
                )
            ),
        }
    }
}

const fn lowered(kind: LoweredType) -> CoreType {
    CoreType::Lowered(kind)
}

#[must_use]
pub const fn word() -> CoreType {
    lowered(LoweredType::Word)
}

#[must_use]
pub const fn eff(row: EffRow) -> CoreType {
    lowered(LoweredType::Eff(row))
}

/// Whether a type is the phase-private effect cell, whatever its row.
///
/// This is the one structural witness that a computation was built by the
/// monadic builder, and the only way a later phase can tell the two conventions
/// apart: the thunk that suspends it carries no other mark.
#[must_use]
pub const fn is_eff(ty: &CoreType) -> bool {
    matches!(ty, CoreType::Lowered(LoweredType::Eff(_)))
}

/// Whether a computation answering with this result type answers at the monadic
/// convention.
///
/// A lambda answers through its own body, so the function case is part of the
/// same question rather than a second one: a thunk suspending `\(x) -> Eff` is
/// as much the monadic builder's output as one suspending `Eff` directly.
#[must_use]
pub fn answers_with_effect_cell(result: &CoreType) -> bool {
    match result {
        CoreType::Function(signature) => is_eff(signature.body().result()),
        result => is_eff(result),
    }
}

#[must_use]
pub const fn queue(row: EffRow) -> CoreType {
    lowered(LoweredType::Queue(row))
}

const fn queue_view(row: EffRow) -> CoreType {
    lowered(LoweredType::QueueView(row))
}

const fn source(ty: Type) -> CoreType {
    CoreType::Source(ty)
}

const fn pure(result: CoreType) -> CompSig {
    CompSig::new(result, EffRow::Empty)
}

#[must_use]
pub fn kont(row: EffRow) -> CoreType {
    let result = eff(row.clone());
    CoreType::Thunk(Box::new(CompSig::new(
        CoreType::Function(Box::new(CoreFnSig::new(
            Vec::new(),
            vec![word()],
            CompSig::new(result, row),
        ))),
        EffRow::Empty,
    )))
}

#[must_use]
pub fn bounce(row: EffRow) -> CoreType {
    let result = eff(row.clone());
    CoreType::Thunk(Box::new(CompSig::new(
        CoreType::Function(Box::new(CoreFnSig::new(
            Vec::new(),
            Vec::new(),
            CompSig::new(result, row),
        ))),
        EffRow::Empty,
    )))
}

fn abi_row() -> Sym {
    Sym::from(ABI_ROW)
}

#[must_use]
pub fn row_instantiation(row: EffRow) -> Vec<CoreInstantiation> {
    vec![CoreInstantiation::Row(row)]
}

pub fn insert(env: &mut VerifyEnv) {
    let row = abi_row();
    let residual = EffRow::Var(row);
    env.insert_constructor(
        Sym::from(EPURE),
        ConstructorSig::new(
            vec![CoreQuantifier::Row(row)],
            PURE_TAG,
            vec![word()],
            eff(residual.clone()),
        ),
    );
    env.insert_constructor(
        Sym::from(EOP),
        ConstructorSig::new(
            vec![CoreQuantifier::Row(row)],
            OP_TAG,
            vec![
                source(Type::Int),
                source(Type::Int),
                word(),
                queue(residual.clone()),
            ],
            eff(residual.clone()),
        ),
    );
    env.insert_constructor(
        Sym::from(ERESUME),
        ConstructorSig::new(
            vec![CoreQuantifier::Row(row)],
            RESUME_TAG,
            vec![queue(residual.clone()), word()],
            eff(residual.clone()),
        ),
    );
    env.insert_constructor(
        Sym::from(EBOUNCE),
        ConstructorSig::new(
            vec![CoreQuantifier::Row(row)],
            BOUNCE_TAG,
            vec![bounce(residual.clone())],
            eff(residual.clone()),
        ),
    );
    env.insert_constructor(
        Sym::from(TQNIL),
        ConstructorSig::new(
            vec![CoreQuantifier::Row(row)],
            TQNIL_TAG,
            Vec::new(),
            queue_view(residual.clone()),
        ),
    );
    env.insert_constructor(
        Sym::from(TQCONS),
        ConstructorSig::new(
            vec![CoreQuantifier::Row(row)],
            TQCONS_TAG,
            vec![kont(residual.clone()), queue(residual.clone())],
            queue_view(residual.clone()),
        ),
    );

    env.insert_builtin_override(
        Builtin::TaqSnoc,
        CoreFnSig::new(
            vec![CoreQuantifier::Row(row)],
            vec![queue(residual.clone()), kont(residual.clone())],
            pure(queue(residual.clone())),
        ),
    );
    env.insert_builtin_override(
        Builtin::TaqConcat,
        CoreFnSig::new(
            vec![CoreQuantifier::Row(row)],
            vec![queue(residual.clone()), queue(residual.clone())],
            pure(queue(residual.clone())),
        ),
    );
    env.insert_builtin_override(
        Builtin::TaqUncons,
        CoreFnSig::new(
            vec![CoreQuantifier::Row(row)],
            vec![queue(residual.clone())],
            pure(queue_view(residual.clone())),
        ),
    );

    env.insert_builtin_override(
        Builtin::DriveEnter,
        CoreFnSig::new(Vec::new(), Vec::new(), pure(source(Type::Int))),
    );
    env.insert_builtin_override(
        Builtin::DriveLeave,
        CoreFnSig::new(
            vec![CoreQuantifier::Row(row)],
            vec![source(Type::Int), eff(residual.clone())],
            pure(eff(residual)),
        ),
    );
}

/// The type of an operation argument carried beside its pending cleanups.
#[must_use]
pub fn pending() -> CoreType {
    source(Type::Con(Sym::from(PENDING), Vec::new()))
}

/// Declare the pending carrier, for a program whose operations carry one.
pub fn insert_pending(env: &mut VerifyEnv) {
    env.insert_constructor(
        Sym::from(PEND),
        ConstructorSig::new(Vec::new(), PEND_TAG, vec![word(), word()], pending()),
    );
}

/// An operation argument beside the queue word of the cleanups it left pending,
/// as the one word an operation cell carries.
#[must_use]
pub fn pend(argument: TypedValue, cleanups: TypedValue) -> TypedValue {
    lowered_repr(
        ctor(
            PEND,
            PEND_TAG,
            Vec::new(),
            vec![argument, cleanups],
            pending(),
        ),
        word(),
    )
}

#[must_use]
pub fn pend_pattern(argument: TypedBinder, cleanups: TypedBinder) -> TypedPattern {
    ctor_pattern(PEND, Vec::new(), vec![argument, cleanups])
}

#[must_use]
pub fn binder(name: &str, ty: CoreType) -> TypedBinder {
    TypedBinder::new(Sym::from(name), ty)
}

#[must_use]
pub fn var(name: &str, ty: CoreType) -> TypedValue {
    TypedValue::new(
        ty,
        TypedValueKind::Var {
            name: Sym::from(name),
            instantiation: Vec::new(),
        },
    )
}

pub(super) const fn int(value: i64) -> TypedValue {
    TypedValue::new(source(Type::Int), TypedValueKind::Int(value))
}

#[must_use]
pub fn lowered_repr(value: TypedValue, ty: CoreType) -> TypedValue {
    TypedValue::new(
        ty,
        TypedValueKind::LoweredRepr {
            value: Box::new(value),
            proof: LoweredReprProof(LoweredReprKind::General),
        },
    )
}

/// Retype one runtime word without changing its erased representation.
///
/// The two conversion checks are the verifier's canonical ABI rule. Keeping
/// them here makes a failed conversion an ordinary lowering decline rather
/// than constructing a node that can only fail independent verification.
#[must_use]
pub fn try_word_bridge(value: TypedValue, expected: CoreType) -> Option<TypedValue> {
    if value.ty() == &expected {
        return Some(value);
    }
    let word = word();
    let packed = if value.ty() == &word {
        value
    } else {
        if !lowered_representation_conversion(value.ty(), &word) {
            return None;
        }
        lowered_repr(value, word.clone())
    };
    if expected == word {
        return Some(packed);
    }
    if !lowered_representation_conversion(&word, &expected) {
        return None;
    }
    Some(lowered_repr(packed, expected))
}

/// Read a cell at a wider row, when its own row is closed and included.
#[must_use]
pub fn try_widen_cell(value: TypedValue, row: EffRow) -> Option<TypedValue> {
    let expected = eff(row);
    if value.ty() == &expected {
        return Some(value);
    }
    lowered_representation_conversion(value.ty(), &expected).then(|| lowered_repr(value, expected))
}

#[must_use]
pub fn pack_queue_word(value: TypedValue) -> Option<TypedValue> {
    if !matches!(value.ty(), CoreType::Lowered(LoweredType::Queue(_))) {
        return None;
    }
    Some(TypedValue::new(
        word(),
        TypedValueKind::LoweredRepr {
            value: Box::new(value),
            proof: LoweredReprProof(LoweredReprKind::QueuePack),
        },
    ))
}

#[must_use]
pub fn unpack_queue_word(value: TypedValue, row: EffRow) -> Option<TypedValue> {
    if value.ty() != &word() {
        return None;
    }
    Some(TypedValue::new(
        queue(row),
        TypedValueKind::LoweredRepr {
            value: Box::new(value),
            proof: LoweredReprProof(LoweredReprKind::QueueUnpack),
        },
    ))
}

#[must_use]
pub fn empty_queue(row: EffRow) -> TypedValue {
    lowered_repr(
        TypedValue::new(source(Type::Unit), TypedValueKind::Unit),
        queue(row),
    )
}

fn ctor(
    name: &str,
    tag: usize,
    instantiation: Vec<CoreInstantiation>,
    fields: Vec<TypedValue>,
    ty: CoreType,
) -> TypedValue {
    TypedValue::new(
        ty,
        TypedValueKind::Ctor {
            name: Sym::from(name),
            tag,
            instantiation,
            fields,
        },
    )
}

#[must_use]
pub fn epure(value: TypedValue, row: EffRow) -> TypedComp {
    let result = eff(row.clone());
    TypedComp::new(
        pure(result.clone()),
        TypedCompKind::Return(ctor(
            EPURE,
            PURE_TAG,
            row_instantiation(row),
            vec![value],
            result,
        )),
    )
}

/// The temporary cell is fresh and occurs only as the first argument
/// to ebind. A suspending head queues the continuation for later.
pub(super) fn ebind_then(
    head: TypedComp,
    name: Sym,
    parameter: TypedBinder,
    tail: TypedComp,
    row: EffRow,
) -> TypedComp {
    let result = TypedBinder::new(name, eff(row.clone()));
    let lambda = lam(vec![parameter], tail);
    let continuation = TypedValue::new(
        CoreType::Thunk(Box::new(lambda.sig().clone())),
        TypedValueKind::Thunk(Box::new(lambda)),
    );
    let sig = CompSig::new(result.ty().clone(), row.clone());
    let call = TypedComp::new(
        sig.clone(),
        TypedCompKind::Call {
            callee: Sym::from(EBIND),
            instantiation: row_instantiation(row),
            args: vec![binder_var(&result), continuation],
        },
    );
    TypedComp::new(
        sig,
        TypedCompKind::Bind(Box::new(head), result, Box::new(call)),
    )
}

/// Contract only after threading has fixed the calling conventions of
/// captured thunks, and before the trampoline computes the tail-call graph.
pub(super) struct PureBinds;

impl Rewrite for PureBinds {
    type Ctx = ();

    fn after_comp(&mut self, _: &TypedComp, mut comp: TypedComp, (): &()) -> TypedComp {
        if let TypedCompKind::Bind(head, cell, rest) = &mut comp.kind {
            contract_pure_bind(head, cell, rest);
        }
        comp
    }
}

/// ebind(EPure(x), k) enters k immediately. Keep its word binder and
/// body together to preserve carrier conversions and shadowing.
fn contract_pure_bind(head: &mut TypedComp, cell: &mut TypedBinder, rest: &mut TypedComp) {
    let TypedCompKind::Call { callee, args, .. } = &mut rest.kind else {
        return;
    };
    if callee.as_str() != EBIND {
        return;
    }
    let [input, continuation] = args.as_mut_slice() else {
        return;
    };
    if !matches!(input.kind(), TypedValueKind::Var { name, .. } if *name == cell.name()) {
        return;
    }
    let TypedValueKind::Thunk(lambda) = &mut continuation.kind else {
        return;
    };
    let TypedCompKind::Lam(params, body) = &mut lambda.kind else {
        return;
    };
    let [parameter] = params.as_slice() else {
        return;
    };
    if expose_pure_word(head) {
        *cell = parameter.clone();
        *rest = std::mem::replace(body.as_mut(), TypedComp::unit());
    }
}

/// Follow only answer positions, preserving any effects in bind prefixes.
/// Collect edits before applying them. One potentially suspended arm needs
/// the original continuation and cell signatures throughout the choice.
fn expose_pure_word(head: &mut TypedComp) -> bool {
    let mut pending = vec![head];
    let mut results = Vec::new();
    let mut answers = Vec::new();
    while let Some(node) = pending.pop() {
        results.push(&mut node.sig.result);
        match &mut node.kind {
            TypedCompKind::Bind(_, _, tail) => pending.push(tail),
            TypedCompKind::If(_, yes, no) => pending.extend([yes.as_mut(), no.as_mut()]),
            TypedCompKind::Case(_, arms) if !arms.is_empty() => {
                pending.extend(arms.iter_mut().map(|(_, arm)| arm));
            }
            TypedCompKind::Return(value) => {
                if !matches!(value.kind(), TypedValueKind::Ctor { name, tag: PURE_TAG, fields, .. }
                    if name.as_str() == EPURE && fields.len() == 1)
                {
                    return false;
                }
                answers.push(value);
            }
            _ => return false,
        }
    }
    for result in results {
        *result = word();
    }
    for value in answers {
        let TypedValueKind::Ctor { fields, .. } = &mut value.kind else {
            unreachable!()
        };
        *value = fields.pop().expect("one EPure payload");
    }
    true
}

#[must_use]
pub fn eop(
    id: TypedValue,
    skip: TypedValue,
    arg: TypedValue,
    q: TypedValue,
    row: EffRow,
) -> TypedComp {
    let result = eff(row.clone());
    TypedComp::new(
        pure(result.clone()),
        TypedCompKind::Return(ctor(
            EOP,
            OP_TAG,
            row_instantiation(row),
            vec![id, skip, arg, q],
            result,
        )),
    )
}

#[must_use]
pub fn eresume(queue: TypedValue, value: TypedValue, row: EffRow) -> TypedComp {
    let result = eff(row.clone());
    TypedComp::new(
        pure(result.clone()),
        TypedCompKind::Return(ctor(
            ERESUME,
            RESUME_TAG,
            row_instantiation(row),
            vec![queue, value],
            result,
        )),
    )
}

#[must_use]
pub fn qapply(queue: TypedValue, value: TypedValue, row: EffRow) -> TypedComp {
    TypedComp::new(
        CompSig::new(eff(row.clone()), row.clone()),
        TypedCompKind::Call {
            callee: Sym::from(QAPPLY),
            instantiation: row_instantiation(row),
            args: vec![queue, value],
        },
    )
}

fn force(value: TypedValue) -> TypedComp {
    let CoreType::Thunk(signature) = value.ty() else {
        unreachable!("ABI fixture only forces typed thunks")
    };
    TypedComp::new((**signature).clone(), TypedCompKind::Force(value))
}

fn apply(callee: TypedComp, args: Vec<TypedValue>, result: CoreType, row: EffRow) -> TypedComp {
    TypedComp::new(
        CompSig::new(result, row),
        TypedCompKind::App {
            callee: Box::new(callee),
            instantiation: Vec::new(),
            args,
        },
    )
}

fn ctor_pattern(
    name: &str,
    instantiation: Vec<CoreInstantiation>,
    fields: Vec<TypedBinder>,
) -> TypedPattern {
    TypedPattern::Ctor {
        name: Sym::from(name),
        instantiation,
        fields: fields.into_iter().map(Some).collect(),
    }
}

#[must_use]
pub fn epure_pattern(row: EffRow, value: TypedBinder) -> TypedPattern {
    ctor_pattern(EPURE, row_instantiation(row), vec![value])
}

#[must_use]
pub fn eop_pattern(
    row: EffRow,
    id: TypedBinder,
    skip: TypedBinder,
    argument: TypedBinder,
    continuation: TypedBinder,
) -> TypedPattern {
    ctor_pattern(
        EOP,
        row_instantiation(row),
        vec![id, skip, argument, continuation],
    )
}

#[must_use]
pub fn eresume_pattern(row: EffRow, queue: TypedBinder, value: TypedBinder) -> TypedPattern {
    ctor_pattern(ERESUME, row_instantiation(row), vec![queue, value])
}

#[must_use]
pub fn ebind_fn() -> TypedCoreFn {
    let row = abi_row();
    let residual = EffRow::Var(row);
    let r = binder(names::RET, eff(residual.clone()));
    let f = binder(names::EBIND_FN, kont(residual.clone()));

    let x = binder(names::COMPOSE, word());
    let pure_arm = (
        ctor_pattern(EPURE, row_instantiation(residual.clone()), vec![x]),
        apply(
            force(var(names::EBIND_FN, f.ty().clone())),
            vec![var(names::COMPOSE, word())],
            eff(residual.clone()),
            residual.clone(),
        ),
    );

    let id = binder(names::OP_ID, source(Type::Int));
    let skip = binder(names::OP_SKIP, source(Type::Int));
    let arg = binder(names::OP_ARG, word());
    let q = binder(names::CONT, queue(residual.clone()));
    let q2 = binder(names::RESUME_KONT, queue(residual.clone()));
    let snoc = TypedComp::new(
        pure(queue(residual.clone())),
        TypedCompKind::StrBuiltin {
            op: Builtin::TaqSnoc,
            instantiation: row_instantiation(residual.clone()),
            args: vec![
                var(names::CONT, queue(residual.clone())),
                var(names::EBIND_FN, f.ty().clone()),
            ],
        },
    );
    let rebuilt = eop(
        var(names::OP_ID, source(Type::Int)),
        var(names::OP_SKIP, source(Type::Int)),
        var(names::OP_ARG, word()),
        var(names::RESUME_KONT, queue(residual.clone())),
        residual.clone(),
    );
    let op_arm = (
        ctor_pattern(
            EOP,
            row_instantiation(residual.clone()),
            vec![id, skip, arg, q],
        ),
        TypedComp::new(
            pure(eff(residual.clone())),
            TypedCompKind::Bind(Box::new(snoc), q2, Box::new(rebuilt)),
        ),
    );

    let body = TypedComp::new(
        CompSig::new(eff(residual.clone()), residual.clone()),
        TypedCompKind::Case(
            var(names::RET, eff(residual.clone())),
            vec![pure_arm, op_arm],
        ),
    );
    TypedCoreFn::new(
        Sym::from(EBIND),
        vec![r, f.clone()],
        body,
        CoreFnSig::new(
            vec![CoreQuantifier::Row(row)],
            vec![eff(residual.clone()), f.ty().clone()],
            CompSig::new(eff(residual.clone()), residual),
        ),
        0,
    )
}

/// Apply the first queue entry and bind its answer and the untouched tail.
/// An ordinary continuation appends the tail to a suspended operation. A
/// cleanup driver must also preserve that tail if the operation is dropped.
pub(super) fn queue_step(
    residual: &EffRow,
    pending: TypedValue,
    answer: TypedValue,
    applied: TypedBinder,
    rest: TypedBinder,
    next: TypedComp,
) -> TypedComp {
    let view = binder(names::ERR, queue_view(residual.clone()));

    let nil_arm = (
        ctor_pattern(TQNIL, row_instantiation(residual.clone()), Vec::new()),
        epure(answer.clone(), residual.clone()),
    );

    let g = binder(names::CONT, kont(residual.clone()));
    let run_head = apply(
        force(var(names::CONT, g.ty().clone())),
        vec![answer],
        eff(residual.clone()),
        residual.clone(),
    );
    let cons_arm = (
        ctor_pattern(TQCONS, row_instantiation(residual.clone()), vec![g, rest]),
        TypedComp::new(
            CompSig::new(eff(residual.clone()), residual.clone()),
            TypedCompKind::Bind(Box::new(run_head), applied, Box::new(next)),
        ),
    );

    let uncons = TypedComp::new(
        pure(queue_view(residual.clone())),
        TypedCompKind::StrBuiltin {
            op: Builtin::TaqUncons,
            instantiation: row_instantiation(residual.clone()),
            args: vec![pending],
        },
    );
    let cases = TypedComp::new(
        CompSig::new(eff(residual.clone()), residual.clone()),
        TypedCompKind::Case(
            var(names::ERR, queue_view(residual.clone())),
            vec![nil_arm, cons_arm],
        ),
    );
    TypedComp::new(
        CompSig::new(eff(residual.clone()), residual.clone()),
        TypedCompKind::Bind(Box::new(uncons), view, Box::new(cases)),
    )
}

#[must_use]
pub fn qapply_fn() -> TypedCoreFn {
    let row = abi_row();
    let residual = EffRow::Var(row);
    let q = binder(names::EBIND_FN, queue(residual.clone()));
    let v = binder(names::RET, word());
    let rest = binder(names::RESUME_KONT, queue(residual.clone()));
    let applied = binder(names::STATE, eff(residual.clone()));
    let w = binder(names::COMPOSE, word());
    let pure_applied = (
        ctor_pattern(EPURE, row_instantiation(residual.clone()), vec![w]),
        TypedComp::new(
            CompSig::new(eff(residual.clone()), residual.clone()),
            TypedCompKind::Call {
                callee: Sym::from(QAPPLY),
                instantiation: row_instantiation(residual.clone()),
                args: vec![
                    var(names::RESUME_KONT, queue(residual.clone())),
                    var(names::COMPOSE, word()),
                ],
            },
        ),
    );

    let id = binder(names::OP_ID, source(Type::Int));
    let skip = binder(names::OP_SKIP, source(Type::Int));
    let arg = binder(names::OP_ARG, word());
    let q2 = binder(names::FWD_SKIP, queue(residual.clone()));
    let joined = binder(names::RESUME_VAL, queue(residual.clone()));
    let concat = TypedComp::new(
        pure(queue(residual.clone())),
        TypedCompKind::StrBuiltin {
            op: Builtin::TaqConcat,
            instantiation: row_instantiation(residual.clone()),
            args: vec![
                var(names::FWD_SKIP, queue(residual.clone())),
                var(names::RESUME_KONT, queue(residual.clone())),
            ],
        },
    );
    let forwarded = eop(
        var(names::OP_ID, source(Type::Int)),
        var(names::OP_SKIP, source(Type::Int)),
        var(names::OP_ARG, word()),
        var(names::RESUME_VAL, queue(residual.clone())),
        residual.clone(),
    );
    let op_applied = (
        ctor_pattern(
            EOP,
            row_instantiation(residual.clone()),
            vec![id, skip, arg, q2],
        ),
        TypedComp::new(
            pure(eff(residual.clone())),
            TypedCompKind::Bind(Box::new(concat), joined, Box::new(forwarded)),
        ),
    );

    let applied_case = TypedComp::new(
        CompSig::new(eff(residual.clone()), residual.clone()),
        TypedCompKind::Case(
            var(names::STATE, eff(residual.clone())),
            vec![pure_applied, op_applied],
        ),
    );
    let body = queue_step(
        &residual,
        var(names::EBIND_FN, q.ty().clone()),
        var(names::RET, word()),
        applied,
        rest,
        applied_case,
    );
    TypedCoreFn::new(
        Sym::from(QAPPLY),
        vec![q, v],
        body,
        CoreFnSig::new(
            vec![CoreQuantifier::Row(row)],
            vec![queue(residual.clone()), word()],
            CompSig::new(eff(residual.clone()), residual),
        ),
        0,
    )
}

/// The instantiation that binds each quantifier to itself: a driver is
/// quantified exactly as the function it is minted inside, and is called from
/// there.
pub(super) fn identity_instantiation(quantifiers: &[CoreQuantifier]) -> Vec<CoreInstantiation> {
    quantifiers
        .iter()
        .map(|q| match q {
            CoreQuantifier::Type(name) => CoreInstantiation::Type(Type::Var(*name)),
            CoreQuantifier::Row(name) => CoreInstantiation::Row(EffRow::Var(*name)),
        })
        .collect()
}

pub(super) fn lam(params: Vec<TypedBinder>, body: TypedComp) -> TypedComp {
    let signature = CoreFnSig::new(
        Vec::new(),
        params.iter().map(|param| param.ty().clone()).collect(),
        body.sig().clone(),
    );
    TypedComp::new(
        CompSig::new(CoreType::Function(Box::new(signature)), EffRow::Empty),
        TypedCompKind::Lam(params, Box::new(body)),
    )
}

pub(super) fn operation_argument(
    argument: TypedValue,
    cleanups: bool,
    row: &EffRow,
) -> Option<TypedValue> {
    if cleanups {
        Some(pend(argument, pack_queue_word(empty_queue(row.clone()))?))
    } else {
        Some(argument)
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::{verify, EffectLowered, Elaborated, UncheckedTypedCore};
    use super::*;
    use crate::core::typed::violation::Violation;
    use crate::core::IoOp;

    fn thunk(body: TypedComp, parameter: TypedBinder) -> TypedValue {
        let signature =
            CoreFnSig::new(Vec::new(), vec![parameter.ty().clone()], body.sig().clone());
        let lambda = TypedComp::new(
            pure(CoreType::Function(Box::new(signature))),
            TypedCompKind::Lam(vec![parameter], Box::new(body)),
        );
        TypedValue::new(
            CoreType::Thunk(Box::new(lambda.sig().clone())),
            TypedValueKind::Thunk(Box::new(lambda)),
        )
    }

    fn heterogeneous_fixture() -> TypedCoreFn {
        // Operation 0 takes Int and resumes with Bool. Its continuation performs
        // operation 1 with that Bool; operation 1 resumes with String.
        let op2_result = binder("op2_result@", word());
        let string_result = lowered_repr(var("op2_result@", word()), source(Type::Str));
        let k2 = thunk(
            epure(lowered_repr(string_result, word()), EffRow::Empty),
            op2_result,
        );

        let op1_result = binder("op1_result@", word());
        let bool_result = lowered_repr(var("op1_result@", word()), source(Type::Bool));
        let q2 = binder("hetero_q2@", queue(EffRow::Empty));
        let snoc_k2 = TypedComp::new(
            pure(queue(EffRow::Empty)),
            TypedCompKind::StrBuiltin {
                op: Builtin::TaqSnoc,
                instantiation: row_instantiation(EffRow::Empty),
                args: vec![empty_queue(EffRow::Empty), k2],
            },
        );
        let op2 = eop(
            int(1),
            int(0),
            lowered_repr(bool_result, word()),
            var("hetero_q2@", queue(EffRow::Empty)),
            EffRow::Empty,
        );
        let k1_body = TypedComp::new(
            pure(eff(EffRow::Empty)),
            TypedCompKind::Bind(Box::new(snoc_k2), q2, Box::new(op2)),
        );
        let k1 = thunk(k1_body, op1_result);

        let q1 = binder("hetero_q1@", queue(EffRow::Empty));
        let snoc_k1 = TypedComp::new(
            pure(queue(EffRow::Empty)),
            TypedCompKind::StrBuiltin {
                op: Builtin::TaqSnoc,
                instantiation: row_instantiation(EffRow::Empty),
                args: vec![empty_queue(EffRow::Empty), k1],
            },
        );
        let op1 = eop(
            int(0),
            int(0),
            lowered_repr(int(41), word()),
            var("hetero_q1@", queue(EffRow::Empty)),
            EffRow::Empty,
        );
        let body = TypedComp::new(
            pure(eff(EffRow::Empty)),
            TypedCompKind::Bind(Box::new(snoc_k1), q1, Box::new(op1)),
        );
        TypedCoreFn::new(
            Sym::from("main"),
            Vec::new(),
            body,
            CoreFnSig::new(Vec::new(), Vec::new(), pure(eff(EffRow::Empty))),
            0,
        )
    }

    fn io_bounce_thunk(io_row: &EffRow) -> TypedValue {
        let io_binder = binder("io_result@", source(Type::Unit));
        let print = TypedComp::new(
            CompSig::new(source(Type::Unit), io_row.clone()),
            TypedCompKind::Io(IoOp::PrintNl, Vec::new()),
        );
        let after_print = epure(
            lowered_repr(
                TypedValue::new(source(Type::Unit), TypedValueKind::Unit),
                word(),
            ),
            io_row.clone(),
        );
        let bounce_body = TypedComp::new(
            CompSig::new(eff(io_row.clone()), io_row.clone()),
            TypedCompKind::Bind(Box::new(print), io_binder, Box::new(after_print)),
        );
        let bounce_signature = CoreFnSig::new(Vec::new(), Vec::new(), bounce_body.sig().clone());
        let bounce_lambda = TypedComp::new(
            pure(CoreType::Function(Box::new(bounce_signature))),
            TypedCompKind::Lam(Vec::new(), Box::new(bounce_body)),
        );
        TypedValue::new(
            CoreType::Thunk(Box::new(bounce_lambda.sig().clone())),
            TypedValueKind::Thunk(Box::new(bounce_lambda)),
        )
    }

    fn remaining_constructor_fixtures() -> Vec<TypedCoreFn> {
        let resumed = TypedComp::new(
            pure(eff(EffRow::Empty)),
            TypedCompKind::Return(ctor(
                ERESUME,
                RESUME_TAG,
                row_instantiation(EffRow::Empty),
                vec![empty_queue(EffRow::Empty), lowered_repr(int(7), word())],
                eff(EffRow::Empty),
            )),
        );
        let resume_fn = TypedCoreFn::new(
            Sym::from("resume_fixture@"),
            Vec::new(),
            resumed,
            CoreFnSig::new(Vec::new(), Vec::new(), pure(eff(EffRow::Empty))),
            0,
        );

        let io_row = EffRow::singleton(names::IO_EFFECT);
        let bounced = TypedComp::new(
            pure(eff(io_row.clone())),
            TypedCompKind::Return(ctor(
                EBOUNCE,
                BOUNCE_TAG,
                row_instantiation(io_row.clone()),
                vec![io_bounce_thunk(&io_row)],
                eff(io_row.clone()),
            )),
        );
        let bounce_fn = TypedCoreFn::new(
            Sym::from("bounce_fixture@"),
            Vec::new(),
            bounced,
            CoreFnSig::new(Vec::new(), Vec::new(), pure(eff(io_row))),
            0,
        );

        vec![resume_fn, bounce_fn]
    }

    fn row_confusion_fixture() -> TypedCoreFn {
        let io_row = EffRow::singleton(names::IO_EFFECT);
        let result = binder("confused_result@", word());
        let io_binder = binder("confused_io@", source(Type::Unit));
        let print = TypedComp::new(
            CompSig::new(source(Type::Unit), io_row.clone()),
            TypedCompKind::Io(IoOp::PrintNl, Vec::new()),
        );
        let after_print = epure(var("confused_result@", word()), io_row.clone());
        let kont_body = TypedComp::new(
            CompSig::new(eff(io_row.clone()), io_row.clone()),
            TypedCompKind::Bind(Box::new(print), io_binder, Box::new(after_print)),
        );
        let effectful = thunk(kont_body, result);

        let q = binder("confused_queue@", queue(io_row.clone()));
        let snoc = TypedComp::new(
            pure(queue(io_row.clone())),
            TypedCompKind::StrBuiltin {
                op: Builtin::TaqSnoc,
                instantiation: row_instantiation(io_row.clone()),
                args: vec![empty_queue(io_row.clone()), effectful],
            },
        );
        let wrongly_pure_apply = TypedComp::new(
            pure(eff(EffRow::Empty)),
            TypedCompKind::Call {
                callee: Sym::from(QAPPLY),
                instantiation: row_instantiation(EffRow::Empty),
                args: vec![
                    var("confused_queue@", queue(io_row)),
                    lowered_repr(int(1), word()),
                ],
            },
        );
        let body = TypedComp::new(
            pure(eff(EffRow::Empty)),
            TypedCompKind::Bind(Box::new(snoc), q, Box::new(wrongly_pure_apply)),
        );
        TypedCoreFn::new(
            Sym::from("row_confusion@"),
            Vec::new(),
            body,
            CoreFnSig::new(Vec::new(), Vec::new(), pure(eff(EffRow::Empty))),
            0,
        )
    }

    fn singleton<P>(body: TypedComp) -> UncheckedTypedCore<P> {
        let signature = body.sig().clone();
        UncheckedTypedCore::new(vec![TypedCoreFn::new(
            Sym::from("main"),
            Vec::new(),
            body,
            CoreFnSig::new(Vec::new(), Vec::new(), signature),
            0,
        )])
    }

    #[test]
    fn runtime_templates_verify_under_the_phase_private_abi() {
        let mut env = VerifyEnv::new();
        insert(&mut env);
        let core = UncheckedTypedCore::<EffectLowered>::new(vec![ebind_fn(), qapply_fn()]);
        assert!(verify(core, &env).is_ok());
    }

    #[test]
    fn runtime_templates_erase_to_the_canonical_abi_names() {
        let mut env = VerifyEnv::new();
        insert(&mut env);
        let core = verify(
            UncheckedTypedCore::<EffectLowered>::new(vec![ebind_fn(), qapply_fn()]),
            &env,
        )
        .expect("runtime templates verify");
        let erased = core.erase();
        assert_eq!(
            erased
                .fns
                .iter()
                .map(|function| function.name.as_str())
                .collect::<Vec<_>>(),
            vec![EBIND, QAPPLY]
        );
        crate::core::residual_effects(&erased).expect("runtime templates contain no raw effects");
    }

    #[test]
    fn late_simplification_sees_through_lowered_evidence_exactly() {
        let x = binder("lowered_copy@", word());
        let packed = lowered_repr(int(7), word());
        let head = TypedComp::new(pure(word()), TypedCompKind::Return(packed));
        let tail = TypedComp::new(
            pure(word()),
            TypedCompKind::Return(var("lowered_copy@", word())),
        );
        let body = TypedComp::new(
            pure(word()),
            TypedCompKind::Bind(Box::new(head), x, Box::new(tail)),
        );
        let mut env = VerifyEnv::new();
        insert(&mut env);
        let typed = singleton::<EffectLowered>(body);
        let (actual, stats) = super::super::super::simplify::simplify(typed).expect("simplifies");
        let actual = verify(actual, &env).expect("simplified runtime fixture verifies");
        assert_eq!(stats.ticks(), 2);
        assert_eq!(
            actual.erase().fns[0].body,
            crate::core::cbpv::Comp::Return(crate::core::cbpv::Value::Int(7))
        );
    }

    #[test]
    fn heterogeneous_two_operation_chain_verifies() {
        let mut env = VerifyEnv::new();
        insert(&mut env);
        let core = UncheckedTypedCore::<EffectLowered>::new(vec![
            ebind_fn(),
            qapply_fn(),
            heterogeneous_fixture(),
        ]);
        assert!(verify(core, &env).is_ok());
    }

    #[test]
    fn resume_and_effectful_bounce_signatures_verify() {
        let mut env = VerifyEnv::new();
        insert(&mut env);
        let core = UncheckedTypedCore::<EffectLowered>::new(remaining_constructor_fixtures());
        assert!(verify(core, &env).is_ok());
    }

    #[test]
    fn a_resume_cannot_swap_its_queue_and_answer() {
        let mut env = VerifyEnv::new();
        insert(&mut env);
        let payload = lowered_repr(int(0), word());
        let queue = empty_queue(EffRow::Empty);
        let swapped = eresume(payload, queue, EffRow::Empty);
        assert!(verify(singleton::<EffectLowered>(swapped), &env).is_err());
    }

    #[test]
    fn a_queued_continuation_must_accept_the_answer_word() {
        let mut env = VerifyEnv::new();
        insert(&mut env);
        let enqueue = |parameter| {
            let body = epure(lowered_repr(int(0), word()), EffRow::Empty);
            let continuation = thunk(body, binder("answer@", parameter));
            singleton::<EffectLowered>(TypedComp::new(
                pure(queue(EffRow::Empty)),
                TypedCompKind::StrBuiltin {
                    op: Builtin::TaqSnoc,
                    instantiation: row_instantiation(EffRow::Empty),
                    args: vec![empty_queue(EffRow::Empty), continuation],
                },
            ))
        };
        assert!(verify(enqueue(word()), &env).is_ok());
        assert!(verify(enqueue(queue(EffRow::Empty)), &env).is_err());
    }

    #[test]
    fn queue_ambient_row_cannot_be_forged_at_apply() {
        let mut env = VerifyEnv::new();
        insert(&mut env);
        let core =
            UncheckedTypedCore::<EffectLowered>::new(vec![qapply_fn(), row_confusion_fixture()]);
        assert!(
            verify(core, &env).is_err(),
            "an IO-bearing queue must not typecheck at qApply<Empty>"
        );
    }

    #[test]
    fn bounce_ambient_row_cannot_hide_direct_io() {
        let mut env = VerifyEnv::new();
        insert(&mut env);
        let io_row = EffRow::singleton(names::IO_EFFECT);
        let wrongly_pure = TypedComp::new(
            pure(eff(EffRow::Empty)),
            TypedCompKind::Return(ctor(
                EBOUNCE,
                BOUNCE_TAG,
                row_instantiation(EffRow::Empty),
                vec![io_bounce_thunk(&io_row)],
                eff(EffRow::Empty),
            )),
        );
        assert!(
            verify(singleton::<EffectLowered>(wrongly_pure), &env).is_err(),
            "an IO-bearing bounce must not typecheck as Eff(Empty)"
        );
    }

    #[test]
    fn lowered_representation_is_rejected_before_effect_lowering() {
        let body = TypedComp::new(
            pure(word()),
            TypedCompKind::Return(lowered_repr(int(1), word())),
        );
        let errors = verify(singleton::<Elaborated>(body), &VerifyEnv::new()).unwrap_err();
        assert!(errors
            .iter()
            .any(|error| matches!(error.kind(), Violation::LoweredAbiIllegal { .. })));
    }

    #[test]
    fn lowered_representation_rejects_unlisted_conversion() {
        let body = TypedComp::new(
            pure(eff(EffRow::Empty)),
            TypedCompKind::Return(lowered_repr(
                TypedValue::new(source(Type::Unit), TypedValueKind::Unit),
                eff(EffRow::Empty),
            )),
        );
        let errors = verify(singleton::<EffectLowered>(body), &VerifyEnv::new()).unwrap_err();
        assert!(errors
            .iter()
            .any(|error| matches!(error.kind(), Violation::ReprConversionIllegal { .. })));
    }

    #[test]
    fn lowered_representation_rejects_unboxed_products() {
        let product_ty = source(Type::UnboxedTuple(vec![Type::Int, Type::Int]));
        let product = TypedValue::new(
            product_ty,
            TypedValueKind::UnboxedTuple(vec![int(1), int(2)]),
        );
        let body = TypedComp::new(
            pure(word()),
            TypedCompKind::Return(lowered_repr(product, word())),
        );
        let errors = verify(singleton::<EffectLowered>(body), &VerifyEnv::new()).unwrap_err();
        assert!(errors
            .iter()
            .any(|error| matches!(error.kind(), Violation::ReprConversionIllegal { .. })));
    }

    #[test]
    fn lowered_representation_cannot_discard_a_queue() {
        let queue_ty = queue(EffRow::Empty);
        let q = binder("queue_to_discard@", queue_ty.clone());
        let body = TypedComp::new(
            pure(source(Type::Unit)),
            TypedCompKind::Return(lowered_repr(
                var("queue_to_discard@", queue_ty.clone()),
                source(Type::Unit),
            )),
        );
        let core = UncheckedTypedCore::<EffectLowered>::new(vec![TypedCoreFn::new(
            Sym::from("main"),
            vec![q],
            body,
            CoreFnSig::new(Vec::new(), vec![queue_ty], pure(source(Type::Unit))),
            0,
        )]);
        let errors = verify(core, &VerifyEnv::new()).unwrap_err();
        assert!(errors
            .iter()
            .any(|error| matches!(error.kind(), Violation::ReprConversionIllegal { .. })));
    }

    #[test]
    fn queue_word_roundtrip_requires_the_sealed_queue_evidence() {
        let queue_ty = queue(EffRow::Empty);
        let parameter = binder("queue_word@", queue_ty.clone());
        let generic_pack = lowered_repr(var("queue_word@", queue_ty.clone()), word());
        let generic_body = TypedComp::new(pure(word()), TypedCompKind::Return(generic_pack));
        let generic = UncheckedTypedCore::<EffectLowered>::new(vec![TypedCoreFn::new(
            Sym::from("generic_queue_pack@"),
            vec![parameter.clone()],
            generic_body,
            CoreFnSig::new(Vec::new(), vec![queue_ty.clone()], pure(word())),
            0,
        )]);
        assert!(
            verify(generic, &VerifyEnv::new()).is_err(),
            "the general source-word evidence must not pack a runtime queue"
        );

        let packed = pack_queue_word(var("queue_word@", queue_ty.clone())).expect("queue packs");
        let restored = unpack_queue_word(packed, EffRow::Empty).expect("queue unpacks");
        let body = TypedComp::new(pure(queue_ty.clone()), TypedCompKind::Return(restored));
        let typed = UncheckedTypedCore::<EffectLowered>::new(vec![TypedCoreFn::new(
            Sym::from("queue_roundtrip@"),
            vec![parameter],
            body,
            CoreFnSig::new(Vec::new(), vec![queue_ty], pure(queue(EffRow::Empty))),
            0,
        )]);
        let typed = verify(typed, &VerifyEnv::new()).expect("sealed queue roundtrip verifies");
        assert!(matches!(
            typed.erase().fns[0].body,
            crate::core::cbpv::Comp::Return(crate::core::cbpv::Value::Var(name))
                if name.as_str() == "queue_word@"
        ));
    }

    #[test]
    fn lowered_representation_never_packs_reuse_tokens() {
        let token_ty = CoreType::ReuseToken(Box::new(source(Type::Int)));
        let token = binder("token@", token_ty.clone());
        let body = TypedComp::new(
            pure(word()),
            TypedCompKind::Return(lowered_repr(var("token@", token_ty.clone()), word())),
        );
        let core = UncheckedTypedCore::<EffectLowered>::new(vec![TypedCoreFn::new(
            Sym::from("main"),
            vec![token],
            body,
            CoreFnSig::new(Vec::new(), vec![token_ty], pure(word())),
            0,
        )]);
        let errors = verify(core, &VerifyEnv::new()).unwrap_err();
        assert!(errors
            .iter()
            .any(|error| matches!(error.kind(), Violation::ReprConversionIllegal { .. })));
    }

    #[test]
    fn word_bridge_is_checked_and_erases_to_the_original_value() {
        let actual = CoreType::Function(Box::new(CoreFnSig::new(
            Vec::new(),
            vec![source(Type::Int)],
            pure(source(Type::Int)),
        )));
        let expected = CoreType::Function(Box::new(CoreFnSig::new(
            Vec::new(),
            vec![source(Type::Bool)],
            pure(source(Type::Bool)),
        )));
        let parameter = binder("bridge_source@", actual.clone());
        let bridge = try_word_bridge(var("bridge_source@", actual.clone()), expected.clone())
            .expect("both function witnesses have one runtime-word representation");
        let body = TypedComp::new(pure(expected.clone()), TypedCompKind::Return(bridge));
        let core = UncheckedTypedCore::<EffectLowered>::new(vec![TypedCoreFn::new(
            Sym::from("main"),
            vec![parameter],
            body,
            CoreFnSig::new(Vec::new(), vec![actual], pure(expected)),
            0,
        )]);

        let core = verify(core, &VerifyEnv::new()).expect("word bridge verifies");
        assert_eq!(
            core.erase().fns[0].body,
            crate::core::cbpv::Comp::Return(crate::core::cbpv::Value::Var(Sym::from(
                "bridge_source@"
            )))
        );

        let product_ty = source(Type::UnboxedTuple(vec![Type::Int, Type::Int]));
        let product = TypedValue::new(
            product_ty,
            TypedValueKind::UnboxedTuple(vec![int(1), int(2)]),
        );
        assert!(try_word_bridge(product, source(Type::Str)).is_none());
    }
}
