//! Exit drivers shared by both producers of reified cells. The source
//! computation and cleanup have already been lowered at the same row.

mod mask;

use std::slice;

use prism_common::fresh::Fresh;
use prism_common::sym::Sym;
use prism_syntax::names;

use super::super::{
    CompSig, CoreFnSig, CoreQuantifier, CoreType, TypedBinder, TypedComp, TypedCompKind,
    TypedCoreFn, TypedValue, TypedValueKind,
};
use super::{abi, binder_var, union_effects};
use crate::core::builtins::Builtin;
use crate::core::effect_abi::{FreeMonadDriver, EBIND};
use crate::types::ty::EffRow;
use crate::types::Type;

/// Separate the cleanup from the computation it surrounds. A return
/// clause belongs inside the bracket even when there are no operations.
pub(super) fn split_bracket(comp: &TypedComp) -> Option<(TypedComp, &TypedComp)> {
    let TypedCompKind::Handle {
        body,
        return_binder,
        return_body,
        finally_body: Some(cleanup),
        ops,
    } = comp.kind()
    else {
        return None;
    };
    if return_binder.is_some() != return_body.is_some() {
        return None;
    }
    let inner = if !ops.arms().is_empty() {
        TypedComp::new(
            comp.sig().clone(),
            TypedCompKind::Handle {
                body: body.clone(),
                return_binder: return_binder.clone(),
                return_body: return_body.clone(),
                finally_body: None,
                ops: ops.clone(),
            },
        )
    } else if let (Some(binder), Some(return_body)) = (return_binder, return_body) {
        TypedComp::new(
            comp.sig().clone(),
            TypedCompKind::Bind(body.clone(), binder.clone(), return_body.clone()),
        )
    } else {
        body.as_ref().clone()
    };

    Some((inner, cleanup))
}

pub(super) struct ExitDrivers<'a> {
    pub(super) row: &'a EffRow,
    pub(super) quantifiers: &'a [CoreQuantifier],
    pub(super) fresh: &'a mut Fresh,
    pub(super) generated: &'a mut Vec<TypedCoreFn>,
}

/// The payload forwarded intact across a handler boundary. Only the
/// selected clause drains the abandoned continuations.
pub(super) struct Pending {
    pub(super) carried: TypedBinder,
    queue: TypedBinder,
    drain: Sym,
}

impl Pending {
    pub(super) fn wrap(
        &self,
        exits: &mut ExitDrivers<'_>,
        handled: TypedComp,
    ) -> Option<TypedComp> {
        let rest = abi::unpack_queue_word(binder_var(&self.queue), exits.row.clone())?;
        Some(exits.enter_exit_driver(self.drain, handled, vec![rest]))
    }

    pub(super) fn open(self, argument: TypedBinder, dispatch: TypedComp) -> TypedComp {
        TypedComp::new(
            dispatch.sig().clone(),
            TypedCompKind::Case(
                abi::lowered_repr(binder_var(&self.carried), abi::pending()),
                vec![(abi::pend_pattern(argument, self.queue), dispatch)],
            ),
        )
    }
}

impl ExitDrivers<'_> {
    pub(super) fn pending(&mut self) -> Option<Pending> {
        Some(Pending {
            carried: TypedBinder::new(self.mint("arg"), abi::word()),
            queue: TypedBinder::new(self.mint("pend"), abi::word()),
            drain: self.pending_driver()?,
        })
    }

    fn mint(&mut self, hint: &str) -> Sym {
        Sym::from(names::lowered(hint, self.fresh.bump()))
    }

    fn call(&self, callee: Sym, args: Vec<TypedValue>) -> TypedComp {
        TypedComp::new(
            CompSig::new(abi::eff(self.row.clone()), self.row.clone()),
            TypedCompKind::Call {
                callee,
                instantiation: abi::identity_instantiation(self.quantifiers),
                args,
            },
        )
    }

    pub(super) fn forward_eop(
        &mut self,
        id: TypedValue,
        skip: TypedValue,
        argument: TypedValue,
        resume: TypedValue,
    ) -> TypedComp {
        let queue = TypedBinder::new(self.mint("q"), abi::queue(self.row.clone()));
        Self::forward_with_queue(self.row, queue, id, skip, argument, resume)
    }

    fn forward_with_queue(
        row: &EffRow,
        queue: TypedBinder,
        id: TypedValue,
        skip: TypedValue,
        argument: TypedValue,
        resume: TypedValue,
    ) -> TypedComp {
        let snoc = TypedComp::new(
            CompSig::new(abi::queue(row.clone()), EffRow::Empty),
            TypedCompKind::StrBuiltin {
                op: Builtin::TaqSnoc,
                instantiation: abi::row_instantiation(row.clone()),
                args: vec![abi::empty_queue(row.clone()), resume],
            },
        );
        let emitted = abi::eop(id, skip, argument, binder_var(&queue), row.clone());
        TypedComp::new(
            emitted.sig().clone(),
            TypedCompKind::Bind(Box::new(snoc), queue, Box::new(emitted)),
        )
    }

    /// Bind a cell's answer to `parameter` and continue with `tail` through
    /// the monadic bind, so an operation the head performs carries the tail in
    /// its queue.
    fn ebind_then(
        &mut self,
        head: TypedComp,
        parameter: TypedBinder,
        tail: TypedComp,
    ) -> TypedComp {
        let result = TypedBinder::new(self.mint("m"), abi::eff(self.row.clone()));
        let lambda = abi::lam(vec![parameter], tail);
        let continuation = TypedValue::new(
            CoreType::Thunk(Box::new(lambda.sig().clone())),
            TypedValueKind::Thunk(Box::new(lambda)),
        );
        let call = TypedComp::new(
            CompSig::new(abi::eff(self.row.clone()), self.row.clone()),
            TypedCompKind::Call {
                callee: Sym::from(EBIND),
                instantiation: abi::row_instantiation(self.row.clone()),
                args: vec![binder_var(&result), continuation],
            },
        );
        TypedComp::new(
            call.sig().clone(),
            TypedCompKind::Bind(Box::new(head), result, Box::new(call)),
        )
    }

    /// A clause can itself be abandoned, as can any cleanup it starts.
    /// Hold the remaining queue across each operation using the same armed
    /// entry a source bracket uses. Resumption disarms the entry and returns
    /// to this driver. Abandonment runs it after the new catching clause.
    fn pending_driver(&mut self) -> Option<Sym> {
        let rest = TypedBinder::new(self.mint("rest"), abi::queue(self.row.clone()));
        self.exit_driver(slice::from_ref(&rest), |this, driver, answer| {
            // Remove the head before entering it. A second abandonment
            // transfers just the suffix, never a cleanup already started.
            let cell = TypedBinder::new(this.mint("cell"), abi::eff(this.row.clone()));
            let tail = TypedBinder::new(this.mint("tail"), rest.ty().clone());
            let next = this.call(driver, vec![binder_var(&cell), binder_var(&tail)]);
            Some(abi::queue_step(
                this.row,
                binder_var(&rest),
                binder_var(answer),
                cell,
                tail,
                next,
            ))
        })
    }

    /// A handler with a `finally` clause, as the handler without it inside a
    /// bracket driver that runs the clause when the handler is left.
    ///
    /// The bracket handles no operation. On the pure arm the handler's answer
    /// is complete, so the cleanup runs and the answer passes on. An operation
    /// leaving the handler is forwarded with one armed cell: the resumption the
    /// bracket forwards disarms it, and the operation carries, beside its
    /// argument, a pending entry that runs the cleanup while the cell is still
    /// armed. The handler that catches the operation runs its pending entries
    /// once its clause is done, so a clause that drops the continuation leaves
    /// through every cleanup it crossed, innermost first, and one that resumed
    /// leaves none to run. The handler's own clauses catch inside the bracket,
    /// so their answers reach the pure arm like any other.
    pub(super) fn bracket_driver(
        &mut self,
        captures: &[TypedBinder],
        cleanup: &TypedComp,
    ) -> Option<Sym> {
        self.exit_driver(captures, |this, _, value| {
            let ignored = TypedBinder::new(this.mint("u"), abi::word());
            let answer = abi::epure(binder_var(value), this.row.clone());
            Some(this.ebind_then(cleanup.clone(), ignored, answer))
        })
    }

    /// Both a bracket and a partially drained queue owe an action on exit.
    /// Build it at the normal return and at the armed abandonment entry.
    fn exit_driver(
        &mut self,
        captures: &[TypedBinder],
        on_exit: impl Fn(&mut Self, Sym, &TypedBinder) -> Option<TypedComp>,
    ) -> Option<Sym> {
        let driver = Sym::from(FreeMonadDriver::Handle.mint(self.fresh.bump()));
        let result = TypedBinder::new(self.mint("res"), abi::eff(self.row.clone()));
        let mut driver_params = vec![result.ty().clone()];
        driver_params.extend(captures.iter().map(|capture| capture.ty().clone()));
        let driver_signature = CoreFnSig::new(
            self.quantifiers.to_vec(),
            driver_params,
            CompSig::new(abi::eff(self.row.clone()), self.row.clone()),
        );
        let capture_args =
            || -> Vec<TypedValue> { captures.iter().map(binder_var).collect::<Vec<_>>() };

        let pure_value = TypedBinder::new(self.mint("x"), abi::word());
        let pure_body = on_exit(self, driver, &pure_value)?;
        let pure_arm = (abi::epure_pattern(self.row.clone(), pure_value), pure_body);

        let id = TypedBinder::new(self.mint("id"), CoreType::Source(Type::Int));
        let skip = TypedBinder::new(self.mint("sk"), CoreType::Source(Type::Int));
        let carried = TypedBinder::new(self.mint("arg"), abi::word());
        let queue = TypedBinder::new(self.mint("k"), abi::queue(self.row.clone()));
        let argument = TypedBinder::new(self.mint("arg"), abi::word());
        let pending = TypedBinder::new(self.mint("pend"), abi::word());
        let armed = TypedBinder::new(
            self.mint("armed"),
            CoreType::Ref(Box::new(CoreType::Source(Type::Bool))),
        );
        let armed_var = || binder_var(&armed);
        let bool_value =
            |value| TypedValue::new(CoreType::Source(Type::Bool), TypedValueKind::Bool(value));

        // The resumption the bracket forwards: taking it disarms the entry.
        let resume_value = TypedBinder::new(Sym::from(names::RESUME_VAL), abi::word());
        let resumed = TypedBinder::new(Sym::from(names::RESUME_KONT), abi::eff(self.row.clone()));
        let applied = abi::qapply(
            binder_var(&queue),
            binder_var(&resume_value),
            self.row.clone(),
        );
        let mut redrive_args = vec![binder_var(&resumed)];
        redrive_args.extend(capture_args());
        let redrive = self.call(driver, redrive_args);
        let resume_body = TypedComp::new(
            redrive.sig().clone(),
            TypedCompKind::Bind(Box::new(applied), resumed, Box::new(redrive)),
        );
        let disarm = TypedComp::new(
            CompSig::new(CoreType::Source(Type::Unit), EffRow::Empty),
            TypedCompKind::RefSet(armed_var(), bool_value(false)),
        );
        let disarmed = TypedBinder::new(self.mint("u"), CoreType::Source(Type::Unit));
        let resume_body = TypedComp::new(
            resume_body.sig().clone(),
            TypedCompKind::Bind(Box::new(disarm), disarmed, Box::new(resume_body)),
        );
        let resume_lambda = abi::lam(vec![resume_value], resume_body);
        let resume = TypedValue::new(
            CoreType::Thunk(Box::new(resume_lambda.sig().clone())),
            TypedValueKind::Thunk(Box::new(resume_lambda)),
        );

        // The pending entry: the cleanup while still armed, then its input.
        let passed = TypedBinder::new(self.mint("x"), abi::word());
        let run = on_exit(self, driver, &passed)?;
        let skipped = abi::epure(binder_var(&passed), self.row.clone());
        let still = TypedBinder::new(self.mint("b"), CoreType::Source(Type::Bool));
        let read = TypedComp::new(
            CompSig::new(CoreType::Source(Type::Bool), EffRow::Empty),
            TypedCompKind::RefGet(armed_var()),
        );
        let chosen = TypedComp::new(
            CompSig::new(
                abi::eff(self.row.clone()),
                union_effects(run.sig().effects(), skipped.sig().effects()),
            ),
            TypedCompKind::If(binder_var(&still), Box::new(run), Box::new(skipped)),
        );
        let entry_body = TypedComp::new(
            chosen.sig().clone(),
            TypedCompKind::Bind(Box::new(read), still, Box::new(chosen)),
        );
        let entry_lambda = abi::lam(vec![passed], entry_body);
        let entry = TypedValue::new(
            CoreType::Thunk(Box::new(entry_lambda.sig().clone())),
            TypedValueKind::Thunk(Box::new(entry_lambda)),
        );

        let extended = TypedBinder::new(self.mint("pend"), abi::queue(self.row.clone()));
        let snoc = TypedComp::new(
            CompSig::new(abi::queue(self.row.clone()), EffRow::Empty),
            TypedCompKind::StrBuiltin {
                op: Builtin::TaqSnoc,
                instantiation: abi::row_instantiation(self.row.clone()),
                args: vec![
                    abi::unpack_queue_word(binder_var(&pending), self.row.clone())?,
                    entry,
                ],
            },
        );
        let forwarded = self.forward_eop(
            binder_var(&id),
            binder_var(&skip),
            abi::pend(
                binder_var(&argument),
                abi::pack_queue_word(binder_var(&extended))?,
            ),
            resume,
        );
        let forwarded = TypedComp::new(
            forwarded.sig().clone(),
            TypedCompKind::Bind(Box::new(snoc), extended, Box::new(forwarded)),
        );
        let opened = TypedComp::new(
            forwarded.sig().clone(),
            TypedCompKind::Case(
                abi::lowered_repr(binder_var(&carried), abi::pending()),
                vec![(abi::pend_pattern(argument, pending), forwarded)],
            ),
        );
        let arm = TypedComp::new(
            CompSig::new(armed.ty().clone(), EffRow::Empty),
            TypedCompKind::RefNew(bool_value(true)),
        );
        let op_body = TypedComp::new(
            opened.sig().clone(),
            TypedCompKind::Bind(Box::new(arm), armed.clone(), Box::new(opened)),
        );
        let op_arm = (
            abi::eop_pattern(self.row.clone(), id, skip, carried, queue),
            op_body,
        );

        let driver_body = TypedComp::new(
            CompSig::new(
                abi::eff(self.row.clone()),
                union_effects(pure_arm.1.sig().effects(), op_arm.1.sig().effects()),
            ),
            TypedCompKind::Case(binder_var(&result), vec![pure_arm, op_arm]),
        );
        let mut generated_params = vec![result];
        generated_params.extend(captures.iter().cloned());
        self.generated.push(TypedCoreFn::new(
            driver,
            generated_params,
            driver_body,
            driver_signature,
            0,
        ));

        Some(driver)
    }

    pub(super) fn enter_exit_driver(
        &mut self,
        driver: Sym,
        inner: TypedComp,
        args: Vec<TypedValue>,
    ) -> TypedComp {
        let initial = TypedBinder::new(self.mint("r0"), abi::eff(self.row.clone()));
        let mut driver_args = vec![binder_var(&initial)];
        driver_args.extend(args);
        let driver_call = self.call(driver, driver_args);
        TypedComp::new(
            driver_call.sig().clone(),
            TypedCompKind::Bind(Box::new(inner), initial, Box::new(driver_call)),
        )
    }
}
