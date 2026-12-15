//! Masking on effect cells. Only a matching operation gains a skip, but
//! every forwarded continuation re-enters the mask on resumption.

use super::super::bind;
use super::{
    abi, binder_var, names, union_effects, CompSig, CoreFnSig, CoreType, EffRow, ExitDrivers,
    FreeMonadDriver, Sym, Type, TypedBinder, TypedComp, TypedCompKind, TypedCoreFn, TypedValue,
    TypedValueKind,
};
use crate::core::cbpv::CoreOp;

const ONE_HANDLER: i64 = 1;
const NO_SKIPS: i64 = 0;

impl ExitDrivers<'_> {
    fn branch(
        &mut self,
        hint: &str,
        value: &TypedBinder,
        expected: i64,
        yes: TypedComp,
        no: TypedComp,
    ) -> TypedComp {
        let sig = CompSig::new(
            yes.sig().result().clone(),
            union_effects(yes.sig().effects(), no.sig().effects()),
        );
        self.branch_at(hint, value, expected, yes, no, sig)
    }

    pub(in super::super) fn branch_at(
        &mut self,
        hint: &str,
        value: &TypedBinder,
        expected: i64,
        yes: TypedComp,
        no: TypedComp,
        sig: CompSig,
    ) -> TypedComp {
        let test = TypedBinder::new(self.mint(hint), CoreType::Source(Type::Bool));
        let compare = TypedComp::new(
            CompSig::new(test.ty().clone(), EffRow::Empty),
            TypedCompKind::Prim(CoreOp::Eq, binder_var(value), abi::int(expected)),
        );
        let selected = TypedComp::new(
            sig,
            TypedCompKind::If(binder_var(&test), Box::new(yes), Box::new(no)),
        );
        bind(compare, test, selected)
    }

    /// Called only after matching the operation ID. A skipped handler
    /// remains installed for the continuation, just like a nonmatching one.
    pub(in super::super) fn handle_or_skip(
        &mut self,
        id: &TypedBinder,
        skip: &TypedBinder,
        carried: &TypedBinder,
        resume: &TypedValue,
        handled: TypedComp,
    ) -> TypedComp {
        let next = TypedBinder::new(self.mint("sk"), skip.ty().clone());
        let forwarded = self.forward_eop(
            binder_var(id),
            binder_var(&next),
            binder_var(carried),
            resume.clone(),
        );
        let subtract = TypedComp::new(
            CompSig::new(skip.ty().clone(), EffRow::Empty),
            TypedCompKind::Prim(CoreOp::Sub, binder_var(skip), abi::int(ONE_HANDLER)),
        );
        self.branch(
            "z",
            skip,
            NO_SKIPS,
            handled,
            bind(subtract, next, forwarded),
        )
    }

    pub(in super::super) fn mask_driver(&mut self, operations: &[i64]) -> Sym {
        let driver = Sym::from(FreeMonadDriver::Mask.mint(self.fresh.bump()));
        let row = self.row;
        let cell = abi::eff(row.clone());
        let signature = CoreFnSig::new(
            self.quantifiers.to_vec(),
            vec![cell.clone()],
            CompSig::new(cell.clone(), row.clone()),
        );
        let queue = TypedBinder::new(self.mint("q"), abi::queue(row.clone()));
        let cont = abi::binder(names::CONT, abi::queue(row.clone()));
        let value = abi::binder(names::RESUME_VAL, abi::word());
        let resumed = abi::binder(names::RESUME_KONT, cell.clone());
        let applied = abi::qapply(binder_var(&cont), binder_var(&value), row.clone());
        let redrive = self.call(driver, vec![binder_var(&resumed)]);
        let lambda = abi::lam(vec![value], bind(applied, resumed, redrive));
        let resume = TypedValue::new(
            abi::kont(row.clone()),
            TypedValueKind::Thunk(Box::new(lambda)),
        );

        let id = abi::binder(names::OP_ID, CoreType::Source(Type::Int));
        let skip = abi::binder(names::OP_SKIP, CoreType::Source(Type::Int));
        let argument = abi::binder(names::OP_ARG, abi::word());
        let reemit = |depth: &TypedBinder| {
            Self::forward_with_queue(
                row,
                queue.clone(),
                binder_var(&id),
                binder_var(depth),
                binder_var(&argument),
                resume.clone(),
            )
        };
        let bumped = abi::binder(names::FWD_SKIP, skip.ty().clone());
        let bump = TypedComp::new(
            CompSig::new(skip.ty().clone(), EffRow::Empty),
            TypedCompKind::Prim(CoreOp::Add, binder_var(&skip), abi::int(ONE_HANDLER)),
        );
        let matched = bind(bump, bumped.clone(), reemit(&bumped));
        let mut dispatch = reemit(&skip);
        for &op in operations.iter().rev() {
            dispatch = self.branch("t", &id, op, matched.clone(), dispatch);
        }

        let returned = abi::binder(names::RET, cell);
        let pure = abi::binder(names::COMPOSE, abi::word());
        let pure_arm = (
            abi::epure_pattern(row.clone(), pure.clone()),
            abi::epure(binder_var(&pure), row.clone()),
        );
        let op_arm = (
            abi::eop_pattern(row.clone(), id, skip, argument, cont),
            dispatch,
        );
        let body = TypedComp::new(
            pure_arm.1.sig().clone(),
            TypedCompKind::Case(binder_var(&returned), vec![pure_arm, op_arm]),
        );
        self.generated
            .push(TypedCoreFn::new(driver, vec![returned], body, signature, 0));
        driver
    }
}
