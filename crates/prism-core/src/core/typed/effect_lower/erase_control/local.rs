//! Scalar replacement after var erasure's multishot check. Each private
//! cell becomes a succession of values. Loops pass them as separate arguments
//! and execute the remainder on exit, avoiding a heap-allocated result tuple.

use prism_common::worklist::{Descend, Stack, Stk};
use std::collections::BTreeSet;

use super::super::{subtract::subtract_row, union_effects};
use super::{
    as_var, bind, binder_value, contains_control_signal, core_type_has_active_var, free_comp_vars,
    if_then, match_break, names, peel_loop_spine, unit_value_typed, value_return, CompSig,
    ControlFresh, CoreFnSig, CoreType, EffRow, Eraser, Sym, Type, TypeEnv, TypedBinder, TypedComp,
    TypedCompKind, TypedCoreFn, TypedValue,
};
use crate::core::typed::traverse::Rewrite;

const SLOT: &str = "local";
const DRIVER: &str = "local_loop";

type Spine = Vec<(TypedComp, TypedBinder)>;

fn rebuild(locals: &Locals, spine: Spine, mut tail: TypedComp) -> Option<TypedComp> {
    for (head, binder) in spine.into_iter().rev() {
        tail = bind(head, binder, tail);
    }
    locals.closed(&tail).then_some(tail)
}

#[derive(Clone)]
struct Locals(Vec<(Sym, TypedBinder)>);

impl Rewrite for Locals {
    type Ctx = ();

    // A closure could observe later writes. Keep captures intact so the
    // residual free-variable check rejects them.
    #[allow(clippy::unused_async_trait_impl)] // This rewrite substitutes the whole value.
    async fn value_step(&mut self, _stk: &mut Stk, value: &TypedValue, (): &()) -> TypedValue {
        value.clone()
    }

    async fn comp_step(&mut self, stk: &mut Stk, c: &TypedComp, (): &()) -> TypedComp {
        match c.kind() {
            TypedCompKind::RefGet(v) => self
                .index(v)
                .map_or_else(|| c.clone(), |i| value_return(binder_value(&self.0[i].1))),
            TypedCompKind::Lam(..) | TypedCompKind::Handle { .. } | TypedCompKind::Mask(..) => {
                c.clone()
            }
            _ => self.descend_comp_step(stk, c, &()).await,
        }
    }
}

impl Locals {
    fn index(&self, v: &TypedValue) -> Option<usize> {
        let name = as_var(v)?;
        self.0.iter().position(|(cell, _)| *cell == name)
    }

    fn closed(&self, c: &TypedComp) -> bool {
        let free = free_comp_vars(c);
        self.0.iter().all(|(cell, _)| !free.contains(cell))
    }

    // A conditional store joins on the new value of one local. An arm
    // returning Unit without a store keeps its incoming value. Any hidden
    // writes in the prefix or arms remain visible to the closure check.
    fn update(&mut self, c: &TypedComp) -> Option<(usize, TypedComp)> {
        Stack::new().enter(|stk| self.update_step(stk, c)).finish()
    }
    async fn update_step(
        &mut self,
        stk: &mut Stk,
        mut c: &TypedComp,
    ) -> Option<(usize, TypedComp)> {
        let mut spine = Vec::new();
        while let TypedCompKind::Bind(head, binder, rest) = c.kind() {
            spine.push((head, binder));
            c = rest;
        }
        let (i, out) = match c.kind() {
            TypedCompKind::RefSet(cell, value) => (self.index(cell)?, value_return(value.clone())),
            TypedCompKind::If(cond, yes, no) => {
                let left = stk.descend(|stk| self.update_step(stk, yes)).await;
                let right = stk.descend(|stk| self.update_step(stk, no)).await;
                let i = left.as_ref().or(right.as_ref())?.0;
                let arm = |result, original: &TypedComp| match result {
                    Some((j, value)) if i == j => Some(value),
                    None if original.sig().result() == &CoreType::Source(Type::Unit) => {
                        let kept = value_return(binder_value(&self.0[i].1));
                        let TypedCompKind::Return(_) = original.kind() else {
                            return None;
                        };
                        Some(kept)
                    }
                    _ => None,
                };
                (i, if_then(cond.clone(), arm(left, yes)?, arm(right, no)?))
            }
            _ => return None,
        };
        let mut out = out;
        for (head, binder) in spine.into_iter().rev() {
            out = bind(self.comp(head, &()), binder.clone(), out);
        }
        Some((i, out))
    }

    fn assign(&mut self, i: usize, value: TypedComp, fresh: &mut ControlFresh, spine: &mut Spine) {
        let slot = &mut self.0[i].1;
        *slot = fresh.binder(SLOT, slot.ty().clone());
        spine.push((value, slot.clone()));
    }
}

// A nested loop can introduce extra locals. Its exit passes only the
// enclosing driver's prefix, in the same order in which it was declared.
#[derive(Clone)]
struct Driver {
    name: Sym,
    captures: Vec<TypedBinder>,
    slots: usize,
    sig: CompSig,
}

impl Driver {
    fn invoke(&self, locals: &Locals) -> TypedComp {
        let args = self
            .captures
            .iter()
            .chain(locals.0.iter().take(self.slots).map(|(_, slot)| slot))
            .map(binder_value)
            .collect();
        TypedComp::new(
            self.sig.clone(),
            TypedCompKind::Call {
                callee: self.name,
                instantiation: Vec::new(),
                args,
            },
        )
    }

    fn finish(
        self,
        locals: &Locals,
        body: TypedComp,
        fresh: &mut ControlFresh,
        width: usize,
    ) -> TypedCoreFn {
        let mut params = self.captures;
        params.extend(locals.0.iter().map(|(_, slot)| slot.clone()));
        params.resize_with(width, || fresh.binder(SLOT, CoreType::Source(Type::Unit)));
        let signature = CoreFnSig::new(
            Vec::new(),
            params.iter().map(|p| p.ty().clone()).collect(),
            self.sig,
        );
        TypedCoreFn::new(self.name, params, body, signature, 0)
    }
}

// A mutual tail call is guaranteed to reuse the native frame only at
// equal arity. Pad the private group with Unit, including its entry calls.
struct Frame {
    names: BTreeSet<Sym>,
    width: usize,
}

impl Rewrite for Frame {
    type Ctx = ();
    async fn comp_step(&mut self, stk: &mut Stk, c: &TypedComp, (): &()) -> TypedComp {
        if let TypedCompKind::Call {
            callee,
            instantiation,
            args,
        } = c.kind()
        {
            if self.names.contains(callee) {
                let mut args = args.clone();
                args.resize_with(self.width, unit_value_typed);
                return TypedComp::new(
                    c.sig().clone(),
                    TypedCompKind::Call {
                        callee: *callee,
                        instantiation: instantiation.clone(),
                        args,
                    },
                );
            }
        }
        self.descend_comp_step(stk, c, &()).await
    }
}

// Accumulate every generated function privately. If even the outermost
// capture check fails, no helper or fresh name escapes this attempt.
struct Promotion<'a, 'b> {
    owner: &'a Eraser<'b>,
    fresh: ControlFresh,
    generated: Vec<(Driver, Locals, TypedComp)>,
    breaks: Vec<Driver>,
    returns: bool,
}

impl Promotion<'_, '_> {
    fn driver(
        &mut self,
        locals: &Locals,
        env: &TypeEnv,
        body: &TypedComp,
        extra: &[&TypedComp],
    ) -> Option<Driver> {
        if core_type_has_active_var(body.sig().result())
            || locals
                .0
                .iter()
                .any(|(_, slot)| core_type_has_active_var(slot.ty()))
        {
            return None;
        }
        let mut captures = free_comp_vars(body);
        for term in extra {
            captures.extend(free_comp_vars(term));
        }
        for (cell, slot) in &locals.0 {
            captures.remove(cell);
            captures.remove(&slot.name());
        }
        let captures = self.owner.driver_params(captures, env)?;
        if captures
            .iter()
            .any(|p| matches!(p.ty(), CoreType::Ref(_)) || core_type_has_active_var(p.ty()))
        {
            return None;
        }
        let mut row = extra.iter().fold(body.sig().effects().clone(), |row, c| {
            union_effects(&row, c.sig().effects())
        });
        if self.returns {
            row = subtract_row(&row, Sym::new(names::RETURN_EFFECT));
        }
        if !self.breaks.is_empty() {
            row = subtract_row(&row, Sym::new(names::BREAK_EFFECT));
        }
        Some(Driver {
            name: self
                .fresh
                .binder(DRIVER, body.sig().result().clone())
                .name(),
            captures,
            slots: locals.0.len(),
            sig: CompSig::new(body.sig().result().clone(), row),
        })
    }

    async fn loop_call_step(
        &mut self,
        stk: &mut Stk,
        locals: &mut Locals,
        env: &TypeEnv,
        cond: &TypedComp,
        update: &TypedComp,
        exit: TypedComp,
    ) -> Option<TypedComp> {
        if cond.sig().effects() != &EffRow::Empty
            || cond.sig().result() != &CoreType::Source(Type::Bool)
        {
            return None;
        }
        let test = locals.comp(cond, &());
        let driver = self.driver(locals, env, &exit, &[&test, update])?;
        let flag = self.fresh.binder("b", CoreType::Source(Type::Bool));
        let again = stk
            .descend(|stk| self.sequence_step(stk, locals.clone(), env, update, Some(&driver)))
            .await?;
        let code = bind(
            test,
            flag.clone(),
            if_then(binder_value(&flag), again, exit),
        );
        if !locals.closed(&code) {
            return None;
        }
        let start = driver.invoke(locals);
        self.generated.push((driver, locals.clone(), code));
        Some(start)
    }

    fn sequence(
        &mut self,
        locals: Locals,
        env: &TypeEnv,
        c: &TypedComp,
        target: Option<&Driver>,
    ) -> Option<TypedComp> {
        Stack::new()
            .enter(|stk| self.sequence_step(stk, locals, env, c, target))
            .finish()
    }
    async fn sequence_step(
        &mut self,
        stk: &mut Stk,
        locals: Locals,
        env: &TypeEnv,
        c: &TypedComp,
        target: Option<&Driver>,
    ) -> Option<TypedComp> {
        self.sequence_inner_step(stk, locals, env.clone(), c, target)
            .await
    }

    async fn sequence_inner_step(
        &mut self,
        stk: &mut Stk,
        mut locals: Locals,
        mut env: TypeEnv,
        mut c: &TypedComp,
        target: Option<&Driver>,
    ) -> Option<TypedComp> {
        let mut spine = Vec::new();
        while let TypedCompKind::Bind(head, binder, rest) = c.kind() {
            if target.is_some_and(|d| d.captures.iter().any(|p| p.name() == binder.name())) {
                return None;
            }
            if let TypedCompKind::RefNew(initial) = head.kind() {
                let slot = self.fresh.binder(SLOT, initial.ty().clone());
                spine.push((value_return(initial.clone()), slot.clone()));
                locals.0.push((binder.name(), slot));
                c = rest;
                continue;
            }
            if let Some((test, step)) = match_break(head) {
                if free_comp_vars(rest).contains(&binder.name()) {
                    return None;
                }
                let exit = stk
                    .descend(|stk| self.sequence_step(stk, locals.clone(), &env, rest, target))
                    .await?;
                let join = self.driver(&locals, &env, &exit, &[])?;
                let done = join.invoke(&locals);
                self.breaks.push(join.clone());
                let start = self
                    .loop_call_step(stk, &mut locals, &env, &test, &step, done)
                    .await?;
                self.breaks.pop();
                self.generated.push((join, locals.clone(), exit));
                return rebuild(&locals, spine, start);
            }
            // Simplification may flatten the thunk bindings and driver call
            // into the surrounding block. Keep the discarded Unit proof
            // from the same recognizer as the tail form.
            if let Some((Some(test), step, rest)) = peel_loop_spine(c) {
                let exit = match rest {
                    Some(rest) => {
                        stk.descend(|stk| {
                            self.sequence_step(stk, locals.clone(), &env, &rest, target)
                        })
                        .await?
                    }
                    None => target?.invoke(&locals),
                };
                let start = self
                    .loop_call_step(stk, &mut locals, &env, &test, &step, exit)
                    .await?;
                return rebuild(&locals, spine, start);
            }
            if let Some((Some(test), step, None)) = peel_loop_spine(head) {
                if free_comp_vars(rest).contains(&binder.name()) {
                    return None;
                }
                let exit = stk
                    .descend(|stk| self.sequence_step(stk, locals.clone(), &env, rest, target))
                    .await?;
                let start = self
                    .loop_call_step(stk, &mut locals, &env, &test, &step, exit)
                    .await?;
                return rebuild(&locals, spine, start);
            }
            let first = if let Some((i, value)) = locals
                .update(head)
                .filter(|(_, v)| locals.closed(v) && !contains_control_signal(v))
            {
                locals.assign(i, value, &mut self.fresh, &mut spine);
                value_return(unit_value_typed())
            } else {
                let read = locals.comp(head, &());
                if !locals.closed(&read) || contains_control_signal(&read) {
                    // A branch writing several cells cannot join on one
                    // value. Pass its outgoing state to a shared continuation
                    // so the rest is evaluated once and never duplicated.
                    if head.sig().result() != &CoreType::Source(Type::Unit)
                        || free_comp_vars(rest).contains(&binder.name())
                        || !matches!(head.kind(), TypedCompKind::If(..) | TypedCompKind::Bind(..))
                    {
                        return None;
                    }
                    let exit = stk
                        .descend(|stk| self.sequence_step(stk, locals.clone(), &env, rest, target))
                        .await?;
                    let join = self.driver(&locals, &env, &exit, &[])?;
                    let branches = stk
                        .descend(|stk| {
                            self.sequence_step(stk, locals.clone(), &env, head, Some(&join))
                        })
                        .await?;
                    let out = rebuild(&locals, spine, branches)?;
                    self.generated.push((join, locals, exit));
                    return Some(out);
                }
                read
            };
            env.insert(binder.name(), binder.ty().clone());
            spine.push((first, binder.clone()));
            c = rest;
        }
        let tail = match (target, c.kind()) {
            (
                Some(d),
                TypedCompKind::Do {
                    operation, args, ..
                },
            ) if self.returns && names::is_return_op(operation.as_str()) => {
                let [value] = args.as_slice() else {
                    return None;
                };
                if value.ty() != d.sig.result() {
                    return None;
                }
                value_return(value.clone())
            }
            (Some(_), TypedCompKind::Do { operation, .. })
                if names::is_break_op(operation.as_str()) =>
            {
                self.breaks.last()?.invoke(&locals)
            }
            (None, _) => locals.comp(c, &()),
            (Some(_), TypedCompKind::If(cond, yes, no)) => {
                let left = stk
                    .descend(|stk| self.sequence_step(stk, locals.clone(), &env, yes, target))
                    .await?;
                let right = stk
                    .descend(|stk| self.sequence_step(stk, locals.clone(), &env, no, target))
                    .await?;
                if_then(cond.clone(), left, right)
            }
            (Some(d), TypedCompKind::RefSet(cell, value)) => {
                locals.assign(
                    locals.index(cell)?,
                    value_return(value.clone()),
                    &mut self.fresh,
                    &mut spine,
                );
                d.invoke(&locals)
            }
            (Some(d), TypedCompKind::Return(_))
                if c.sig().result() == &CoreType::Source(Type::Unit) =>
            {
                d.invoke(&locals)
            }
            _ => return None,
        };
        rebuild(&locals, spine, tail)
    }
}

impl Eraser<'_> {
    pub(super) fn promote_block(
        &mut self,
        block: &TypedComp,
        env: &TypeEnv,
        returns: bool,
    ) -> Option<TypedComp> {
        let mut cur = block;
        let mut prefix = Vec::new();
        let mut scope = env.clone();
        while let TypedCompKind::Bind(head, x, rest) = cur.kind() {
            if let TypedCompKind::RefNew(initial) = head.kind() {
                let mut out = self.promote(initial, x.name(), rest, &scope, returns)?;
                for (m, b) in prefix.into_iter().rev() {
                    out = bind(m, b, out);
                }
                return Some(out);
            }
            if contains_control_signal(head) {
                return None;
            }
            scope.insert(x.name(), x.ty().clone());
            prefix.push((head.as_ref().clone(), x.clone()));
            cur = rest;
        }
        None
    }

    pub(super) fn promote(
        &mut self,
        initial: &TypedValue,
        cell: Sym,
        body: &TypedComp,
        env: &TypeEnv,
        returns: bool,
    ) -> Option<TypedComp> {
        if self.plan.escapes_in(self.owner?, body).iter().any(|op| {
            !(self.abandoning.contains(op) || returns && names::is_return_op(op.as_str()))
        }) {
            return None;
        }
        let mut attempt = Promotion {
            owner: self,
            fresh: ControlFresh(self.fresh.0.clone()),
            generated: Vec::new(),
            breaks: Vec::new(),
            returns,
        };
        let slot = attempt.fresh.binder(SLOT, initial.ty().clone());
        let locals = Locals(vec![(cell, slot.clone())]);
        let result = attempt.sequence(locals, env, body, None)?;
        // A continue, hidden exit or captured control operation must
        // retain its original handler. Never publish a partial rewrite.
        if contains_control_signal(&result)
            || attempt
                .generated
                .iter()
                .any(|(_, _, c)| contains_control_signal(c))
        {
            return None;
        }
        let Promotion {
            mut fresh,
            generated,
            ..
        } = attempt;
        let width = generated
            .iter()
            .map(|(d, _, _)| d.captures.len() + d.slots)
            .max()
            .unwrap_or_default();
        let mut frame = Frame {
            names: generated
                .iter()
                .filter(|(d, _, _)| d.captures.len() + d.slots < width)
                .map(|(d, _, _)| d.name)
                .collect(),
            width,
        };
        let mut pad = |body| {
            if frame.names.is_empty() {
                body
            } else {
                frame.comp(&body, &())
            }
        };
        let result = pad(result);
        for (driver, state, code) in generated {
            self.generated
                .push(driver.finish(&state, pad(code), &mut fresh, width));
        }
        self.fresh = fresh;
        Some(bind(value_return(initial.clone()), slot, result))
    }
}
