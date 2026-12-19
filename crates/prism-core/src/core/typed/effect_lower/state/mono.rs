//! One instance per label set for a row-polymorphic carrier.
//!
//! A function that takes effect-performing thunks *inside data* is declared
//! once and instantiated wherever it is called. The arrow buried in that data
//! ends in a bare row variable at the declaration, so the declaration alone
//! cannot say whether those thunks perform an operation the caller's handler
//! answers by parameter passing: only the instantiation does. Threading an
//! accumulator through such a thunk changes its arity, so a single declaration
//! cannot serve both a call whose thunks thread and a call whose thunks do not.
//!
//! Pushing the row a call site names into the callee's own scheme settles that
//! at the declaration. Only a row the caller has closed is pushed: an open one
//! leaves the same question one level up, and the widening that follows reads a
//! closed row as the whole of what a stored thunk performs. The quantifier goes
//! with it, so a callee whose call sites name different rows becomes one
//! monomorphic instance per row, each with the type its call site already had.
//!
//! A callback called at both pure and effectful rows can also need different
//! result conventions. Specialize the effectful calls if the callback row
//! escapes into the callee's effects, leaving pure callers direct. A data
//! parameter can hide the same row behind a constructor argument such as
//! St(e), including when the state itself escapes in the result.

use prism_common::worklist::{self, Stk};
use std::collections::{BTreeMap, BTreeSet};

use prism_common::sym::Sym;
use prism_syntax::names;

use super::thread::thunk_row;
use crate::types::ty::{EffRow, Label};
use crate::types::Type;

use super::super::super::specialize_support::{substitute_witnesses, Rewrite};
use super::super::super::traverse::Visit;
use super::super::super::verify::{substitute_core_type, substitute_sig};
use super::super::super::{CoreFnSig, CoreInstantiation, CoreQuantifier, CoreType};
use super::super::{reachable, reachable_from, TypedBinder, TypedComp, TypedCompKind, TypedCoreFn};

/// The instance budget. A call whose instantiation *grows* the row it passes
/// would request a fresh instance forever, so past this many the pass reports
/// no rewrite at all and the program lowers exactly as it stood.
const MAX_INSTANCES: usize = 64;

/// One closed row pushed into one row quantifier: its position in the callee's
/// scheme, the name it binds, and the row moving inward.
type Push = (usize, Sym, EffRow);

/// The instance key: a callee together with the rows its call site pushes,
/// spelled so that two call sites naming the same rows share one instance.
type Key = (Sym, Vec<(usize, Vec<String>)>);

/// Instantiate every row-polymorphic carrier against the labels its call sites
/// name. `None` when no call site names any, and when the budget runs out.
#[must_use]
pub fn instantiate_carriers(fns: &[TypedCoreFn]) -> Option<Vec<TypedCoreFn>> {
    let mut pure = PureCalls::default();
    for f in fns {
        pure.walk_function(f);
    }
    let mut pass = Instances {
        pure,
        originals: fns.iter().map(|f| (f.name(), f.clone())).collect(),
        memo: BTreeMap::new(),
        built: Vec::new(),
        sources: BTreeSet::new(),
        exhausted: false,
    };
    let rewritten: Vec<TypedCoreFn> = fns.iter().map(|f| pass.function(f, &())).collect();
    if pass.exhausted || pass.built.is_empty() {
        return None;
    }
    let sources = pass.sources;
    let mut all: Vec<TypedCoreFn> = rewritten.into_iter().chain(pass.built).collect();
    // A declaration every call site instantiated is dead now, and a dead
    // declaration still carries the polymorphic carrier the instances exist to
    // settle. Dropping it is what lets the gates below see one shape.
    // Library builds have no entry point. Every retained declaration can
    // still call a polymorphic original, including through another function.
    let live = if all.iter().any(|f| f.name().as_str() == names::ENTRY_POINT) {
        reachable(&all)
    } else {
        let roots = all
            .iter()
            .map(TypedCoreFn::name)
            .filter(|n| !sources.contains(n))
            .collect();
        reachable_from(&all, roots)
    };
    all.retain(|f| !sources.contains(&f.name()) || live.contains(&f.name()));
    Some(all)
}

// A callback used at both empty and effectful rows needs separate calling
// conventions even when the callee immediately applies it.
#[derive(Default)]
struct PureCalls(BTreeSet<(Sym, usize)>);

impl Visit for PureCalls {
    fn comp(&mut self, comp: &TypedComp) -> bool {
        if let TypedCompKind::Call {
            callee,
            instantiation,
            ..
        } = comp.kind()
        {
            for (position, arg) in instantiation.iter().enumerate() {
                if matches!(arg, CoreInstantiation::Row(EffRow::Empty)) {
                    self.0.insert((*callee, position));
                }
            }
        }
        true
    }
}

struct Instances {
    pure: PureCalls,
    originals: BTreeMap<Sym, TypedCoreFn>,
    memo: BTreeMap<Key, Sym>,
    built: Vec<TypedCoreFn>,
    /// The declarations instances were built from, which may now be dead.
    sources: BTreeSet<Sym>,
    exhausted: bool,
}

impl Rewrite for Instances {
    type Ctx = ();

    async fn comp_step(&mut self, stk: &mut Stk, comp: &TypedComp, cx: &Self::Ctx) -> TypedComp {
        let TypedCompKind::Call {
            callee,
            instantiation,
            args,
        } = comp.kind()
        else {
            return self.descend_comp_step(stk, comp, cx).await;
        };
        let Some((instance, rest)) = self.request(stk, *callee, instantiation).await else {
            return self.descend_comp_step(stk, comp, cx).await;
        };
        // The call's own signature is untouched: the instance instantiated at
        // the remaining tail has the type the original had at the whole row.
        TypedComp::new(
            comp.sig().clone(),
            TypedCompKind::Call {
                callee: instance,
                instantiation: rest,
                args: worklist::map(args.iter(), async |arg| {
                    self.value_child(stk, arg, cx).await
                })
                .await,
            },
        )
    }
}

impl Instances {
    /// The instance this call wants, and the instantiation it passes instead.
    async fn request(
        &mut self,
        stk: &mut Stk,
        callee: Sym,
        instantiation: &[CoreInstantiation],
    ) -> Option<(Sym, Vec<CoreInstantiation>)> {
        if self.exhausted {
            return None;
        }
        let original = self.originals.get(&callee)?.clone();
        let mut pushed: Vec<Push> = Vec::new();
        for (position, name) in rows_to_fix(&original, &self.pure) {
            let Some(CoreInstantiation::Row(row)) = instantiation.get(position) else {
                return None;
            };
            // An open row says the caller has not committed either, so pushing
            // it settles nothing. Leave that position quantified.
            if !matches!(row.tail(), EffRow::Empty) || row.labels().is_empty() {
                continue;
            }
            pushed.push((
                position,
                name,
                EffRow::canonical(row.labels().into_iter().cloned(), EffRow::Empty),
            ));
        }
        if pushed.is_empty() {
            return None;
        }
        let key = (
            callee,
            pushed
                .iter()
                .map(|(position, _, row)| {
                    (
                        *position,
                        row.labels()
                            .into_iter()
                            .map(Label::show)
                            .collect::<Vec<_>>(),
                    )
                })
                .collect(),
        );
        // The pushed rows are the instance's own now, so the call passes only
        // what is still quantified.
        let rest: Vec<CoreInstantiation> = instantiation
            .iter()
            .enumerate()
            .filter(|(position, _)| !pushed.iter().any(|(p, _, _)| p == position))
            .map(|(_, argument)| argument.clone())
            .collect();
        if let Some(instance) = self.memo.get(&key) {
            return Some((*instance, rest));
        }
        if self.built.len() >= MAX_INSTANCES {
            self.exhausted = true;
            return None;
        }
        let instance = Sym::from(&names::carrier_instance(
            callee.as_str(),
            self.memo.len() + 1,
        ));
        // Memoized before the body is rewritten, so a recursive call inside the
        // instance resolves to the instance instead of requesting another.
        self.memo.insert(key, instance);
        self.sources.insert(callee);
        self.build(stk, &original, instance, &pushed).await;
        Some((instance, rest))
    }

    /// Clone `original` with its carrier rows fixed to the pushed ones.
    async fn build(
        &mut self,
        stk: &mut Stk,
        original: &TypedCoreFn,
        instance: Sym,
        pushed: &[Push],
    ) {
        let (names, arguments): (Vec<_>, Vec<_>) = pushed
            .iter()
            .map(|(_, name, row)| {
                (
                    CoreQuantifier::Row(*name),
                    CoreInstantiation::Row(row.clone()),
                )
            })
            .unzip();
        // A pushed row is no longer a parameter of the instance, so its
        // quantifier goes with it and every call passes one argument fewer.
        let quantifiers: Vec<CoreQuantifier> = original
            .sig()
            .quantifiers()
            .iter()
            .filter(|quantifier| !names.contains(quantifier))
            .cloned()
            .collect();
        let signature = CoreFnSig::new(
            quantifiers,
            original
                .sig()
                .params()
                .iter()
                .map(|ty| substitute_core_type(ty, &names, &arguments))
                .collect(),
            substitute_sig(original.sig().body(), &names, &arguments),
        );
        let params = original
            .params()
            .iter()
            .map(|binder| {
                TypedBinder::new(
                    binder.name(),
                    substitute_core_type(binder.ty(), &names, &arguments),
                )
            })
            .collect();
        let body = substitute_witnesses(original.body(), &names, &arguments);
        let body = self.comp_child(stk, &body, &()).await;
        self.built.push(TypedCoreFn::new(
            instance,
            params,
            body,
            signature,
            original.dict_arity(),
        ));
    }
}

/// Row quantifiers used inside data, paired with their scheme positions.
pub(super) fn carrier_rows(function: &TypedCoreFn) -> Vec<(usize, Sym)> {
    rows_to_fix(function, &PureCalls::default())
}

fn rows_to_fix(function: &TypedCoreFn, pure: &PureCalls) -> Vec<(usize, Sym)> {
    let signature = function.sig();
    signature
        .quantifiers()
        .iter()
        .enumerate()
        .filter_map(|(position, quantifier)| {
            let CoreQuantifier::Row(name) = quantifier else {
                return None;
            };
            let mixed = pure.0.contains(&(function.name(), position));
            let returned = buries_row(signature.body().result(), *name, true);
            signature
                .params()
                .iter()
                .any(|ty| {
                    buries_row(ty, *name, returned || mixed)
                        || (mixed && signature.body().effects().tail() == &EffRow::Var(*name)
                            && matches!(thunk_row(ty).map(EffRow::tail), Some(EffRow::Var(tail)) if tail == name))
                })
                .then_some((position, *name))
        })
        .collect()
}

/// A stored arrow can name its row directly or through a data type argument.
fn buries_row(ty: &CoreType, name: Sym, include_data_rows: bool) -> bool {
    let CoreType::Source(source) = ty else {
        return false;
    };
    let mut pending = Vec::new();
    push_children(source, &mut pending);
    while let Some(ty) = pending.pop() {
        let row = match ty {
            Type::Fun(_, row, _) => Some(row),
            Type::Row(row) if include_data_rows => Some(row),
            _ => None,
        };
        if matches!(row.map(EffRow::tail), Some(EffRow::Var(tail)) if *tail == name) {
            return true;
        }
        push_children(ty, &mut pending);
    }
    false
}

/// The structural children of a type, borrowed for as long as the type is so
/// a search can hold them on its own stack. Written without a catch-all arm:
/// a new variant has to say here what it contains.
fn push_children<'a>(ty: &'a Type, out: &mut Vec<&'a Type>) {
    match ty {
        Type::Con(_, args) | Type::Tuple(args) | Type::UnboxedTuple(args) => out.extend(args),
        Type::Fun(params, row, ret) => {
            out.extend(params);
            row.for_each_arg(&mut |arg| out.push(arg));
            out.push(ret);
        }
        Type::UnboxedRecord(fields) => out.extend(fields.iter().map(|(_, field)| field)),
        Type::App(head, arg) => out.extend([&**head, &**arg]),
        Type::Forall(_, inner)
        | Type::RowForall(_, inner)
        | Type::OrNull(inner)
        | Type::Coeffect(inner, _) => out.push(inner),
        Type::Row(row) => row.for_each_arg(&mut |arg| out.push(arg)),
        Type::Unit
        | Type::Int
        | Type::I64
        | Type::U64
        | Type::Bool
        | Type::Float
        | Type::Char
        | Type::Str
        | Type::Var(_)
        | Type::Exist(_)
        | Type::Nat(_) => {}
    }
}
