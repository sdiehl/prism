//! Select proven guard arms before inserting ownership operations. The
//! ordinary post-ownership analysis independently proves flat offsets.
use super::inline::body_stats;
use super::{
    simplify, EffectLowered, TypedComp, TypedCompKind as K, TypedCore, TypedValue, TypedValueKind,
    UncheckedTypedCore,
};
use crate::core::ranges::{self, Fact, Scope};
use crate::flags::Proposal;

/// Only follow straight-line continuations and conditional branches. Calls
/// under unsupported control (including escaping lambdas) have unknown inputs.
#[must_use]
pub fn select_guards(
    core: &TypedCore<EffectLowered>,
    mode: Proposal,
) -> Option<UncheckedTypedCore<EffectLowered>> {
    if mode == Proposal::Disable {
        return None;
    }
    let candidates: Vec<_> = core
        .functions()
        .iter()
        .enumerate()
        .filter_map(|(i, f)| body_stats(&f.body).checked_access().then_some(i))
        .collect();
    if candidates.is_empty() {
        return None;
    }
    let entries = ranges::certify(&core.clone().erase(), mode).ok()??;
    let mut changed = false;
    let mut fns = core.clone().into_unchecked().into_functions();
    for i in candidates {
        let f = &mut fns[i];
        let Some(args) = entries.get(&f.name) else {
            continue;
        };
        if !args.iter().any(|a| a.immediate()) {
            continue;
        }
        let mut scope = Scope::enabled();
        for (param, &arg) in f.params.iter().zip(args) {
            scope.insert(param.erase_name(), arg);
        }
        let mut folded = false;
        let mut work = vec![(&mut f.body, scope)];
        while let Some((mut c, mut env)) = work.pop() {
            loop {
                folded |= fold_test(c, &env);
                match &mut c.kind {
                    K::Bind(head, x, rest) => {
                        folded |= fold_test(head, &env);
                        if matches!(head.kind, K::Return(_) | K::Prim(..)) {
                            env.bind(x.erase_name(), &head.as_ref().clone().erase());
                        } else {
                            if matches!(head.kind, K::Bind(..) | K::If(..)) {
                                work.push((head.as_mut(), env.clone()));
                            }
                            env.insert(x.erase_name(), Fact::Unknown);
                        }
                        c = rest;
                    }
                    K::If(test, yes, no) => {
                        let branch = env
                            .then_scope(&test.clone().erase())
                            .unwrap_or_else(|| env.clone());
                        work.push((no, env));
                        env = branch;
                        c = yes;
                    }
                    _ => break,
                }
            }
        }
        if folded {
            let one = UncheckedTypedCore::<EffectLowered>::new(vec![f.clone()]);
            *f = simplify(one).ok()?.0.into_functions().pop()?;
            changed = true;
        }
    }
    changed.then(|| UncheckedTypedCore::new(fns))
}

fn fold_test(c: &mut TypedComp, env: &Scope) -> bool {
    if let K::Prim(op, x, y) = &c.kind {
        if env.proves(*op, &x.clone().erase(), &y.clone().erase()) {
            c.kind = K::Return(TypedValue::new(
                c.sig.result.clone(),
                TypedValueKind::Bool(true),
            ));
            return true;
        }
    }
    false
}
