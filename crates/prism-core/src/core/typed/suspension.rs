//! Diagnostic evidence for the lifetime of a callback. This consumes the
//! prepared plan and never participates in strategy selection.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::ptr;

use prism_common::sym::Sym;

use super::traverse::{free_value_vars, Visit};
use super::{
    EffectPlan, TypedBinder, TypedComp, TypedCompKind, TypedCoreFn, TypedValue, TypedValueKind,
};

// The operation set alone loses the difference between calling k immediately
// and returning it as data. Keep binder identity through shadowing. The pointers
// are comparison keys for the duration of an immutable walk, never dereferenced.
#[derive(Default)]
struct Uses {
    resumes: BTreeMap<*const TypedBinder, Sym>,
    scope: BTreeMap<Sym, Vec<Option<Sym>>>,
    alias_sources: BTreeSet<*const TypedValue>,
    saved: BTreeSet<Sym>,
    callees: BTreeSet<Sym>,
    indirect: bool,
    inline: bool,
}

impl Uses {
    fn resumption(&self, value: &TypedValue) -> Option<Sym> {
        let TypedValueKind::Var { name, .. } = value.kind() else {
            return None;
        };
        self.scope.get(name)?.last().copied().flatten()
    }
}

impl Visit for Uses {
    fn enter_scope(&mut self, binders: &[&TypedBinder]) {
        for binder in binders {
            let op = self.resumes.get(&ptr::from_ref(*binder)).copied();
            self.scope.entry(binder.name()).or_default().push(op);
        }
    }

    fn exit_scope(&mut self, binders: &[&TypedBinder]) {
        for binder in binders {
            if let Some(stack) = self.scope.get_mut(&binder.name()) {
                stack.pop();
            }
        }
    }

    fn comp(&mut self, comp: &TypedComp) -> bool {
        match comp.kind() {
            TypedCompKind::Handle { ops, .. } => {
                for arm in ops.arms() {
                    self.resumes.insert(ptr::from_ref(arm.resume()), arm.name());
                }
            }
            // ANF names the resumption before forcing it. Copying that
            // reference is harmless until the alias is used as data.
            TypedCompKind::Bind(first, binder, _) => {
                if let TypedCompKind::Return(value) = first.kind() {
                    if let Some(op) = self.resumption(value) {
                        self.resumes.insert(ptr::from_ref(binder), op);
                        self.alias_sources.insert(ptr::from_ref(value));
                    }
                }
            }
            TypedCompKind::Force(value) if self.resumption(value).is_some() => {
                self.inline = true;
                return false;
            }
            TypedCompKind::App { callee, .. } => {
                if !matches!(callee.kind(), TypedCompKind::Force(v) if self.resumption(v).is_some())
                {
                    self.indirect = true;
                }
            }
            TypedCompKind::Force(_) => self.indirect = true,
            TypedCompKind::Call { callee, .. } => {
                self.callees.insert(*callee);
            }
            _ => {}
        }
        true
    }

    fn value(&mut self, value: &TypedValue) -> bool {
        if self.alias_sources.contains(&ptr::from_ref(value)) {
            return false;
        }
        if matches!(value.kind(), TypedValueKind::Thunk(_)) && !self.resumes.is_empty() {
            for name in free_value_vars(value) {
                if let Some(Some(op)) = self.scope.get(&name).and_then(|s| s.last()) {
                    self.saved.insert(*op);
                }
            }
        }
        if let Some(op) = self.resumption(value) {
            self.saved.insert(op);
        }
        true
    }
}

#[derive(Clone, Default, Eq, Ord, PartialEq, PartialOrd)]
enum Evidence {
    #[default]
    Inline,
    Opaque(String),
    Saved(String),
}

/// Append one deterministic capability explanation per prepared function.
///
/// An open operation has no fixed handler at the definition boundary. Only
/// escalate it to possible deferral when a saving handler exists for that op.
pub fn explain_suspension(functions: &[TypedCoreFn], plan: &EffectPlan, out: &mut String) {
    let mut saved = BTreeSet::new();
    let mut uses = BTreeMap::new();
    let mut evidence = BTreeMap::new();
    let mut callers = BTreeMap::<Sym, Vec<Sym>>::new();
    for f in functions {
        let mut facts = Uses::default();
        facts.walk_function(f);
        saved.extend(facts.saved.iter().copied());
        for callee in &facts.callees {
            callers.entry(*callee).or_default().push(f.name());
        }
        let fact = if let Some(op) = facts.saved.iter().copied().map(Sym::as_str).min() {
            Evidence::Saved(op.to_owned())
        } else if facts.indirect || plan.opaque_captures().contains(&f.name()) {
            Evidence::Opaque(f.name().to_string())
        } else {
            Evidence::Inline
        };
        evidence.insert(f.name(), fact);
        uses.insert(f.name().as_str(), (f, facts.inline, facts.callees));
    }
    // A callee's installed handlers and opaque calls remain relevant even
    // when its residual row is empty. Propagate only these local facts.
    let mut pending: Vec<_> = evidence.keys().copied().collect();
    while let Some(callee) = pending.pop() {
        for caller in callers.get(&callee).into_iter().flatten() {
            if evidence[caller] < evidence[&callee] {
                evidence.insert(*caller, evidence[&callee].clone());
                pending.push(*caller);
            }
        }
    }
    for (name, (f, inline, callees)) in uses {
        let residual = plan.escapes_in(f.name(), f.body());
        // A forwarding handler can mention an entire effect family. Prefer
        // the narrowest named call that explains a residual operation.
        let deferred = residual
            .intersection(&saved)
            .copied()
            .map(Sym::as_str)
            .min();
        let witness = callees
            .iter()
            .filter_map(|callee| {
                let latent = plan.latent().get(callee)?;
                let op = latent
                    .iter()
                    .map(|op| op.id)
                    .filter(|op| residual.contains(op) && saved.contains(op))
                    .map(Sym::as_str)
                    .min()?;
                Some((latent.len(), callee.as_str(), op))
            })
            .min();
        let open = residual.iter().copied().map(Sym::as_str).min();
        let explanation = match (&evidence[&f.name()], deferred, open) {
            (Evidence::Saved(op), _, _) => {
                format!("MaySuspend  continuation for {op} used as a value or captured")
            }
            (_, Some(op), _) => match witness {
                Some((_, callee, operation)) => {
                    format!("MaySuspend  {callee} can reach a saving handler for {operation}")
                }
                None => format!("MaySuspend  {op} can reach a saving handler"),
            },
            (Evidence::Opaque(owner), _, _) => format!("Unknown  opaque callback in {owner}"),
            (_, _, Some(op)) => format!("Unknown  handler for {op} supplied by caller"),
            _ if inline => "NonSuspending  direct resumption inside installed handler".into(),
            _ => "NonSuspending  no deferred or unresolved calls".into(),
        };
        writeln!(out, "suspension  {name}  {explanation}").unwrap();
    }
}
