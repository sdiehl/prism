//! Handler evidence shared by value, accumulator and early-return scopes.

use super::{
    names, BTreeMap, CoreType, Sym, Threader, TypedBinder, TypedComp, TypedHandler, TypedValue,
    TypedValueKind,
};

/// A clause's actual lambda determines its local type. Keep the evidence
/// binder and its implementation together until the handled body is ready.
pub(super) struct Evidence {
    binder: TypedBinder,
    thunk: TypedValue,
}

impl Evidence {
    pub(super) fn bind(self, body: TypedComp) -> TypedComp {
        let head = Threader::returning(self.thunk, self.binder.ty().clone());
        Threader::bind(head, self.binder, body)
    }

    /// The first clause must be the outermost binding.
    pub(super) fn install(clauses: Vec<Self>, body: TypedComp) -> TypedComp {
        clauses
            .into_iter()
            .rev()
            .fold(body, |tail, clause| clause.bind(tail))
    }
}

impl Threader<'_> {
    pub(super) fn clause_evidence(&mut self, name: Sym, lam: TypedComp) -> Evidence {
        let ty = CoreType::Thunk(Box::new(lam.sig().clone()));
        self.evidence_types.insert(name, ty.clone());
        Evidence {
            binder: TypedBinder::new(name, ty.clone()),
            thunk: TypedValue::new(ty, TypedValueKind::Thunk(Box::new(lam))),
        }
    }

    /// Only the handled body sees this replacement. The already constructed
    /// clause still forwards through the enclosing evidence.
    pub(super) fn forwarding_evidence(
        &mut self,
        evs: &BTreeMap<Sym, Sym>,
        op: Sym,
        lam: TypedComp,
    ) -> (Evidence, BTreeMap<Sym, Sym>) {
        let name = self.mint("ev");
        let evidence = self.clause_evidence(name, lam);
        self.shadow(evs, op, name);
        let mut under = evs.clone();
        under.insert(op, name);
        (evidence, under)
    }

    /// The evidence map a handle's body threads under: each clause's
    /// operation bound to the evidence this handle provides for it. That is
    /// the canonical `ev@<id>` the producers expect, unless the scope already
    /// binds evidence under that name: a handle's binders join the one
    /// sequence its function lowers to, so reusing a name the scope holds
    /// would capture every later reference the scope makes to its own
    /// evidence, and such a handle binds a fresh name instead.
    ///
    /// A handle whose operation the scope carries no evidence for is the
    /// origin of that operation's evidence: nothing outside it performs the
    /// operation, so no enclosing binder answers it. It takes the canonical
    /// name, which is exactly what a producer called under it expects.
    pub(super) fn handle_evidence(
        &mut self,
        evs: &BTreeMap<Sym, Sym>,
        clauses: &TypedHandler,
    ) -> Option<BTreeMap<Sym, Sym>> {
        let mut out = evs.clone();
        for clause in clauses.arms() {
            let canonical = if let Some(canonical) = evs.get(&clause.name()).copied() {
                canonical
            } else {
                let id = self.ids.id(clause.name());
                let Some(name) = id.map(|id| Sym::from(names::ev(id))) else {
                    return self.bail(format!(
                        "a handle of `{}`, for which this scope holds no evidence",
                        clause.name().as_str()
                    ));
                };
                out.insert(clause.name(), name);
                name
            };
            if self.evidence_types.contains_key(&canonical) {
                let fresh = self.mint("ev");
                self.shadow(evs, clause.name(), fresh);
                out.insert(clause.name(), fresh);
            }
        }
        Some(out)
    }

    /// Record that `inner`, a handle's evidence for `op`, hides the evidence
    /// `evs` already holds for it, so a mask under the handle can reach past.
    fn shadow(&mut self, evs: &BTreeMap<Sym, Sym>, op: Sym, inner: Sym) {
        if let Some(outer) = evs.get(&op) {
            self.shadows.insert(inner, *outer);
        }
    }

    /// The evidence map a mask's body threads under: each masked operation
    /// bound to the evidence its innermost handler hides, so the body's
    /// performs reach the next handler out, which is what a mask means.
    /// Both handlers are then fixed binders in scope and the mask itself
    /// lowers to nothing. A masked operation whose hidden evidence this scope
    /// cannot name, because the handler it skips lies outside the function, or
    /// one this scope does not thread at all, is not resolved here.
    pub(super) fn masked_evidence(
        &mut self,
        evs: &BTreeMap<Sym, Sym>,
        masked: &[Sym],
    ) -> Option<BTreeMap<Sym, Sym>> {
        let mut out = evs.clone();
        for op in masked {
            let Some(outer) = evs.get(op).and_then(|ev| self.shadows.get(ev)).copied() else {
                return self.bail(format!(
                    "a mask of `{}` whose skipped handler this scope does not hold",
                    op.as_str()
                ));
            };
            out.insert(*op, outer);
        }
        Some(out)
    }
}
