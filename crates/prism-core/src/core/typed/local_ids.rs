//! Assign distinct local identities before each optimizer stage. Keep the
//! elaborated artifact intact for content hashing, diagnostics and tooling.

use std::collections::BTreeSet;

use imbl::OrdMap;
use prism_common::sym::Sym;
use prism_syntax::names::{LocalIds, WILD};

use super::traverse::{Rewrite, Visit};
use super::{on_core_stack, TypedBinder, UncheckedTypedCore};

/// Uniquify local declarations in lexical order.
///
/// Rebuild only functions with collisions. The result still needs verification.
#[must_use]
pub fn uniquify<P>(core: UncheckedTypedCore<P>) -> UncheckedTypedCore<P> {
    on_core_stack(|| {
        let mut functions = core.into_functions();
        let globals = functions.iter().map(|f| f.name).collect::<BTreeSet<_>>();
        for function in &mut functions {
            let mut scan = Collisions {
                globals: &globals,
                ids: LocalIds::default(),
                repeated: BTreeSet::new(),
            };
            scan.walk_function(function);
            if !scan.repeated.is_empty() {
                let mut rename = Rename {
                    scan,
                    seen: BTreeSet::new(),
                };
                *function = rename.function(function, &OrdMap::new());
            }
        }
        UncheckedTypedCore::new(functions)
    })
}

struct Collisions<'a> {
    globals: &'a BTreeSet<Sym>,
    ids: LocalIds,
    repeated: BTreeSet<Sym>,
}

impl Visit for Collisions<'_> {
    fn enter_scope(&mut self, binders: &[&TypedBinder]) {
        for binder in binders {
            let name = binder.name();
            if !self.ids.reserve(name) || self.globals.contains(&name) {
                self.repeated.insert(name);
            }
        }
    }
}

struct Rename<'a> {
    scan: Collisions<'a>,
    seen: BTreeSet<Sym>,
}

impl Rewrite for Rename<'_> {
    type Ctx = OrdMap<Sym, Sym>;

    fn scope_context<'a>(
        &mut self,
        cx: &Self::Ctx,
        binders: impl Iterator<Item = &'a TypedBinder>,
    ) -> Option<Self::Ctx> {
        let mut next = None;
        for binder in binders {
            let name = binder.name();
            if name.as_str() != WILD
                && self.scan.repeated.contains(&name)
                && (self.scan.globals.contains(&name) || !self.seen.insert(name))
            {
                let mut fresh = self.scan.ids.fresh();
                while self.scan.globals.contains(&fresh) {
                    fresh = self.scan.ids.fresh();
                }
                next.get_or_insert_with(|| cx.clone()).insert(name, fresh);
            }
        }
        next
    }

    fn local_name(&mut self, name: Sym, cx: &Self::Ctx) -> Sym {
        cx.get(&name).copied().unwrap_or(name)
    }
}
