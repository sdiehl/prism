//! Handler sites and row propagation for the cell rewrite.

use super::{
    map_rows_ty, peel, walk, BTreeMap, BTreeSet, CoreInstantiation, CoreQuantifier, CoreType,
    EffRow, Reifier, Sym, TypedBinder, TypedComp, TypedCompKind, TypedCoreFn, TypedHandleOp,
    TypedValue, TypedValueKind, VerifyEnv,
};
use crate::core::typed::traverse::Visit;

/// A handler can drive a cell without forcing a named parameter.
#[derive(Default)]
pub(in super::super) struct DriverSites {
    pub(in super::super) cells: BTreeMap<Sym, BTreeSet<usize>>,
    pub(in super::super) driven: BTreeMap<Sym, BTreeSet<usize>>,
    installed: BTreeMap<Sym, BTreeSet<Sym>>,
}

impl DriverSites {
    pub(in super::super) fn collect(
        fns: &[TypedCoreFn],
        reified: &BTreeSet<Sym>,
        flow: &super::ThunkFlow,
    ) -> Self {
        let mut sites = Self::default();
        if !reified.is_empty() {
            for function in fns {
                Handlers {
                    function,
                    reified,
                    sites: &mut sites,
                }
                .walk_comp(function.body());
            }
            sites.cells.clone_from(&sites.driven);
            for (name, params) in &flow.param {
                for (position, sig) in params.iter().enumerate() {
                    if sig.iter().any(|op| reified.contains(&op.id)) {
                        sites.cells.entry(*name).or_default().insert(position);
                    }
                }
            }
        }
        sites
    }

    /// Reserve a position before instantiation. At a direct reader the
    /// declared type may still require settling the callback first.
    pub(in super::super) fn may_carry(&self, name: Sym, position: usize) -> bool {
        self.cells
            .get(&name)
            .is_some_and(|positions| positions.contains(&position))
    }

    pub(in super::super) fn handles(&self, function: Sym, ops: &BTreeSet<Sym>) -> bool {
        self.installed
            .get(&function)
            .is_some_and(|installed| !installed.is_disjoint(ops))
    }
}

struct Handlers<'a> {
    function: &'a TypedCoreFn,
    reified: &'a BTreeSet<Sym>,
    sites: &'a mut DriverSites,
}

impl Visit for Handlers<'_> {
    fn comp(&mut self, comp: &TypedComp) -> bool {
        if let TypedCompKind::Handle { body, ops, .. } = comp.kind() {
            let owner = self.function.name();
            let installed = self.sites.installed.entry(owner).or_default();
            installed.extend(ops.arms().iter().map(TypedHandleOp::name));
            if ops
                .arms()
                .iter()
                .any(|arm| self.reified.contains(&arm.name()))
            {
                if let Some(index) = forced_position(body, self.function.params()) {
                    self.sites.driven.entry(owner).or_default().insert(index);
                }
            }
        }
        true
    }
}

/// Direct callbacks share the enclosing ambient. A lambda that answers
/// with cells runs at the island row instead, so building it (for example
/// as a dictionary method) must not charge its caller for the cell driver.
struct AmbientCalls<'a> {
    effects: &'a BTreeSet<Sym>,
    caller: Sym,
    callers: &'a mut BTreeMap<Sym, BTreeSet<Sym>>,
}

impl Visit for AmbientCalls<'_> {
    fn comp(&mut self, comp: &TypedComp) -> bool {
        match comp.kind() {
            TypedCompKind::Lam(..) => {
                return !Reifier::thunk_body_row(comp.sig())
                    .labels()
                    .into_iter()
                    .any(|label| self.effects.contains(&label.name))
            }
            TypedCompKind::Call { callee, .. } => {
                self.callers.entry(*callee).or_default().insert(self.caller);
            }
            _ => {}
        }
        true
    }
}

pub(in super::super) fn extend_callers<'a>(
    candidates: impl Iterator<Item = &'a TypedCoreFn>,
    effects: &BTreeSet<Sym>,
    extending: &mut BTreeSet<Sym>,
) {
    let mut callers = BTreeMap::new();
    for f in candidates {
        if !extending.contains(&f.name()) {
            AmbientCalls {
                caller: f.name(),
                effects,
                callers: &mut callers,
            }
            .walk_comp(f.body());
        }
    }
    let mut pending: Vec<_> = extending.iter().copied().collect();
    while let Some(callee) = pending.pop() {
        if let Some(incoming) = callers.remove(&callee) {
            for caller in incoming {
                if extending.insert(caller) {
                    pending.push(caller);
                }
            }
        }
    }
}

/// A row variable is local to its declaring function.
type RowSlot = (Sym, Sym);

#[derive(Default)]
struct RowFlow {
    edges: BTreeMap<RowSlot, BTreeSet<RowSlot>>,
    pending: Vec<(RowSlot, Sym)>,
}

impl RowFlow {
    /// Each effect crosses a slot once. A handler blocks just the labels
    /// it consumes, even when other labels travel around the same cycle.
    fn propagate(
        mut self,
        consumed: &BTreeMap<Sym, BTreeMap<Sym, BTreeSet<Sym>>>,
    ) -> BTreeMap<Sym, BTreeSet<Sym>> {
        let mut seen = BTreeSet::new();
        let mut out: BTreeMap<Sym, BTreeSet<Sym>> = BTreeMap::new();
        while let Some((slot @ (callee, var), effect)) = self.pending.pop() {
            if !seen.insert((slot, effect))
                || consumed
                    .get(&callee)
                    .and_then(|own| own.get(&var))
                    .is_some_and(|labels| labels.contains(&effect))
            {
                continue;
            }
            out.entry(callee).or_default().insert(var);
            if let Some(next) = self.edges.get(&slot) {
                self.pending.extend(next.iter().map(|to| (*to, effect)));
            }
        }
        out
    }
}

struct RowCalls<'a> {
    caller: Sym,
    quantifiers: &'a BTreeMap<Sym, &'a [CoreQuantifier]>,
    effects: &'a BTreeSet<Sym>,
    flow: &'a mut RowFlow,
}

impl Visit for RowCalls<'_> {
    fn comp(&mut self, comp: &TypedComp) -> bool {
        if let TypedCompKind::Call {
            callee,
            instantiation,
            ..
        } = comp.kind()
        {
            let declared = self.quantifiers.get(callee).copied().unwrap_or_default();
            for (quantifier, bound) in declared.iter().zip(instantiation) {
                let (CoreQuantifier::Row(var), CoreInstantiation::Row(row)) = (quantifier, bound)
                else {
                    continue;
                };
                let to = (*callee, *var);
                for label in row.labels() {
                    if self.effects.contains(&label.name) {
                        self.flow.pending.push((to, label.name));
                    }
                }
                if let EffRow::Var(tail) = row.tail() {
                    self.flow
                        .edges
                        .entry((self.caller, *tail))
                        .or_default()
                        .insert(to);
                }
            }
        }
        true
    }
}

/// The row quantifiers of each function some call instantiates at a row a
/// reified effect reaches: one naming such an effect, or one tailed by a
/// reifying quantifier of the caller, less the effects the callee's own
/// drivers consume on that quantifier where that consumption is bounded
/// (see [`consumed_on_quantifiers`]). A value typed over such a quantifier
/// is cells whatever its declaration spells, since the declaration is read
/// at every instantiation.
pub(in super::super) fn reifying_quantifiers(
    fns: &[TypedCoreFn],
    effects: &BTreeSet<Sym>,
    env: &VerifyEnv,
) -> BTreeMap<Sym, BTreeSet<Sym>> {
    let quantifiers: BTreeMap<Sym, &[CoreQuantifier]> = fns
        .iter()
        .map(|f| (f.name(), f.sig().quantifiers()))
        .collect();
    let consumed: BTreeMap<Sym, BTreeMap<Sym, BTreeSet<Sym>>> = fns
        .iter()
        .map(|f| (f.name(), consumed_on_quantifiers(f, env)))
        .collect();
    let mut flow = RowFlow::default();
    for f in fns {
        RowCalls {
            caller: f.name(),
            quantifiers: &quantifiers,
            effects,
            flow: &mut flow,
        }
        .walk_comp(f.body());
    }
    flow.propagate(&consumed)
}

/// The effects the reified operations belong to, by name.
pub(in super::super) fn reified_effects(reified: &BTreeSet<Sym>, env: &VerifyEnv) -> BTreeSet<Sym> {
    reified
        .iter()
        .filter_map(|op| env.operation(*op))
        .map(|operation| operation.effect().name)
        .collect()
}

/// The effects the handles in `f` answer on each of its row quantifiers,
/// where nothing else `f` reads over the quantifier reaches it from a
/// caller: a handle whose body row is tailed by the quantifier answers its
/// clauses' effects out of whatever that quantifier is instantiated at, so
/// the caller's instantiation need not make the quantifier reifying. That
/// holds only while every value `f` reads over the quantifier is a parameter
/// that handle forces, once, inside its own body, and while `f`'s result is
/// not typed over the quantifier. A parameter read past the handle or beside
/// it, a forced one read a second time, or one forced by another handle
/// answering other effects, arrives at the row its caller built it at, cells
/// where that row names the effect, and reading it as direct code returned a
/// heap cell as a word; such a handle consumes nothing.
fn consumed_on_quantifiers(f: &TypedCoreFn, env: &VerifyEnv) -> BTreeMap<Sym, BTreeSet<Sym>> {
    let params: BTreeSet<Sym> = f.params().iter().map(TypedBinder::name).collect();
    // A name bound by returning a parameter, or another such name, reads as
    // that parameter; the bind that introduces it is not a read of it.
    let mut aliases: BTreeMap<Sym, Sym> = BTreeMap::new();
    let mut introductions: BTreeMap<Sym, usize> = BTreeMap::new();
    let mut pending = vec![f.body()];
    while let Some(comp) = pending.pop() {
        if let TypedCompKind::Bind(head, binder, _) = comp.kind() {
            if let TypedCompKind::Return(value) = head.kind() {
                if let TypedValueKind::Var { name, .. } = &peel(value).kind {
                    let root = *aliases.get(name).unwrap_or(name);
                    if params.contains(&root) {
                        aliases.insert(binder.name(), root);
                        *introductions.entry(root).or_default() += 1;
                    }
                }
            }
        }
        walk::each_subterm(comp, &mut |child| pending.push(child));
    }
    let mut uses: BTreeMap<Sym, usize> = BTreeMap::new();
    walk::each_var(f.body(), &mut |value| {
        if let TypedValueKind::Var { name, .. } = &value.kind {
            *uses.entry(*aliases.get(name).unwrap_or(name)).or_default() += 1;
        }
    });
    let reads = |name: Sym| {
        uses.get(&name).copied().unwrap_or(0) - introductions.get(&name).copied().unwrap_or(0)
    };
    let bounded = |quantifier: Sym, forced: &BTreeSet<usize>| {
        !mentions_row_var(f.sig().body().result(), quantifier)
            && f.params().iter().enumerate().all(|(i, param)| {
                !mentions_row_var(param.ty(), quantifier)
                    || (forced.contains(&i) && reads(param.name()) == 1)
            })
    };
    let mut out: BTreeMap<Sym, BTreeSet<Sym>> = BTreeMap::new();
    let mut pending = vec![f.body()];
    while let Some(comp) = pending.pop() {
        if let TypedCompKind::Handle { body, ops, .. } = comp.kind() {
            if let EffRow::Var(quantifier) = body.sig().effects().tail() {
                if bounded(*quantifier, &forced_within(body, f.params())) {
                    out.entry(*quantifier).or_default().extend(
                        ops.arms()
                            .iter()
                            .filter_map(|arm| env.operation(arm.name()))
                            .map(|operation| operation.effect().name),
                    );
                }
            }
        }
        walk::each_subterm(comp, &mut |child| pending.push(child));
    }
    out
}

/// Whether any row in a type, the rows of the data it names included, is
/// tailed by the variable.
fn mentions_row_var(ty: &CoreType, quantifier: Sym) -> bool {
    let seen = std::cell::Cell::new(false);
    map_rows_ty(ty, &|row| {
        if matches!(row.tail(), EffRow::Var(v) if *v == quantifier) {
            seen.set(true);
        }
        row.clone()
    });
    seen.get()
}

/// The positions of the parameters a handle body forces: the body itself,
/// or the body of a handle nested in it.
fn forced_within(body: &TypedComp, params: &[TypedBinder]) -> BTreeSet<usize> {
    let position = |body: &TypedComp| forced_position(body, params);
    let mut out: BTreeSet<usize> = position(body).into_iter().collect();
    let mut pending = vec![body];
    while let Some(comp) = pending.pop() {
        if let TypedCompKind::Handle { body, .. } = comp.kind() {
            out.extend(position(body));
        }
        walk::each_subterm(comp, &mut |child| pending.push(child));
    }
    out
}

fn forced_position(body: &TypedComp, params: &[TypedBinder]) -> Option<usize> {
    let name = forced_name(body)?;
    params.iter().position(|p| p.name() == name)
}

/// The name a handle body forces, through the names it binds by returning
/// another name.
fn forced_name(mut body: &TypedComp) -> Option<Sym> {
    let named = |value: &TypedValue, aliases: &BTreeMap<Sym, Sym>| match &peel(value).kind {
        TypedValueKind::Var { name, .. } => Some(*aliases.get(name).unwrap_or(name)),
        _ => None,
    };
    let mut aliases = BTreeMap::new();
    loop {
        match body.kind() {
            TypedCompKind::Bind(head, binder, tail) => {
                if let TypedCompKind::Return(value) = head.kind() {
                    if let Some(name) = named(value, &aliases) {
                        aliases.insert(binder.name(), name);
                    }
                }
                body = tail;
            }
            TypedCompKind::App { callee, .. } => body = callee,
            TypedCompKind::Force(thunk) => return named(thunk, &aliases),
            _ => return None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::typed::CompSig;
    use crate::types::Type;

    const DEEP_BINDS: usize = 50_000;

    #[test]
    fn cyclic_row_flow_stops_only_consumed_labels() {
        let row = Sym::new("r");
        let a = (Sym::new("a"), row);
        let b = (Sym::new("b"), row);
        let c = (Sym::new("c"), row);
        let read = Sym::new("Read");
        let write = Sym::new("Write");
        let consumed = BTreeMap::from([(b.0, BTreeMap::from([(row, BTreeSet::from([read]))]))]);
        let cycle = || RowFlow {
            edges: BTreeMap::from([
                (a, BTreeSet::from([b])),
                (b, BTreeSet::from([c])),
                (c, BTreeSet::from([a])),
            ]),
            ..RowFlow::default()
        };
        let mut flow = cycle();
        flow.pending.push((a, read));
        assert_eq!(
            flow.propagate(&consumed),
            BTreeMap::from([(a.0, BTreeSet::from([row]))])
        );
        let mut cycle = cycle();
        cycle.pending.extend([(a, read), (a, write)]);
        assert_eq!(
            cycle.propagate(&consumed),
            [a, b, c]
                .map(|(name, var)| (name, BTreeSet::from([var])))
                .into()
        );
    }

    #[test]
    fn forced_name_follows_deep_binds() {
        let sig = CompSig::new(CoreType::Source(Type::Unit), EffRow::Empty);
        let ty = CoreType::Thunk(Box::new(sig.clone()));
        let name = Sym::new("thunk");
        let alias = Sym::new("alias");
        let var = |name| {
            TypedValue::new(
                ty.clone(),
                TypedValueKind::Var {
                    name,
                    instantiation: Vec::new(),
                },
            )
        };
        let mut body = TypedComp::new(sig.clone(), TypedCompKind::Force(var(alias)));
        for _ in 0..DEEP_BINDS {
            let head = TypedComp::new(
                sig.clone(),
                TypedCompKind::Return(TypedValue::new(
                    CoreType::Source(Type::Unit),
                    TypedValueKind::Unit,
                )),
            );
            body = TypedComp::new(
                sig.clone(),
                TypedCompKind::Bind(
                    Box::new(head),
                    TypedBinder::new(Sym::new("ignored"), CoreType::Source(Type::Unit)),
                    Box::new(body),
                ),
            );
        }
        let head = TypedComp::new(
            CompSig::new(ty.clone(), EffRow::Empty),
            TypedCompKind::Return(var(name)),
        );
        let mut body = TypedComp::new(
            sig,
            TypedCompKind::Bind(Box::new(head), TypedBinder::new(alias, ty), Box::new(body)),
        );
        let found = forced_name(&body);
        // Dismantle the synthetic spine on the same small stack.
        while let TypedCompKind::Bind(_, _, tail) = body.kind {
            body = *tail;
        }
        assert_eq!(found, Some(name));
    }
}
