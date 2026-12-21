//! Numeric evidence at verified erasure.
//!
//! A summary describes every direct entry, including
//! recursive backedges, and every normal return. Unknown callers erase precision.
use std::collections::{BTreeMap, BTreeSet};

use prism_common::sym::Sym;
use prism_syntax::names::ENTRY_POINT;
use serde::Serialize;

use super::builtins::Builtin;
use super::tailrec::reassoc;
use super::traverse::Visit;
use super::{Comp, Core, CoreOp, Value};
use crate::flags::Proposal;

// One tag bit and one sign bit. Only canonical immediates may lose their
// tag checks. Never narrow a heap integer on a successful comparison.
pub const TAGGED_INT_VALUE_BITS: u32 = i64::BITS - 2;
const LIMIT: i64 = 1 << TAGGED_INT_VALUE_BITS;
const MAX_ROUNDS: usize = 32;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub enum Fact {
    #[default]
    Unknown,
    Int(i64, i64),
    Buffer(i64),
}

impl Fact {
    const fn int(lo: i64, hi: i64) -> Self {
        if -LIMIT <= lo && lo <= hi && hi < LIMIT {
            Self::Int(lo, hi)
        } else {
            Self::Unknown
        }
    }

    #[must_use]
    pub const fn immediate(self) -> bool {
        matches!(self, Self::Int(..))
    }

    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Int(a, b), Self::Int(c, d)) => Self::Int(a.min(c), b.max(d)),
            (Self::Buffer(a), Self::Buffer(b)) => Self::Buffer(a.min(b)),
            _ => Self::Unknown,
        }
    }

    fn widen(self, next: Self) -> Self {
        let joined = self.join(next);
        if let (Self::Int(a, b), Self::Int(lo, hi)) = (self, joined) {
            let lower = if lo < a && lo < 0 {
                -lo.unsigned_abs().next_power_of_two().cast_signed()
            } else {
                lo
            };
            let upper = if hi > b && hi > 0 {
                hi.cast_unsigned().next_power_of_two().cast_signed()
            } else {
                hi
            };
            return Self::int(lower, upper);
        }
        joined
    }

    fn arithmetic(self, op: CoreOp, rhs: Self) -> Self {
        let (Self::Int(a, b), Self::Int(c, d)) = (self, rhs) else {
            return Self::Unknown;
        };
        match op {
            CoreOp::Add => Self::int(a + c, b + d),
            CoreOp::Sub => Self::int(a - d, b - c),
            CoreOp::Mul => {
                let bounds = [
                    a.saturating_mul(c),
                    a.saturating_mul(d),
                    b.saturating_mul(c),
                    b.saturating_mul(d),
                ];
                Self::int(*bounds.iter().min().unwrap(), *bounds.iter().max().unwrap())
            }
            _ => Self::Unknown,
        }
    }
}

#[derive(Clone, Default, Debug)]
pub struct Scope {
    enabled: bool,
    values: BTreeMap<Sym, Fact>,
    // Only the immediately preceding condition can refine a branch.
    guard: Option<(Sym, Sym, i64)>,
}

impl Scope {
    #[must_use]
    pub fn enabled() -> Self {
        Self {
            enabled: true,
            ..Self::default()
        }
    }

    pub fn insert(&mut self, x: Sym, fact: Fact) {
        self.guard = None;
        if fact == Fact::Unknown {
            self.values.remove(&x);
        } else {
            self.values.insert(x, fact);
        }
    }

    #[must_use]
    pub fn value(&self, v: &Value) -> Fact {
        if !self.enabled {
            return Fact::Unknown;
        }
        match v {
            Value::Int(n) => Fact::int(*n, *n),
            Value::Var(x) => self.values.get(x).copied().unwrap_or_default(),
            _ => Fact::Unknown,
        }
    }

    #[must_use]
    pub fn result(&self, c: &Comp) -> Fact {
        match c {
            Comp::If(_, yes, no) => self.arm_result(yes).join(self.arm_result(no)),
            Comp::Return(v) => self.value(v),
            Comp::Prim(op, x, y) => self.primitive(*op, x, y),
            Comp::StrBuiltin(Builtin::TbufNew, args) => {
                match args.first().map(|arg| self.value(arg)) {
                    Some(Fact::Int(n, _)) if n >= 0 => Fact::Buffer(n),
                    _ => Fact::Unknown,
                }
            }
            Comp::StrBuiltin(Builtin::TbufSet, args) => {
                args.first().map_or(Fact::Unknown, |arg| self.value(arg))
            }
            _ => Fact::Unknown,
        }
    }

    // A checked store returns either its updated buffer or the original.
    // Follow straight-line arms only. Nested control loses the fact.
    fn arm_result(&self, mut c: &Comp) -> Fact {
        let mut env = self.clone();
        while let Comp::Bind(head, name, next) = c {
            if matches!(head.as_ref(), Comp::If(..)) {
                return Fact::Unknown;
            }
            env.bind(*name, head);
            c = next;
        }
        if matches!(c, Comp::If(..)) {
            Fact::Unknown
        } else {
            env.result(c)
        }
    }

    #[must_use]
    pub fn proves(&self, op: CoreOp, x: &Value, y: &Value) -> bool {
        let (Fact::Int(a, b), Fact::Int(c, d)) = (self.value(x), self.value(y)) else {
            return false;
        };
        match op {
            CoreOp::Ge => a >= d,
            CoreOp::Lt => b < c,
            _ => false,
        }
    }

    #[must_use]
    pub fn primitive(&self, op: CoreOp, x: &Value, y: &Value) -> Fact {
        self.value(x).arithmetic(op, self.value(y))
    }

    #[must_use]
    pub fn in_bounds(&self, buf: &Value, index: &Value) -> bool {
        matches!((self.value(buf),self.value(index)),(Fact::Buffer(n),Fact::Int(lo,hi)) if lo>=0 && hi<n)
    }

    pub fn bind(&mut self, name: Sym, rhs: &Comp) -> Fact {
        let result = self.result(rhs);
        let guard = if let Comp::Prim(CoreOp::Lt, Value::Var(x), limit) = rhs {
            match self.value(limit) {
                Fact::Int(_, hi) if *x != name => Some((name, *x, hi)),
                _ => None,
            }
        } else {
            None
        };
        self.insert(name, result);
        self.guard = guard;
        result
    }

    #[must_use]
    pub fn then_scope(&self, test: &Value) -> Option<Self> {
        self.guarded(test, false)
    }

    // Search can jump straight to the loop ceiling instead of widening an
    // induction variable one iteration at a time. Replay only intersects.
    fn guarded(&self, test: &Value, extrapolate: bool) -> Option<Self> {
        let (guard, x, limit) = self.guard?;
        if !matches!(test,Value::Var(name) if *name==guard) {
            return None;
        }
        let Fact::Int(lo, hi) = *self.values.get(&x)? else {
            return None;
        };
        let mut next = self.clone();
        next.insert(
            x,
            Fact::int(
                lo,
                if extrapolate {
                    limit - 1
                } else {
                    hi.min(limit - 1)
                },
            ),
        );
        Some(next)
    }
}

type Entries = BTreeMap<Sym, Vec<Fact>>;
#[derive(Default, PartialEq, Eq, Clone)]
struct Summary {
    inputs: Entries,
    outputs: BTreeMap<Sym, Fact>,
}

impl Summary {
    fn enter(&mut self, name: Sym, args: Vec<Fact>) {
        self.inputs
            .entry(name)
            .and_modify(|old| {
                for (slot, fact) in old.iter_mut().zip(&args) {
                    *slot = slot.join(*fact);
                }
            })
            .or_insert(args);
    }

    fn finish(&mut self, name: Sym, result: Fact) {
        self.outputs
            .entry(name)
            .and_modify(|old| *old = old.join(result))
            .or_insert(result);
    }
}

// A closure or unsupported control context has no statically known entry
// environment. Treat every call there as unrestricted, even in dead code.
#[derive(Default)]
struct Escape {
    open: BTreeSet<Sym>,
}

// Follow exactly the direct calls modelled by step. A nested expression
// can hide unknown calls without invalidating its entire continuation.
impl Escape {
    fn scan(&mut self, body: &Comp) {
        let mut work = vec![body];
        while let Some(c) = work.pop() {
            let head = match c {
                Comp::If(test, yes, no) => {
                    self.walk_value(test);
                    work.extend([yes.as_ref(), no.as_ref()]);
                    continue;
                }
                Comp::Bind(head, _, rest) => {
                    work.push(rest);
                    head.as_ref()
                }
                _ => c,
            };
            if let Comp::Call(_, args) = head {
                for arg in args {
                    self.walk_value(arg);
                }
            } else {
                self.walk_comp(head);
            }
        }
    }
}

impl Visit for Escape {
    fn value(&mut self, v: &Value) -> bool {
        if let Value::Var(x) = v {
            self.open.insert(*x);
        }
        true
    }
    fn comp(&mut self, c: &Comp) -> bool {
        if let Comp::Call(f, _) = c {
            self.open.insert(*f);
        }
        true
    }
}

struct Body<'a> {
    params: &'a [Sym],
    body: Comp,
}
struct Equations<'a> {
    roots: Entries,
    bodies: BTreeMap<Sym, Body<'a>>,
}

impl<'a> Equations<'a> {
    fn new(core: &'a Core) -> Self {
        let mut escape = Escape::default();
        let mut bodies = BTreeMap::new();
        for f in &core.fns {
            let body = reassoc(&f.body);
            escape.scan(&body);
            bodies.insert(
                f.name,
                Body {
                    params: &f.params,
                    body,
                },
            );
        }
        let roots = core
            .fns
            .iter()
            .filter(|f| {
                f.name.as_str() == ENTRY_POINT
                    || f.params.is_empty()
                    || escape.open.contains(&f.name)
            })
            .map(|f| (f.name, vec![Fact::Unknown; f.params.len()]))
            .collect();
        Self { roots, bodies }
    }

    // Unlike a structural walk, a call with no known returning path ends
    // this path. A new return wakes the continuation on the next round.
    fn step(&self, prev: &Summary, extrapolate: bool) -> Summary {
        let mut out = Summary {
            inputs: self.roots.clone(),
            ..Summary::default()
        };
        for (&owner, args) in &prev.inputs {
            let Some(f) = self.bodies.get(&owner) else {
                out.finish(owner, Fact::Unknown);
                continue;
            };
            let mut env = Scope::enabled();
            for (&x, &fact) in f.params.iter().zip(args) {
                env.insert(x, fact);
            }
            let mut work = vec![(&f.body, env)];
            while let Some((mut c, mut scope)) = work.pop() {
                loop {
                    if let Comp::If(test, yes, no) = c {
                        work.push((
                            yes,
                            scope
                                .guarded(test, extrapolate)
                                .unwrap_or_else(|| scope.clone()),
                        ));
                        c = no;
                        continue;
                    }
                    let (head, rest) = match c {
                        Comp::Bind(m, x, n) => (&**m, Some((*x, &**n))),
                        _ => (c, None),
                    };
                    let result = if let Comp::Call(name, values) = head {
                        out.enter(*name, values.iter().map(|v| scope.value(v)).collect());
                        let Some(&returned) = prev.outputs.get(name) else {
                            break;
                        };
                        returned
                    } else {
                        scope.result(head)
                    };
                    let Some((x, n)) = rest else {
                        out.finish(owner, result);
                        break;
                    };
                    if matches!(head, Comp::Call(..)) {
                        scope.insert(x, result);
                    } else {
                        scope.bind(x, head);
                    }
                    c = n;
                }
            }
        }
        out
    }

    fn solve(&self) -> Option<Summary> {
        let mut state = Summary::default();
        for round in 0..MAX_ROUNDS {
            let mut next = self.step(&state, true);
            for (name, args) in &mut next.inputs {
                if let Some(old) = state.inputs.get(name) {
                    for (arg, &before) in args.iter_mut().zip(old) {
                        // An unrelated unbounded counter must not exhaust
                        // the solver before stable loop facts can be checked.
                        let widened = before.widen(*arg);
                        *arg = if round >= MAX_ROUNDS / 2 && widened != before {
                            Fact::Unknown
                        } else {
                            widened
                        };
                    }
                }
            }
            if next == state {
                return Some(state);
            }
            state = next;
        }
        None
    }

    // Replay all edges without widening. No search decision authorizes
    // an entry that fails to cover its seeds or a recursive predecessor.
    fn valid(&self, proposed: &Summary) -> bool {
        let edges = self.step(proposed, false);
        let covers = |a: Fact, b: Fact| a.join(b) == a;
        edges.inputs.iter().all(|(name, actual)| {
            proposed.inputs.get(name).is_some_and(|args| {
                args.len() == actual.len() && args.iter().zip(actual).all(|(&a, &b)| covers(a, b))
            })
        }) && edges
            .outputs
            .iter()
            .all(|(name, &b)| proposed.outputs.get(name).is_some_and(|&a| covers(a, b)))
    }
}

// No proposal means that even local specialization stays off. A round
// budget exhaustion is ordinary lack of information, never a refusal.
pub(super) fn certify(core: &Core, mode: Proposal) -> Result<Option<Entries>, ()> {
    if mode == Proposal::Disable {
        return Ok(None);
    }
    let eq = Equations::new(core);
    let Some(mut state) = eq.solve() else {
        return Ok(None);
    };
    #[cfg(feature = "test-hooks")]
    if mode == Proposal::Refuse {
        state.inputs.clear();
    }
    if !eq.valid(&state) {
        return Err(());
    }
    state.inputs.retain(|name, args| {
        eq.bodies.contains_key(name) && args.iter().any(|x| *x != Fact::Unknown)
    });
    Ok(Some(state.inputs))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::CoreFn;

    fn function(name: &str, params: &[&str], body: Comp) -> CoreFn {
        CoreFn {
            name: name.into(),
            params: params.iter().map(|x| Sym::new(x)).collect(),
            dict_arity: 0,
            body,
        }
    }

    fn bind(head: Comp, x: &str, body: Comp) -> Comp {
        Comp::Bind(Box::new(head), x.into(), Box::new(body))
    }

    fn induction() -> Core {
        let index = Value::Var("i".into());
        let next = bind(
            Comp::Prim(CoreOp::Add, index.clone(), Value::Int(1)),
            "next",
            Comp::Call("loop".into(), vec![Value::Var("next".into())]),
        );
        let test = Comp::Prim(CoreOp::Lt, index.clone(), Value::Int(13));
        let body = bind(
            test,
            "go",
            Comp::If(
                Value::Var("go".into()),
                Box::new(next),
                Box::new(Comp::Return(index)),
            ),
        );
        Core {
            fns: vec![
                function(
                    ENTRY_POINT,
                    &[],
                    Comp::Call("loop".into(), vec![Value::Int(0)]),
                ),
                function("loop", &["i"], body),
            ],
        }
    }

    #[test]
    fn rejects_invalid_seed_backedge_and_return() {
        let core = induction();
        let eq = Equations::new(&core);
        let solution = eq.solve().unwrap();
        let key = Sym::new("loop");
        assert!(eq.valid(&solution));
        assert!(solution.inputs[&key][0].immediate());
        for bad in [Fact::Int(1, 13), Fact::Int(0, 12), Fact::Buffer(13)] {
            let mut forged = solution.clone();
            forged.inputs.insert(key, vec![bad]);
            assert!(!eq.valid(&forged));
        }
        let mut forged = solution;
        forged.outputs.insert(key, Fact::Int(0, 0));
        assert!(!eq.valid(&forged));
    }

    #[test]
    fn escaping_entry_cannot_rely_on_known_direct_calls() {
        let mut core = induction();
        core.fns.push(function(
            "escape",
            &[],
            Comp::Return(Value::Var("loop".into())),
        ));
        assert!(!certify(&core, Proposal::Strict)
            .unwrap()
            .unwrap()
            .contains_key(&Sym::new("loop")));
    }

    #[test]
    fn hidden_call_opens_only_its_target() {
        let mut core = induction();
        let hidden = Comp::Call("other".into(), vec![Value::Int(100)]);
        core.fns.push(function(
            "other",
            &["n"],
            Comp::Return(Value::Var("n".into())),
        ));
        let main = &mut core.fns[0];
        main.body = bind(
            Comp::Return(Value::Thunk(Box::new(hidden))),
            "deferred",
            bind(
                Comp::Call("other".into(), vec![Value::Int(0)]),
                "observed",
                main.body.clone(),
            ),
        );
        let entries = certify(&core, Proposal::Strict).unwrap().unwrap();
        assert!(entries[&Sym::new("loop")][0].immediate());
        assert!(!entries.contains_key(&Sym::new("other")));
    }

    #[test]
    fn index_proof_requires_both_ends_and_preserves_shadowing() {
        let mut env = Scope::enabled();
        let buf = Value::Var("buf".into());
        let index = Value::Var("i".into());
        env.insert("buf".into(), Fact::Buffer(4));
        env.insert("i".into(), Fact::Int(0, 4));
        assert!(!env.in_bounds(&buf, &index));
        env.bind(
            "ok".into(),
            &Comp::Prim(CoreOp::Lt, index.clone(), Value::Int(4)),
        );
        let mut inside = env.then_scope(&Value::Var("ok".into())).unwrap();
        assert!(inside.in_bounds(&buf, &index));
        assert!(inside.proves(CoreOp::Ge, &index, &Value::Int(0)));
        assert!(inside.proves(CoreOp::Lt, &index, &Value::Int(4)));
        assert!(!env.proves(CoreOp::Lt, &index, &Value::Int(4)));
        assert!(!env.in_bounds(&buf, &index));
        inside.insert("i".into(), Fact::Unknown);
        assert!(!inside.in_bounds(&buf, &index));
        assert!(!inside.proves(CoreOp::Ge, &index, &Value::Int(0)));
        for i in [-1, 4] {
            assert!(!env.in_bounds(&buf, &Value::Int(i)));
        }
        env.insert("buf".into(), Fact::Buffer(0));
        assert!(!env.in_bounds(&buf, &Value::Int(0)));
    }

    #[test]
    fn arithmetic_never_silently_wraps() {
        let top = Fact::Int(LIMIT - 1, LIMIT - 1);
        let bottom = Fact::Int(-LIMIT, -LIMIT);
        let one = Fact::Int(1, 1);
        assert_eq!(top.arithmetic(CoreOp::Add, one), Fact::Unknown);
        assert_eq!(bottom.arithmetic(CoreOp::Sub, one), Fact::Unknown);
        assert_eq!(bottom.arithmetic(CoreOp::Mul, top), Fact::Unknown);
        assert_eq!(
            Fact::Int(-3, 4).arithmetic(CoreOp::Mul, Fact::Int(-2, 1)),
            Fact::Int(-8, 6)
        );
    }
}
