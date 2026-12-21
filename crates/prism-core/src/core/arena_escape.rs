//! Result reachability on the final ownership-checked program. A region
//! allocation is observable after exit only through the returned graph.
//!
//! Keep field paths through immutable construction and substitute parameters
//! at known calls. An unresolved edge can never justify bypassing promotion.
use super::builtins::Builtin;
use super::traverse::Visit;
use super::{fv, reachable_fns, scc_groups, Comp, Core, CorePat, Value};
use crate::flags::Proposal;
use prism_common::sym::Sym;
use prism_common::worklist::{Descend, Stack, Stk};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

// Bound expansion when a helper duplicates its argument in a shared DAG.
const MAX_PATHS: usize = 64;
const MAX_DEPTH: usize = 32;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Path {
    // None denotes an allocation inside the function.
    parameter: Option<usize>,
    fields: Vec<usize>,
}

#[derive(Clone, Debug, Serialize)]
enum Escape {
    Never,
    ViaResult(BTreeSet<Path>),
    Unknown(&'static str),
}

impl Escape {
    fn source(parameter: Option<usize>) -> Self {
        Self::ViaResult(BTreeSet::from([Path {
            parameter,
            fields: Vec::new(),
        }]))
    }

    fn join(self, other: Self) -> Self {
        match (self, other) {
            (u @ Self::Unknown(_), _) | (_, u @ Self::Unknown(_)) => u,
            (Self::Never, v) | (v, Self::Never) => v,
            (Self::ViaResult(mut a), Self::ViaResult(b)) => {
                a.extend(b);
                if a.len() > MAX_PATHS {
                    Self::Unknown("path budget")
                } else {
                    Self::ViaResult(a)
                }
            }
        }
    }

    fn under(self, prefix: &[usize]) -> Self {
        let Self::ViaResult(paths) = self else {
            return self;
        };
        if paths
            .iter()
            .any(|p| p.fields.len() + prefix.len() > MAX_DEPTH)
        {
            return Self::Unknown("path depth");
        }
        Self::ViaResult(
            paths
                .into_iter()
                .map(|mut p| {
                    p.fields.splice(..0, prefix.iter().copied());
                    p
                })
                .collect(),
        )
    }

    fn apply(&self, args: &[Value], env: &Env) -> Self {
        let Self::ViaResult(paths) = self else {
            return self.clone();
        };
        let mut out = Self::Never;
        for path in paths {
            let actual = match path.parameter {
                None => Self::source(None),
                Some(i) => match args.get(i) {
                    Some(v) => value(v, env),
                    None => return Self::Unknown("partial call"),
                },
            };
            out = out.join(actual.under(&path.fields));
        }
        out
    }
}

#[derive(Clone, Default)]
struct Env {
    values: BTreeMap<Sym, Escape>,
    closed: BTreeMap<Sym, (usize, Escape)>,
}

impl Env {
    fn parameters(params: &[Sym]) -> Self {
        let mut env = Self::default();
        for (i, x) in params.iter().enumerate() {
            env.values.insert(*x, Escape::source(Some(i)));
        }
        env
    }

    fn bind(&mut self, name: Sym, result: Escape) {
        self.closed.remove(&name);
        self.values.insert(name, result);
    }
}

fn value(v: &Value, env: &Env) -> Escape {
    let mut todo = vec![(v, Vec::new())];
    let mut result = Escape::Never;
    while let Some((v, path)) = todo.pop() {
        match v {
            Value::Var(x) => {
                let Some(source) = env.values.get(x) else {
                    return Escape::Unknown("free variable");
                };
                result = result.join(source.clone().under(&path));
            }
            Value::Ctor(_, _, fields) | Value::Tuple(fields) | Value::UnboxedTuple(fields) => {
                if path.len() >= MAX_DEPTH {
                    return Escape::Unknown("path depth");
                }
                for (i, field) in fields.iter().enumerate() {
                    let mut next = path.clone();
                    next.push(i);
                    todo.push((field, next));
                }
            }
            Value::Thunk(_) => return Escape::Unknown("closure"),
            Value::UnboxedRecord(_) => return Escape::Unknown("record"),
            Value::Int(_)
            | Value::I64(_)
            | Value::U64(_)
            | Value::Float(_)
            | Value::Unit
            | Value::Bool(_)
            | Value::Str(_) => {}
        }
    }
    result
}

type Summaries = BTreeMap<Sym, (usize, Escape)>;

fn call(summary: Option<&(usize, Escape)>, args: &[Value], env: &Env) -> Escape {
    match summary {
        Some((arity, result)) if *arity == args.len() => result.apply(args, env),
        _ => Escape::Unknown("unresolved call"),
    }
}

fn leaf(c: &Comp, env: &Env, known: &Summaries, exits: &mut Vec<Escape>) -> Escape {
    match c {
        Comp::Return(v) => value(v, env),
        Comp::Dup(_)
        | Comp::Drop(_)
        | Comp::Prim(..)
        | Comp::Neg(..)
        | Comp::FloatBuiltin(..)
        | Comp::StrBuiltin(Builtin::TbufGet | Builtin::TbufLen | Builtin::TbufMaxAbsDiff, _) => {
            Escape::Never
        }
        Comp::Call(f, args) => call(known.get(f), args, env),
        Comp::App(f, args) => {
            let Comp::Force(Value::Var(x)) = f.as_ref() else {
                return Escape::Unknown("indirect call");
            };
            call(env.closed.get(x), args, env)
        }
        Comp::InitAt(..) | Comp::StrBuiltin(Builtin::Bump, _) => Escape::source(None),
        Comp::StrBuiltin(Builtin::ArenaExit, args) => {
            let [_, v] = args.as_slice() else {
                return Escape::Unknown("invalid exit");
            };
            exits.push(value(v, env));
            Escape::Unknown("nested region")
        }
        _ => Escape::Unknown(c.kind()),
    }
}

// Bind order matters here: an alias sees the old environment, while its
// continuation sees the updated one. Branches never share local facts.
#[allow(clippy::future_not_send)] // The compiler worklist is thread-local.
async fn result(
    stk: &mut Stk,
    mut c: &Comp,
    mut env: Env,
    known: &Summaries,
    exits: &mut Vec<Escape>,
) -> Escape {
    loop {
        match c {
            Comp::Bind(head, x, rest) => {
                let closed = if let Comp::Return(Value::Thunk(body)) = head.as_ref() {
                    if let Comp::Lam(params, inner) = body.as_ref() {
                        if fv::comp(body).is_empty() {
                            let mut nested = Vec::new();
                            let flow = stk
                                .descend(|s| {
                                    result(s, inner, Env::parameters(params), known, &mut nested)
                                })
                                .await;
                            Some((params.len(), flow))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else if let Comp::Return(Value::Var(y)) = head.as_ref() {
                    env.closed.get(y).cloned()
                } else {
                    None
                };
                let flow = match head.as_ref() {
                    Comp::Bind(..) | Comp::Case(..) | Comp::If(..) => {
                        stk.descend(|s| result(s, head, env.clone(), known, exits))
                            .await
                    }
                    _ => leaf(head, &env, known, exits),
                };
                env.bind(*x, flow);
                if let Some(summary) = closed {
                    env.closed.insert(*x, summary);
                }
                c = rest;
            }
            Comp::If(_, a, b) => {
                let left = stk
                    .descend(|s| result(s, a, env.clone(), known, exits))
                    .await;
                return left.join(stk.descend(|s| result(s, b, env, known, exits)).await);
            }
            Comp::Case(v, arms) => {
                let source = value(v, &env);
                let mut out = Escape::Never;
                for (pat, arm) in arms {
                    let mut local = env.clone();
                    match pat {
                        CorePat::Wild => {}
                        CorePat::Var(x) => local.bind(*x, source.clone()),
                        CorePat::Ctor(_, fields) | CorePat::Tuple(fields) => {
                            for x in fields.iter().flatten() {
                                local.bind(
                                    *x,
                                    if matches!(source, Escape::Never) {
                                        Escape::Never
                                    } else {
                                        Escape::Unknown("projection")
                                    },
                                );
                            }
                        }
                    }
                    out = out.join(stk.descend(|s| result(s, arm, local, known, exits)).await);
                }
                return out;
            }
            _ => return leaf(c, &env, known, exits),
        }
    }
}

#[derive(Default)]
struct Sites(usize);
impl Visit for Sites {
    fn comp(&mut self, c: &Comp) -> bool {
        self.0 += usize::from(matches!(c, Comp::StrBuiltin(Builtin::ArenaExit, _)));
        true
    }
}

// A scratch allocation must die before this invocation returns. Check the
// entire continuation, including every path through a tail loop. Restrict
// intermediate operations to local immutable values, RC and buffer primitives.
// In particular a scalar answer alone cannot rule out a store or suspension.
fn consumes_locally(root: &Comp, consumers: &BTreeMap<Sym, usize>) -> bool {
    let mut todo = vec![(root, true)];
    while let Some((c, tail)) = todo.pop() {
        match c {
            Comp::Bind(head, _, rest) => {
                todo.push((head, false));
                todo.push((rest, tail));
            }
            Comp::If(_, yes, no) => todo.extend([(yes.as_ref(), tail), (no.as_ref(), tail)]),
            Comp::Call(f, args) if consumers.get(f) == Some(&args.len()) => {}
            Comp::Prim(..)
            | Comp::Neg(..)
            | Comp::FloatBuiltin(..)
            | Comp::StrBuiltin(Builtin::TbufGet | Builtin::TbufLen | Builtin::ArrayLen, _)
            | Comp::Return(Value::Unit | Value::Int(_) | Value::Bool(_) | Value::Float(_)) => {}
            Comp::Dup(_)
            | Comp::Drop(_)
            | Comp::Return(Value::Var(_))
            | Comp::StrBuiltin(
                Builtin::TbufSet | Builtin::TbufNew | Builtin::ArrayGet | Builtin::ArrayNew,
                _,
            ) if !tail => {}
            _ => return false,
        }
    }
    true
}

/// Per-owner evidence. Mixed or unexamined exits retain the ordinary walk.
#[derive(Default, Debug, Clone, Serialize)]
pub struct ArenaFacts {
    walks_elided: usize,
    exits: BTreeMap<String, Vec<Escape>>,
    #[serde(skip)]
    proven: BTreeSet<Sym>,
    #[serde(skip)]
    consumers: BTreeMap<Sym, usize>,
}

impl ArenaFacts {
    pub(super) const fn empty() -> Self {
        Self {
            walks_elided: 0,
            exits: BTreeMap::new(),
            proven: BTreeSet::new(),
            consumers: BTreeMap::new(),
        }
    }
    #[must_use]
    pub fn scratch_consumer(&self, name: Sym) -> bool {
        self.consumers.contains_key(&name)
    }

    #[must_use]
    pub fn scratch_local(&self, rest: &Comp) -> bool {
        !self.exits.is_empty() && consumes_locally(rest, &self.consumers)
    }

    #[must_use]
    pub fn skips_walk(&self, owner: Sym) -> bool {
        self.proven.contains(&owner)
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.exits.is_empty()
    }
}

pub(crate) fn certify(core: &Core, mode: Proposal) -> Result<(ArenaFacts, usize), Sym> {
    let mut refused = 0;
    let mut facts = ArenaFacts::default();
    if mode == Proposal::Disable {
        return Ok((facts, refused));
    }
    let mut sites = BTreeMap::new();
    for f in &core.fns {
        let mut count = Sites::default();
        count.walk_comp(&f.body);
        if count.0 != 0 {
            sites.insert(f.name, count.0);
        }
    }
    if sites.is_empty() {
        return Ok((facts, refused));
    }
    let live = reachable_fns(core);
    let functions: BTreeMap<_, _> = core.fns.iter().map(|f| (f.name, f)).collect();
    let mut known = Summaries::new();
    for group in scc_groups(core) {
        // Nested loops can lower to mutually tail-recursive workers.
        // Prove the group together by induction on returning executions.
        facts.consumers.extend(
            group
                .iter()
                .map(|name| (*name, functions[name].params.len())),
        );
        if !group
            .iter()
            .all(|name| consumes_locally(&functions[name].body, &facts.consumers))
        {
            for name in &group {
                facts.consumers.remove(name);
            }
        }
        for name in group {
            if !live.contains(&name) {
                continue;
            }
            let f = functions[&name];
            let mut exits = Vec::new();
            let flow = Stack::new()
                .enter(|s| result(s, &f.body, Env::parameters(&f.params), &known, &mut exits))
                .finish();
            let flow = if facts.consumers.contains_key(&name) {
                Escape::Never
            } else {
                flow
            };
            known.insert(name, (f.params.len(), flow));
            if let Some(&count) = sites.get(&name) {
                if exits.len() != count {
                    exits.push(Escape::Unknown("nested or unsupported scope"));
                } else if exits.iter().all(|e| matches!(e, Escape::Never)) {
                    // The transfer may prune an unsupported subtree. Independently
                    // enumerate the full ownership term before granting a whole
                    // function permission to omit its promotion walks.
                    #[cfg(feature = "test-hooks")]
                    if mode == Proposal::Refuse && refused == 0 {
                        exits.pop();
                    }
                    if exits.len() == count {
                        facts.proven.insert(name);
                        facts.walks_elided += count;
                    } else {
                        if mode == Proposal::Strict {
                            return Err(name);
                        }
                        refused += 1;
                        exits.push(Escape::Unknown("incomplete exit certificate"));
                    }
                }
                facts.exits.insert(name.as_str().into(), exits);
            }
        }
    }
    Ok((facts, refused))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::CoreFn;
    use prism_syntax::names::ENTRY_POINT;

    fn exit(v: Value) -> Comp {
        Comp::StrBuiltin(Builtin::ArenaExit, vec![Value::Int(1), v])
    }

    fn facts(body: Comp) -> ArenaFacts {
        certify(
            &Core {
                fns: vec![CoreFn {
                    name: Sym::new(ENTRY_POINT),
                    params: vec![],
                    body,
                    dict_arity: 0,
                }],
            },
            Proposal::Strict,
        )
        .unwrap()
        .0
    }

    #[test]
    fn scratch_requires_a_saturated_consumer() {
        let f = Sym::new("read");
        let consumers = BTreeMap::from([(f, 2)]);
        let buffer = Value::Var(Sym::new("buffer"));
        let partial = Comp::Call(f, vec![buffer.clone()]);
        let full = Comp::Call(f, vec![buffer.clone(), Value::Int(0)]);
        assert!(!consumes_locally(&partial, &consumers));
        assert!(consumes_locally(&full, &consumers));
        assert!(!consumes_locally(&Comp::Return(buffer.clone()), &consumers));
        assert!(!consumes_locally(&Comp::RefNew(buffer), &consumers));
    }

    #[test]
    fn field_paths_survive_parameter_substitution() {
        let arg = Sym::new("arg");
        let field = Value::Ctor(Sym::new("Some"), 0, vec![Value::Var(arg)]);
        let pair = Value::Tuple(vec![Value::Unit, field]);
        let shape = value(&pair, &Env::parameters(&[arg]));
        let mut env = Env::default();
        env.bind(arg, Escape::source(None));
        let Escape::ViaResult(paths) = shape.apply(&[Value::Var(arg)], &env) else {
            panic!("lost field")
        };
        assert_eq!(
            paths,
            BTreeSet::from([Path {
                parameter: None,
                fields: vec![1, 0]
            }])
        );
        assert!(matches!(shape.apply(&[Value::Unit], &env), Escape::Never));
    }

    #[test]
    fn shadowed_alias_and_mixed_exits_cannot_elide_the_walk() {
        let x = Sym::new("x");
        let bump = Comp::StrBuiltin(Builtin::Bump, vec![Value::Int(0)]);
        let yes = Comp::Bind(Box::new(bump), x, Box::new(exit(Value::Var(x))));
        let paths = Comp::If(
            Value::Bool(true),
            Box::new(yes),
            Box::new(exit(Value::Var(x))),
        );
        let report = facts(Comp::Bind(
            Box::new(Comp::Return(Value::Unit)),
            x,
            Box::new(paths),
        ));
        assert_eq!(report.walks_elided, 0);
        assert!(matches!(
            report.exits[ENTRY_POINT].as_slice(),
            [Escape::ViaResult(_), Escape::Never]
        ));
    }

    #[test]
    fn captures_mutation_suspension_and_unknown_calls_decline() {
        let x = Sym::new("x");
        let name = Sym::new("other");
        for head in [
            Comp::Return(Value::Thunk(Box::new(Comp::Return(Value::Var(name))))),
            Comp::RefNew(Value::Unit),
            Comp::Do(name, vec![]),
            Comp::Call(name, vec![]),
            Comp::App(Box::new(Comp::Force(Value::Var(name))), vec![]),
        ] {
            let report = facts(Comp::Bind(Box::new(head), x, Box::new(exit(Value::Var(x)))));
            assert!(matches!(
                report.exits[ENTRY_POINT].as_slice(),
                [Escape::Unknown(_)]
            ));
            assert_eq!(report.walks_elided, 0);
        }
    }
}
