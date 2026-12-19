// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

//! Structural facts about stored data.
//!
//! A summary accumulates hazards and the
//! parameters on which they depend. A phantom parameter introduces no edges.
//! Codec means the interpreter's suspension codec, not a Wire instance.
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use prism_common::fixpoint::stabilize;
use prism_common::scc::tarjan_scc;
use prism_common::worklist::{Descend, Stack, Stk};
use prism_syntax::ast::{DataDecl, Phase, Program, Row, Ty};

use super::ty::{Type, ARRAY, BUF, FLOAT_BUF, INT_BUF};
use super::variance::Variance;
use crate::core::typed::CoreType;
use serde::{Deserialize, Serialize};

pub const PORTABLE_DERIVE: &str = "Portable";
const SUMMARY_VERSION: u8 = 1;

/// Interface evidence contains only positional dependencies and obstructions.
/// Field paths and private names never cross the interface.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Evidence {
    version: u8,
    pub variance: Vec<Variance>,
    facts: Option<[Requirement; QUESTIONS.len()]>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum Requirement {
    Unknown,
    Obstructed,
    Depends(Vec<usize>),
}

impl Evidence {
    #[must_use]
    pub fn conservative(arity: usize) -> Self {
        Self {
            version: SUMMARY_VERSION,
            variance: vec![Variance::Invariant; arity],
            facts: None,
        }
    }

    #[must_use]
    pub fn valid(&self, arity: usize) -> bool {
        self.version == SUMMARY_VERSION
            && self.variance.len() == arity
            && !self.variance.contains(&Variance::Unused)
            && (self.facts.is_some() || self.variance.iter().all(|v| *v == Variance::Invariant))
            && self.facts.as_ref().is_none_or(|fs| {
                fs.iter().all(|r| match r {
                    Requirement::Depends(ids) => {
                        ids.iter().all(|&i| i < arity) && ids.windows(2).all(|w| w[0] < w[1])
                    }
                    _ => true,
                })
            })
    }
}

#[must_use]
pub fn requests_portability(d: &DataDecl) -> bool {
    d.deriving.iter().any(|(c, _)| c == PORTABLE_DERIVE)
}

const MAX_PATH: usize = 8;
pub const FUNCTION_ENV: &str = "function environment unknown";
const HIDDEN: &str = "representation hidden";
const UNRESOLVED: &str = "unresolved type";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Question {
    Immutable,
    Cell,
    Closure,
    Scoped,
    Portable,
    Codec,
}

const QUESTIONS: [(Question, &str); 6] = [
    (Question::Immutable, "deeply immutable"),
    (Question::Cell, "contains mutable cell"),
    (Question::Closure, "contains closure"),
    (Question::Scoped, "contains scoped reference"),
    (Question::Portable, "portable"),
    (Question::Codec, "suspension codec"),
];

impl Question {
    const fn universal(self) -> bool {
        matches!(self, Self::Immutable | Self::Portable | Self::Codec)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Yes,
    No,
    Unknown,
}

#[derive(Clone, Debug, Default)]
struct Condition {
    // Certain hazards dominate missing evidence, which dominates the neutral
    // case. Keep parameter dependencies even alongside missing evidence.
    certain: bool,
    reason: Option<String>,
    params: BTreeMap<usize, String>,
}

fn path(prefix: &str, suffix: &str) -> String {
    if prefix.is_empty() {
        return suffix.to_owned();
    }
    if suffix.is_empty() {
        return prefix.to_owned();
    }
    if suffix.split(" → ").count() >= MAX_PATH {
        return format!(
            "{prefix} → … → {}",
            suffix.rsplit(" → ").next().unwrap_or(suffix)
        );
    }
    format!("{prefix} → {suffix}")
}

impl Condition {
    fn obstacle(reason: &str, certain: bool) -> Self {
        Self {
            certain,
            reason: Some(reason.to_owned()),
            ..Self::default()
        }
    }

    fn join(&mut self, other: Self, prefix: &str) -> bool {
        let new_reason = self.reason.is_none() && other.reason.is_some();
        let mut changed = new_reason || other.certain && !self.certain;
        if changed {
            self.certain = other.certain;
            self.reason = other.reason.map(|r| path(prefix, &r));
        }
        for (i, via) in other.params {
            self.params.entry(i).or_insert_with(|| {
                changed = true;
                path(prefix, &via)
            });
        }
        changed
    }

    fn answer(&self, q: Question) -> Answer {
        if !self.certain && (self.reason.is_some() || !self.params.is_empty()) {
            Answer::Unknown
        } else if self.certain == q.universal() {
            Answer::No
        } else {
            Answer::Yes
        }
    }
}

#[derive(Debug, Default)]
struct Summary {
    params: Vec<String>,
    facts: BTreeMap<Question, Condition>,
}

#[derive(Debug, Default)]
pub struct Properties {
    declarations: BTreeMap<String, Summary>,
}

fn fields(decl: &DataDecl) -> impl Iterator<Item = &Ty> {
    decl.ctors.iter().flat_map(|c| {
        c.fields.as_ref().map_or_else(
            || c.args.iter().collect::<Vec<_>>(),
            |fs| fs.iter().map(|(_, ty)| ty).collect(),
        )
    })
}

fn dependencies(ty: &Ty, indices: &BTreeMap<&str, usize>, out: &mut BTreeSet<usize>) {
    for ty in ty.walk() {
        if let Ty::Con(n, _) = ty {
            if let Some(i) = indices.get(n.as_str()) {
                out.insert(*i);
            }
        }
    }
}

#[must_use]
pub fn declaration_groups<P: Phase>(prog: &Program<P>) -> (Vec<&DataDecl>, Vec<Vec<usize>>) {
    let mut decls: Vec<_> = prog.types.iter().collect();
    decls.sort_by_key(|d| &d.name);
    let indices = decls
        .iter()
        .enumerate()
        .map(|(i, d)| (d.name.as_str(), i))
        .collect();
    let edges: Vec<_> = decls
        .iter()
        .map(|d| {
            let mut deps = BTreeSet::new();
            for ty in fields(d) {
                dependencies(ty, &indices, &mut deps);
            }
            deps.into_iter().collect()
        })
        .collect();
    (decls, tarjan_scc(&edges))
}

impl Properties {
    #[must_use]
    pub fn evidence(&self, name: &str, variance: Vec<Variance>) -> Evidence {
        let facts = self.declarations.get(name).map(|d| {
            QUESTIONS.map(|(q, _)| {
                let f = &d.facts[&q];
                if f.certain {
                    Requirement::Obstructed
                } else if f.reason.is_some() {
                    Requirement::Unknown
                } else {
                    Requirement::Depends(f.params.keys().copied().collect())
                }
            })
        });
        Evidence {
            version: SUMMARY_VERSION,
            variance,
            facts,
        }
    }

    #[must_use]
    pub fn certifies(&self, name: &str) -> bool {
        self.declarations.get(name).is_some_and(|d| {
            [Question::Portable, Question::Codec]
                .iter()
                .all(|q| d.facts[q].reason.is_none())
        })
    }

    /// Solve constructor groups in dependency order. Each round can add only
    /// one dependency per parameter and two evidence upgrades per question.
    #[must_use]
    pub fn new<P: Phase>(prog: &Program<P>) -> Self {
        Self::with_imports(prog, std::iter::empty())
    }

    pub fn with_imports<'a, P: Phase>(
        prog: &Program<P>,
        imports: impl Iterator<Item = (&'a str, Vec<String>, &'a Evidence)>,
    ) -> Self {
        let (decls, groups) = declaration_groups(prog);
        Self::solve(&prog.opaques, &decls, &groups, imports)
    }

    pub fn solve<'a>(
        opaques: &BTreeSet<String>,
        decls: &[&DataDecl],
        groups: &[Vec<usize>],
        imports: impl Iterator<Item = (&'a str, Vec<String>, &'a Evidence)>,
    ) -> Self {
        let mut result = Self::default();
        for (name, params, evidence) in imports {
            if !evidence.valid(params.len()) {
                continue;
            }
            let Some(facts) = &evidence.facts else {
                continue;
            };
            let facts = QUESTIONS
                .iter()
                .zip(facts)
                .map(|(&(q, _), r)| {
                    let fact = match r {
                        Requirement::Unknown => Condition::obstacle(HIDDEN, false),
                        Requirement::Obstructed => Condition::obstacle(HIDDEN, true),
                        Requirement::Depends(ids) => Condition {
                            params: ids.iter().map(|&i| (i, String::new())).collect(),
                            ..Condition::default()
                        },
                    };
                    (q, fact)
                })
                .collect();
            result
                .declarations
                .insert(name.to_owned(), Summary { params, facts });
        }
        for d in decls {
            result.declarations.insert(
                d.name.clone(),
                Summary {
                    params: d.params.clone(),
                    ..Summary::default()
                },
            );
        }
        for group in groups {
            stabilize((), |()| {
                let mut changed = false;
                for &i in group {
                    let d = decls[i];
                    for (q, _) in QUESTIONS {
                        let mut fact = if d.ctors.is_empty()
                            || (opaques.contains(&d.name) && !requests_portability(d))
                        {
                            Condition::obstacle(HIDDEN, false)
                        } else {
                            let mut fact = Condition::default();
                            for (index, ty) in fields(d).enumerate() {
                                fact.join(
                                    result.query(ty, q, &d.params),
                                    &format!("field {index}"),
                                );
                            }
                            fact
                        };
                        if opaques.contains(&d.name) {
                            for path in fact.params.values_mut() {
                                path.clear();
                            }
                            if fact.reason.is_some() {
                                fact.reason = Some(HIDDEN.to_owned());
                            }
                        }
                        let summary = result.declarations.entry(d.name.clone()).or_default();
                        changed |= summary.facts.entry(q).or_default().join(fact, "");
                    }
                }
                changed
            });
        }
        result
    }

    fn query(&self, ty: &Ty, q: Question, params: &[String]) -> Condition {
        leaf_query(ty, q, params).unwrap_or_else(|| {
            Stack::new()
                .enter(|stk| self.query_node(stk, ty, q, params))
                .finish()
        })
    }

    async fn query_in(&self, stk: &mut Stk, ty: &Ty, q: Question, params: &[String]) -> Condition {
        match leaf_query(ty, q, params) {
            Some(leaf) => leaf,
            None => stk.descend(|stk| self.query_node(stk, ty, q, params)).await,
        }
    }

    // One aggregate or constructor application per heap frame.
    async fn query_node(
        &self,
        stk: &mut Stk,
        ty: &Ty,
        q: Question,
        params: &[String],
    ) -> Condition {
        let mut result = Condition::default();
        match ty {
            Ty::Tuple(ts) | Ty::UnboxedTuple(ts) => {
                for t in ts {
                    result.join(self.query_in(stk, t, q, params).await, "");
                }
            }
            Ty::UnboxedRecord(fs) => {
                for (_, t) in fs {
                    result.join(self.query_in(stk, t, q, params).await, "");
                }
            }
            Ty::Con(n, args) => {
                if let Some(summary) = self.declarations.get(n) {
                    if summary.params.len() != args.len() {
                        return Condition::obstacle(UNRESOLVED, false);
                    }
                    if let Some(fact) = summary.facts.get(&q) {
                        if let Some(reason) = &fact.reason {
                            result = Condition::obstacle(&path(n, reason), fact.certain);
                        }
                        for (&i, via) in &fact.params {
                            let arg = self.query_in(stk, &args[i], q, params).await;
                            result.join(arg, &path(n, via));
                        }
                    }
                } else {
                    match (n.as_str(), args.as_slice()) {
                        (ARRAY, [element]) => return self.query_in(stk, element, q, params).await,
                        (FLOAT_BUF | INT_BUF, [])
                            if q == Question::Codec || q == Question::Portable =>
                        {
                            return Condition::obstacle("buffer lacks suspension codec", true)
                        }
                        (BUF | FLOAT_BUF | INT_BUF, []) => {}
                        _ => return Condition::obstacle(&path(n, HIDDEN), false),
                    }
                }
            }
            // Leaves are answered by `leaf_query` before a frame is scheduled.
            leaf => return leaf_query(leaf, q, params).unwrap_or_default(),
        }
        result
    }

    #[must_use]
    pub fn judge(&self, ty: &Ty) -> bool {
        self.query(ty, Question::Portable, &[])
            .answer(Question::Portable)
            == Answer::Yes
    }

    #[must_use]
    pub fn refusal(&self, ty: &Ty) -> Option<String> {
        let fact = self.query(ty, Question::Portable, &[]);
        (fact.answer(Question::Portable) != Answer::Yes)
            .then(|| fact.reason.unwrap_or_else(|| UNRESOLVED.to_owned()))
    }

    /// Require a proof that every stored field can cross a suspension.
    ///
    /// # Errors
    /// Returns the first obstruction or missing proof.
    pub fn check_capture(&self, ty: &Type) -> Result<(), String> {
        self.refusal(&written_type(ty)).map_or(Ok(()), Err)
    }

    /// An internal reference binds its contents to a local cell. A thunk's
    /// result signature alone says nothing about its captured environment.
    #[must_use]
    pub fn core_fact(&self, mut ty: &CoreType, q: Question) -> Answer {
        loop {
            return match ty {
                CoreType::Source(source) => self.query(&written_type(source), q, &[]).answer(q),
                CoreType::Ref(inner) => match q {
                    Question::Cell | Question::Scoped => Answer::Yes,
                    Question::Closure => {
                        ty = inner;
                        continue;
                    }
                    Question::Immutable | Question::Portable | Question::Codec => Answer::No,
                },
                CoreType::Thunk(_) | CoreType::Function(_) if q == Question::Closure => Answer::Yes,
                CoreType::Thunk(_)
                | CoreType::Function(_)
                | CoreType::ReuseToken(_)
                | CoreType::Lowered(_) => Answer::Unknown,
            };
        }
    }

    #[must_use]
    pub fn render<'a>(&self, variance: impl Fn(&str) -> Option<&'a [Variance]>) -> String {
        let mut text = String::new();
        for (name, summary) in &self.declarations {
            let _ = writeln!(text, "type {name}");
            if let Some(signs) = variance(name) {
                for (i, v) in signs.iter().enumerate() {
                    let _ = writeln!(text, "  parameter {}  {}", i + 1, v.label());
                }
            }
            for (q, label) in QUESTIONS {
                let fact = &summary.facts[&q];
                let _ = write!(text, "  {label}  {:?}", fact.answer(q));
                if let Some(reason) = &fact.reason {
                    let _ = write!(text, "  {name} → {reason}");
                }
                if !fact.certain && !fact.params.is_empty() {
                    let quant = if q.universal() { "all" } else { "any" };
                    let names: Vec<_> = fact
                        .params
                        .keys()
                        .map(|&i| summary.params[i].as_str())
                        .collect();
                    let _ = write!(text, "  {quant}({})", names.join(", "));
                }
                text.push('\n');
            }
        }
        text
    }
}

// The answer for a type that stores no component to ask about.
fn leaf_query(ty: &Ty, q: Question, params: &[String]) -> Option<Condition> {
    Some(match ty {
        Ty::Int | Ty::I64 | Ty::U64 | Ty::Bool | Ty::Unit | Ty::Float | Ty::Char | Ty::Str => {
            Condition::default()
        }
        Ty::Fun(..) if q == Question::Closure => Condition::obstacle("function field", true),
        Ty::Fun(..) => Condition::obstacle(FUNCTION_ENV, false),
        Ty::Var(n) => {
            let Some(i) = params.iter().position(|p| p == n) else {
                return Some(Condition::obstacle(UNRESOLVED, false));
            };
            let mut result = Condition::default();
            result.params.insert(i, String::new());
            result
        }
        Ty::Tuple(_) | Ty::UnboxedTuple(_) | Ty::UnboxedRecord(_) | Ty::Con(..) => return None,
        _ => Condition::obstacle(UNRESOLVED, false),
    })
}

// Project only stored data. The signature of a function says nothing about its environment.
fn written_type(t: &Type) -> Ty {
    written_leaf(t).unwrap_or_else(|| Stack::new().enter(|stk| written_node(stk, t)).finish())
}

fn written_leaf(t: &Type) -> Option<Ty> {
    Some(match t {
        Type::Fun(..) => Ty::Fun(Vec::new(), Row::Empty, Box::new(Ty::Unit)),
        Type::Int => Ty::Int,
        Type::I64 => Ty::I64,
        Type::U64 => Ty::U64,
        Type::Bool => Ty::Bool,
        Type::Unit => Ty::Unit,
        Type::Float => Ty::Float,
        Type::Char => Ty::Char,
        Type::Str => Ty::Str,
        Type::Con(..) | Type::Tuple(_) | Type::UnboxedTuple(_) | Type::UnboxedRecord(_) => {
            return None
        }
        _ => Ty::Var(String::new()),
    })
}

async fn written_all(stk: &mut Stk, ts: &[Type]) -> Vec<Ty> {
    let mut out = Vec::with_capacity(ts.len());
    for t in ts {
        out.push(match written_leaf(t) {
            Some(leaf) => leaf,
            None => stk.descend(|stk| written_node(stk, t)).await,
        });
    }
    out
}

// One stored aggregate per heap frame.
async fn written_node(stk: &mut Stk, t: &Type) -> Ty {
    match t {
        Type::Con(n, args) => Ty::Con(n.as_str().to_string(), written_all(stk, args).await),
        Type::Tuple(ts) => Ty::Tuple(written_all(stk, ts).await),
        Type::UnboxedTuple(ts) => Ty::UnboxedTuple(written_all(stk, ts).await),
        Type::UnboxedRecord(fs) => {
            let mut fields = Vec::with_capacity(fs.len());
            for (n, a) in fs {
                let field = match written_leaf(a) {
                    Some(leaf) => leaf,
                    None => stk.descend(|stk| written_node(stk, a)).await,
                };
                fields.push((n.as_str().to_string(), field));
            }
            Ty::UnboxedRecord(fields)
        }
        // Leaves are answered by `written_leaf` before a frame is scheduled.
        leaf => written_leaf(leaf).unwrap_or(Ty::Unit),
    }
}

/// Parameters of a checked declaration, before dictionary elaboration.
#[must_use]
pub fn declaration_params(mut ty: &Type) -> &[Type] {
    while let Type::Forall(_, body) | Type::RowForall(_, body) = ty {
        ty = body;
    }
    match ty {
        Type::Fun(args, _, _) => args,
        _ => &[],
    }
}

#[cfg(test)]
mod tests {
    use super::{Answer, Evidence, Properties, Question, Requirement, QUESTIONS};
    use crate::core::typed::{CompSig, CoreType};
    use crate::types::ty::{EffRow, Type, ARRAY};
    use crate::types::variance::Variance;

    #[test]
    fn interface_evidence_fails_closed() {
        let mut e = Evidence::conservative(1);
        assert!(e.valid(1));
        assert!(!e.valid(0));
        e.variance[0] = Variance::Covariant;
        assert!(!e.valid(1));
        e.facts = Some(QUESTIONS.map(|_| Requirement::Depends(vec![0])));
        assert!(e.valid(1));
        let mut wrong_version = e.clone();
        wrong_version.version += 1;
        assert!(!wrong_version.valid(1));
        for params in [vec![0, 0], vec![1]] {
            e.facts = Some(QUESTIONS.map(|_| Requirement::Depends(params.clone())));
            assert!(!e.valid(1));
        }
        let bad = serde_json::to_string(&e)
            .unwrap()
            .replace("covariant", "unrecognized");
        assert!(serde_json::from_str::<Evidence>(&bad).is_err());
    }

    #[test]
    fn reference_and_suspension_have_distinct_obligations() {
        let facts = Properties::default();
        let value = CoreType::Source(Type::Con(ARRAY.into(), vec![Type::Int]));
        assert_eq!(facts.core_fact(&value, Question::Codec), Answer::Yes);
        let cell = CoreType::Ref(Box::new(value));
        for q in [Question::Scoped, Question::Cell] {
            assert_eq!(facts.core_fact(&cell, q), Answer::Yes);
        }
        for q in [Question::Immutable, Question::Codec, Question::Portable] {
            assert_eq!(facts.core_fact(&cell, q), Answer::No);
        }
        let thunk = CoreType::Thunk(Box::new(CompSig::new(cell, EffRow::Empty)));
        assert_eq!(facts.core_fact(&thunk, Question::Closure), Answer::Yes);
        assert_eq!(facts.core_fact(&thunk, Question::Portable), Answer::Unknown);
    }
}
