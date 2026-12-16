//! Independent translation validation of verified late Core.
//!
//! A definition denotes a result and an ordered trace. Arguments are
//! numbered by position. Both sides intern into one arena, so equality is exact
//! even for shared expressions. No optimizer rewrite or purity analysis is used.
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{LazyLock, Mutex};

use prism_common::sym::Sym;
use serde::Serialize;

use self::Stop::Unsupported;
use super::CorePass;
use crate::core::builtins::{Builtin, FloatOp};
use crate::core::cbpv::{Comp, Core, CoreFn, CoreOp, CorePat, IoOp, NegLane, Value};
use crate::core::work::on_core_stack;

const LANGUAGE: &str = "strict-core-v4";
const VALIDATOR: &str = "relational-v4";
const STEPS: usize = 4096;
const MAX_PATHS: usize = 32;
const DEPTH: usize = 96;
const NODES: usize = 1024;
const CACHE_PAIRS: usize = 64;

type Id = usize;
type Env = BTreeMap<Sym, Id>;
type Definitions<'a> = BTreeMap<Sym, &'a CoreFn>;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Term<'a> {
    Param(usize),
    Argument(usize, usize),
    Project(Id, Sym),
    Field(Id, Option<Sym>, usize),
    Int(i64),
    I64(i64),
    U64(u64),
    Float(u64),
    Bool(bool),
    Unit,
    Text(&'a str),
    Ctor(Sym, usize, Vec<Id>),
    Tuple(Vec<Id>),
    Unboxed(Vec<Id>),
    Record(Vec<(Sym, Id)>),
    Neg(NegLane, Id, usize),
    FloatOp(FloatOp, Id, usize),
    Bytes(Builtin, Vec<Id>, usize),
    Prim(CoreOp, Id, Id, usize),
    Response(usize),
    Closure(usize),
}

impl Term<'_> {
    const fn symbolic(&self) -> bool {
        matches!(
            self,
            Self::Param(_)
                | Self::Argument(..)
                | Self::Field(..)
                | Self::Project(..)
                | Self::Response(_)
        )
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Event {
    Builtin(Builtin, Vec<Id>),
    Io(IoOp, Vec<Id>),
    /// An opaque force and a nullary application have distinct behavior.
    Invoke(Id, Option<Vec<Id>>),
    Recur(Vec<Id>),
    /// Returning a closure delays everything after this boundary.
    Expose(Option<usize>),
    Check(CoreOp, Id, Id),
    Error(Id),
}

#[derive(Default)]
struct Arena<'a> {
    ids: BTreeMap<Term<'a>, Id>,
    terms: Vec<Term<'a>>,
}

impl<'a> Arena<'a> {
    fn intern(&mut self, t: Term<'a>) -> Result<Id, Stop> {
        if let Some(id) = self.ids.get(&t) {
            return Ok(*id);
        }
        let id = self.terms.len();
        if id >= NODES {
            return Err(Stop::Limited);
        }
        self.ids.insert(t.clone(), id);
        self.terms.push(t);
        Ok(id)
    }
}

// Decisions are keyed by canonical terms rather than syntactic branch
// positions. Repeated tests and tests moved by inlining agree on a path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Test {
    Truth(Id),
    Tag(Id, Sym),
}
type Path = BTreeMap<Test, bool>;

fn decide(path: &Path, test: Test) -> Result<bool, Stop> {
    if let Some(result) = path.get(&test) {
        return Ok(*result);
    }
    if let Test::Tag(id, _) = test {
        if path
            .iter()
            .any(|(t, yes)| *yes && matches!(t,Test::Tag(obj,_) if *obj == id))
        {
            return Ok(false);
        }
    }
    Err(Stop::Split(test))
}

#[derive(Debug, PartialEq, Eq)]
enum Stop {
    Split(Test),
    NoMatch,
    Unsupported(&'static str),
    Limited,
    Trapped,
}
type Eval = Result<Id, Stop>;

struct Closure<'a> {
    params: Option<&'a [Sym]>,
    body: &'a Comp,
    captured: Env,
}

struct Machine<'a, 'b> {
    defs: &'b Definitions<'a>,
    root: Sym,
    arena: &'b mut Arena<'a>,
    closures: Vec<Closure<'a>>,
    trace: Vec<Event>,
    remaining: &'b mut usize,
    path: &'b Path,
    barriers: bool,
}

impl<'a> Machine<'a, '_> {
    fn spend(&mut self, cost: usize, depth: usize) -> Result<(), Stop> {
        if depth > DEPTH {
            return Err(Stop::Limited);
        }
        *self.remaining = self.remaining.checked_sub(cost).ok_or(Stop::Limited)?;
        Ok(())
    }

    fn close(&mut self, params: Option<&'a [Sym]>, body: &'a Comp, env: &Env) -> Eval {
        self.spend(env.len(), 0)?;
        let id = self.closures.len();
        self.closures.push(Closure {
            params,
            body,
            captured: env.clone(),
        });
        self.arena.intern(Term::Closure(id))
    }

    // Returned closures are probed separately. Aggregates
    // and observable arguments must contain first-order values throughout.
    fn data(&self, id: Id) -> Eval {
        if matches!(self.arena.terms[id], Term::Closure(_)) {
            Err(Unsupported("escaping closure"))
        } else {
            Ok(id)
        }
    }

    fn values(
        &mut self,
        vs: &'a [Value],
        env: &Env,
        d: usize,
        data: bool,
    ) -> Result<Vec<Id>, Stop> {
        self.spend(vs.len(), d)?;
        vs.iter()
            .map(|v| {
                let id = self.value(v, env, d)?;
                if data {
                    self.data(id)
                } else {
                    Ok(id)
                }
            })
            .collect()
    }

    fn value(&mut self, v: &'a Value, env: &Env, d: usize) -> Eval {
        self.spend(1, d)?;
        let t = match v {
            Value::Var(x) => {
                let id = *env.get(x).ok_or(Unsupported("nonlocal value"))?;
                if let Some(b) = self.path.get(&Test::Truth(id)) {
                    Term::Bool(*b)
                } else {
                    return Ok(id);
                }
            }
            Value::Int(n) => Term::Int(*n),
            Value::I64(n) => Term::I64(*n),
            Value::U64(n) => Term::U64(*n),
            Value::Float(n) => Term::Float(n.to_bits()),
            Value::Bool(b) => Term::Bool(*b),
            Value::Unit => Term::Unit,
            Value::Str(s) => Term::Text(s),
            Value::Thunk(c) => return self.close(None, c, env),
            Value::Ctor(k, i, vs) => Term::Ctor(*k, *i, self.values(vs, env, d + 1, true)?),
            Value::Tuple(vs) => Term::Tuple(self.values(vs, env, d + 1, true)?),
            Value::UnboxedTuple(vs) => Term::Unboxed(self.values(vs, env, d + 1, true)?),
            Value::UnboxedRecord(fs) => {
                self.spend(fs.len(), d)?;
                let mut fields = Vec::new();
                for (k, v) in fs {
                    let id = self.value(v, env, d + 1)?;
                    fields.push((*k, self.data(id)?));
                }
                Term::Record(fields)
            }
        };
        self.arena.intern(t)
    }

    const fn epoch(&self) -> usize {
        if self.barriers {
            self.trace.len()
        } else {
            0
        }
    }

    fn builtin(&mut self, op: Builtin, args: Vec<Id>) -> Eval {
        const NO_BYTE: i64 = -1;
        let terms = &self.arena.terms;
        let term = match (op, args.as_slice()) {
            (Builtin::ByteLen, [a]) if let Term::Text(text) = terms[*a] => {
                Term::Int(i64::try_from(text.len()).map_err(|_| Stop::Limited)?)
            }
            (Builtin::ByteAt, [a, i])
                if let (Term::Text(text), Term::Int(index)) = (&terms[*a], &terms[*i]) =>
            {
                let byte = usize::try_from(*index)
                    .ok()
                    .and_then(|n| text.as_bytes().get(n));
                Term::Int(byte.map_or(NO_BYTE, |b| i64::from(*b)))
            }
            (Builtin::StrEq, [a, b])
                if matches!((&terms[*a], &terms[*b]), (Term::Text(_), Term::Text(_))) =>
            {
                Term::Bool(a == b)
            }
            (Builtin::ByteLen | Builtin::ByteAt | Builtin::StrEq, _) => {
                Term::Bytes(op, args, self.epoch())
            }
            // Require the same calls in the same order, even for unused
            // results. In particular, a bounds check may terminate the run.
            _ => return self.response(Event::Builtin(op, args)),
        };
        self.arena.intern(term)
    }

    fn prim(&mut self, op: CoreOp, a: Id, b: Id) -> Eval {
        let x = &self.arena.terms[a];
        let y = &self.arena.terms[b];
        if matches!(op, CoreOp::Div | CoreOp::Rem) {
            if matches!(y, Term::Int(0)) {
                self.trace.push(Event::Check(op, a, b));
                return Err(Stop::Trapped);
            }
            if !matches!(y, Term::Int(_)) {
                self.trace.push(Event::Check(op, a, b));
            }
        }
        let epoch = self.epoch();
        let t = if let (&Term::Int(x), &Term::Int(y)) = (x, y) {
            let integer = |n: Option<i64>| n.map(Term::Int).ok_or(Unsupported("wide integer"));
            match op {
                CoreOp::Add => integer(x.checked_add(y))?,
                CoreOp::Sub => integer(x.checked_sub(y))?,
                CoreOp::Mul => integer(x.checked_mul(y))?,
                CoreOp::Div => integer(x.checked_div(y))?,
                CoreOp::Rem => integer(x.checked_rem(y))?,
                CoreOp::Eq => Term::Bool(x == y),
                CoreOp::Ne => Term::Bool(x != y),
                CoreOp::Lt => Term::Bool(x < y),
                CoreOp::Le => Term::Bool(x <= y),
                CoreOp::Gt => Term::Bool(x > y),
                CoreOp::Ge => Term::Bool(x >= y),
                _ => return Err(Unsupported("numeric lane")),
            }
        } else {
            if matches!(x, Term::Float(_)) && matches!(y, Term::Float(_)) {
                return Err(Unsupported("float folding"));
            }
            Term::Prim(op, a, b, epoch)
        };
        self.arena.intern(t)
    }

    fn matches(
        &mut self,
        pat: &CorePat,
        id: Id,
        local: &mut Env,
        depth: usize,
    ) -> Result<bool, Stop> {
        let (tag, binders) = match pat {
            CorePat::Wild => return Ok(true),
            CorePat::Var(x) => {
                local.insert(*x, id);
                return Ok(true);
            }
            CorePat::Ctor(k, xs) => (Some(*k), xs),
            CorePat::Tuple(xs) => (None, xs),
        };
        self.spend(binders.len(), depth)?;
        match (tag, &self.arena.terms[id]) {
            (Some(k), Term::Ctor(actual, _, _)) if k != *actual => return Ok(false),
            (Some(_), Term::Ctor(_, _, vs)) | (None, Term::Tuple(vs) | Term::Unboxed(vs)) => {
                if binders.len() != vs.len() {
                    return Err(Unsupported("pattern arity"));
                }
                for (x, v) in binders.iter().zip(vs) {
                    if let Some(x) = x {
                        local.insert(*x, *v);
                    }
                }
            }
            (_, term) if term.symbolic() => {
                if let Some(k) = tag {
                    if !decide(self.path, Test::Tag(id, k))? {
                        return Ok(false);
                    }
                }
                for (slot, x) in binders.iter().enumerate() {
                    if let Some(x) = x {
                        local.insert(*x, self.arena.intern(Term::Field(id, tag, slot))?);
                    }
                }
            }
            _ => return Err(Unsupported("pattern shape")),
        }
        Ok(true)
    }

    fn response(&mut self, event: Event) -> Eval {
        self.trace.push(event);
        self.arena.intern(Term::Response(self.trace.len()))
    }

    fn invoke(&mut self, id: Id, args: Option<Vec<Id>>, depth: usize) -> Eval {
        let term = &self.arena.terms[id];
        if term.symbolic() {
            // Never compare machine-local closure indices across sides.
            for &arg in args.iter().flatten() {
                self.data(arg)?;
            }
            return self.response(Event::Invoke(id, args));
        }
        let Term::Closure(i) = *term else {
            return Err(Unsupported("non-callable value"));
        };
        self.spend(self.closures[i].captured.len(), depth)?;
        let closure = &self.closures[i];
        let mut local = closure.captured.clone();
        match (closure.params, args) {
            (None, None) => {}
            (Some(xs), Some(ids)) if xs.len() == ids.len() => {
                local.extend(xs.iter().copied().zip(ids));
            }
            _ => return Err(Unsupported("closure arity")),
        }
        self.comp(closure.body, &mut local, depth)
    }

    /// Compare a known returned function extensionally over fresh symbolic
    /// inputs. Distinguish its latent trace from work done before return.
    fn result(&mut self, mut id: Id) -> Eval {
        let mut level = 0;
        while let Term::Closure(i) = self.arena.terms[id] {
            let arity = self.closures[i].params.map(<[Sym]>::len);
            self.spend(1 + arity.unwrap_or_default(), level)?;
            self.trace.push(Event::Expose(arity));
            let args = arity
                .map(|n| {
                    (0..n)
                        .map(|slot| self.arena.intern(Term::Argument(level, slot)))
                        .collect::<Result<Vec<_>, _>>()
                })
                .transpose()?;
            id = self.invoke(id, args, level)?;
            level += 1;
        }
        Ok(id)
    }

    fn comp(&mut self, c: &'a Comp, env: &mut Env, depth: usize) -> Eval {
        self.spend(1, depth)?;
        let d = depth + 1;
        match c {
            Comp::Return(v) => self.value(v, env, d),
            Comp::Bind(rhs, x, body) => {
                let id = self.comp(rhs, env, d)?;
                let old = env.insert(*x, id);
                let result = self.comp(body, env, d);
                if let Some(old) = old {
                    env.insert(*x, old);
                } else {
                    env.remove(x);
                }
                result
            }
            Comp::Prim(op, l, r) => {
                let a = self.value(l, env, d)?;
                let b = self.value(r, env, d)?;
                self.data(a)?;
                self.data(b)?;
                self.prim(*op, a, b)
            }
            Comp::StrBuiltin(op, vs) => {
                let args = self.values(vs, env, d, true)?;
                self.builtin(*op, args)
            }
            Comp::Neg(lane, v) => {
                let id = self.value(v, env, d)?;
                let term = match (lane, &self.arena.terms[id]) {
                    (NegLane::Float, Term::Float(bits)) => {
                        Term::Float((-f64::from_bits(*bits)).to_bits())
                    }
                    (NegLane::I64, Term::I64(x)) => Term::I64(x.wrapping_neg()),
                    (NegLane::Int, Term::Int(x)) => {
                        Term::Int(x.checked_neg().ok_or(Unsupported("wide integer"))?)
                    }
                    _ => Term::Neg(*lane, self.data(id)?, self.epoch()),
                };
                self.arena.intern(term)
            }
            Comp::FloatBuiltin(op, v) => {
                let id = self.value(v, env, d)?;
                self.arena
                    .intern(Term::FloatOp(*op, self.data(id)?, self.epoch()))
            }
            Comp::Io(op, args) => {
                let args = self.values(args, env, d, true)?;
                self.response(Event::Io(*op, args))
            }
            Comp::Error(v) => {
                let id = self.value(v, env, d)?;
                self.trace.push(Event::Error(self.data(id)?));
                Err(Stop::Trapped)
            }
            Comp::If(v, y, n) => {
                let id = self.value(v, env, d)?;
                let yes = match self.arena.terms[id] {
                    Term::Bool(b) => b,
                    _ => decide(self.path, Test::Truth(self.data(id)?))?,
                };
                self.comp(if yes { y } else { n }, env, d)
            }
            Comp::Case(v, arms) => {
                let id = self.value(v, env, d)?;
                self.spend(env.len() + arms.len(), d)?;
                let mut local = env.clone();
                for (pat, body) in arms {
                    if self.matches(pat, id, &mut local, d)? {
                        return self.comp(body, &mut local, d);
                    }
                }
                Err(Stop::NoMatch)
            }
            Comp::UnboxedProject(v, k) => {
                let id = self.value(v, env, d)?;
                if self.arena.terms[id].symbolic() {
                    return self.arena.intern(Term::Project(id, *k));
                }
                let Term::Record(fs) = &self.arena.terms[id] else {
                    return Err(Unsupported("symbolic projection"));
                };
                fs.iter()
                    .find(|(name, _)| name == k)
                    .map(|(_, id)| *id)
                    .ok_or(Unsupported("missing field"))
            }
            Comp::Call(f, args) => {
                let fun = *self.defs.get(f).ok_or(Unsupported("external call"))?;
                if fun.params.len() != args.len() {
                    return Err(Unsupported("partial call"));
                }
                // A recursive back edge is a proof obligation on this same
                // pair of functions. Both sides must reach it in the same
                // order with identical arguments and use its answer alike.
                if *f == self.root {
                    let args = self.values(args, env, d, true)?;
                    return self.response(Event::Recur(args));
                }
                let ids = self.values(args, env, d, false)?;
                let mut local = fun.params.iter().copied().zip(ids).collect();
                self.comp(&fun.body, &mut local, d)
            }
            Comp::Lam(xs, body) => self.close(Some(xs), body, env),
            Comp::Force(_) | Comp::App(..) => {
                let (id, args) = match c {
                    Comp::Force(v) => (self.value(v, env, d)?, None),
                    Comp::App(f, vs) => {
                        (self.comp(f, env, d)?, Some(self.values(vs, env, d, false)?))
                    }
                    _ => unreachable!(),
                };
                self.invoke(id, args, d)
            }
            _ => Err(Unsupported("outside strict fragment")),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    Valid,
    Invalid(&'static str),
    Unsupported(&'static str),
    Limited,
}

fn normalize<'a>(
    fun: &'a CoreFn,
    defs: &Definitions<'a>,
    arena: &mut Arena<'a>,
    barriers: bool,
    path: &Path,
    remaining: &mut usize,
) -> Result<(Vec<Event>, Option<Id>), Stop> {
    let mut m = Machine {
        root: fun.name,
        defs,
        arena,
        closures: vec![],
        trace: vec![],
        remaining,
        path,
        barriers,
    };
    let mut env = Env::new();
    m.spend(fun.params.len(), 0)?;
    for (i, x) in fun.params.iter().enumerate() {
        env.insert(*x, m.arena.intern(Term::Param(i))?);
    }
    let result = match m.comp(&fun.body, &mut env, 0).and_then(|id| m.result(id)) {
        Ok(id) => Some(id),
        Err(Stop::Trapped) => None,
        Err(e) => return Err(e),
    };
    Ok((m.trace, result))
}

fn compare(name: Sym, left: &Definitions<'_>, right: &Definitions<'_>, pass: CorePass) -> Verdict {
    let Some(after) = right.get(&name) else {
        return Verdict::Invalid("removed definition");
    };
    let before = left[&name];
    if before.params.len() != after.params.len() || before.dict_arity != after.dict_arity {
        return Verdict::Invalid("changed parameters");
    }
    let run = |barriers| {
        let mut arena = Arena::default();
        let mut pending = vec![Path::new()];
        let mut paths = 1;
        let mut left_steps = STEPS;
        let mut right_steps = STEPS;
        while let Some(mut path) = pending.pop() {
            let a = normalize(before, left, &mut arena, barriers, &path, &mut left_steps);
            let b = normalize(after, right, &mut arena, barriers, &path, &mut right_steps);
            match (a, b) {
                (Err(Stop::Limited), _) | (_, Err(Stop::Limited)) => return Verdict::Limited,
                (Err(Unsupported(reason)), _) | (_, Err(Unsupported(reason))) => {
                    return Verdict::Unsupported(reason)
                }
                (Err(Stop::Split(test)), _) | (_, Err(Stop::Split(test))) => {
                    if paths >= MAX_PATHS {
                        return Verdict::Limited;
                    }
                    paths += 1;
                    path.insert(test, false);
                    pending.push(path.clone());
                    path.insert(test, true);
                    pending.push(path);
                }
                // A symbolic tag outside both exhaustive matches denotes no
                // input. A one-sided fallthrough needs a datatype witness.
                (Err(Stop::NoMatch), Err(Stop::NoMatch)) => {}
                (Err(Stop::NoMatch), _) | (_, Err(Stop::NoMatch)) => {
                    return Verdict::Unsupported("pattern domain")
                }
                (Ok((x, _)), Ok((y, _))) if x != y => {
                    return Verdict::Invalid("changed effect or trap trace")
                }
                (Ok((_, x)), Ok((_, y))) if x != y => return Verdict::Invalid("changed result"),
                (Ok(_), Ok(_)) => {}
                _ => unreachable!("traps are terminal observations"),
            }
        }
        Verdict::Valid
    };
    // Region identity is a proof restriction. A pure value reused across
    // a barrier may still denote the same result. Only diagnose a semantic
    // difference if it survives removal of the region labels.
    let barriers = pass == CorePass::Cse;
    match run(barriers) {
        Verdict::Invalid(_) if barriers => match run(false) {
            Verdict::Valid => Verdict::Unsupported("sharing across an effect or trap"),
            other => other,
        },
        verdict => verdict,
    }
}

// Include the entire pair: an unchanged caller can depend on a changed callee.
// Only successful definition indices are reusable, never skips or failures.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Key {
    language: &'static str,
    validator: &'static str,
    pipeline: Vec<CorePass>,
    pass: CorePass,
    before: [u8; 32],
    after: [u8; 32],
}
static CACHE: LazyLock<Mutex<BTreeMap<Key, BTreeSet<usize>>>> = LazyLock::new(Mutex::default);

fn digest(core: &impl Serialize) -> Result<[u8; 32], String> {
    let mut h = blake3::Hasher::new();
    serde_json::to_writer(&mut h, core).map_err(|e| e.to_string())?;
    Ok(*h.finalize().as_bytes())
}

#[derive(Default)]
struct Report {
    valid: usize,
    invalid: usize,
    unsupported: usize,
    limited: usize,
    cached: usize,
    changed: usize,
    changed_valid: usize,
    reasons: BTreeMap<&'static str, usize>,
    first: Option<String>,
}

impl Report {
    fn check(
        &mut self,
        pass: CorePass,
        pipeline: &[CorePass],
        before: &Core,
        after: &Core,
    ) -> Result<(), String> {
        let key = Key {
            language: LANGUAGE,
            validator: VALIDATOR,
            pipeline: pipeline.to_vec(),
            pass,
            before: digest(before)?,
            after: digest(after)?,
        };
        let cache = || {
            CACHE
                .lock()
                .map_err(|_| "validator cache poisoned".to_owned())
        };
        let mut successes = cache()?.get(&key).cloned().unwrap_or_default();
        self.cached = successes.len();
        let left = before
            .fns
            .iter()
            .map(|f| (f.name, f))
            .collect::<Definitions<'_>>();
        let right = after
            .fns
            .iter()
            .map(|f| (f.name, f))
            .collect::<Definitions<'_>>();
        if left.len() != before.fns.len() || right.len() != after.fns.len() {
            return Err("duplicate definition".to_owned());
        }
        for (i, f) in before.fns.iter().enumerate() {
            let changed = match right.get(&f.name) {
                Some(after) if key.before != key.after => digest(f)? != digest(*after)?,
                Some(_) => false,
                None => true,
            };
            self.changed += usize::from(changed);
            if successes.contains(&i) {
                self.changed_valid += usize::from(changed);
                continue;
            }
            match compare(f.name, &left, &right, pass) {
                Verdict::Valid => {
                    successes.insert(i);
                    self.changed_valid += usize::from(changed);
                }
                Verdict::Unsupported(reason) => {
                    self.unsupported += 1;
                    *self.reasons.entry(reason).or_default() += 1;
                }
                Verdict::Limited => self.limited += 1,
                Verdict::Invalid(diff) => {
                    self.invalid += 1;
                    self.first
                        .get_or_insert_with(|| format!("{}: {diff}", f.name));
                }
            }
        }
        for name in right.keys().filter(|k| !left.contains_key(k)) {
            self.invalid += 1;
            self.changed += 1;
            self.first
                .get_or_insert_with(|| format!("{name}: added definition"));
        }
        self.valid = successes.len();
        if !successes.is_empty() {
            let mut entries = cache()?;
            if entries.len() >= CACHE_PAIRS {
                entries.pop_first();
            }
            entries.insert(key, successes);
        }
        Ok(())
    }
}

/// Compare two independently verified programs, without modifying either.
///
/// # Errors
/// Reports the first semantic difference or an infrastructure failure.
pub fn verify(
    pass: CorePass,
    pipeline: &[CorePass],
    before: &Core,
    after: &Core,
) -> Result<(), String> {
    let mut r = Report::default();
    let check = on_core_stack(|| r.check(pass, pipeline, before, after));
    let name = pass.name();
    eprintln!(
        "verify-opt pass={name} valid={} invalid={} unsupported={} limited={} infrastructure={} cached={} changed={} changed_valid={}",
        r.valid,r.invalid,r.unsupported,r.limited,usize::from(check.is_err()),r.cached,r.changed,r.changed_valid
    );
    for (reason, count) in &r.reasons {
        eprintln!("verify-opt-skip pass={name} count={count} reason={reason}");
    }
    check.map_err(|e| format!("validator infrastructure failure in {name}: {e}"))?;
    if let Some(diff) = r.first {
        return Err(format!("optimizer validation failed in {name} for {diff}"));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
