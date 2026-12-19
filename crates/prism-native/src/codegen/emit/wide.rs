//! Plan straight-line direct calls before emitting any code. The ordinary
//! entry remains available to closures, recursion and opaque callers. A
//! worker is generated only from its own verified signature and leaf body,
//! so the sharded backend never depends on transitive callers.
use super::{
    fv, is_free_monad_driver, rt, Builtin, Cg, Comp, CoreFn, CorePat, IntOp, Isa, LoweredCore,
    Regs, Sym, Value,
};
use crate::codegen::abi::{idx64, WORD_BYTES};
use crate::codegen::isa::{Convert32, Lane, VectorOp, WideIsa, VECTOR_WORDS};
use crate::codegen::mangle::wide_symbol;
use prism_common::worklist;
use prism_core::core::simd::Lane as Elements;
use prism_core::core::tailrec::reassoc;
use prism_core::core::{NativeShape as Shape, NativeSignature as Signature};
use prism_syntax::names::ENTRY_POINT;
use std::collections::BTreeMap;
use std::mem;
use std::slice;

pub(super) type Workers = BTreeMap<Sym, Signature>;
type Scope = BTreeMap<Sym, Slots>;
type Word = usize;

#[derive(Clone)]
struct Slots {
    shape: Shape,
    words: Vec<Word>,
    literal: Option<i64>,
}

// Scalar emission must not discover closures or hide aggregate operands.
fn scalar_operands(c: &Comp) -> bool {
    let atomic = |v: &Value| {
        matches!(
            v,
            Value::Var(_)
                | Value::Int(_)
                | Value::I64(_)
                | Value::U64(_)
                | Value::Float(_)
                | Value::Bool(_)
                | Value::Unit
                | Value::Str(_)
        )
    };
    match c {
        Comp::Io(_, vs) | Comp::StrBuiltin(_, vs) => vs.iter().all(atomic),
        Comp::Prim(_, x, y) => atomic(x) && atomic(y),
        Comp::Neg(_, x) | Comp::FloatBuiltin(_, x) => atomic(x),
        _ => false,
    }
}

// The word and vector leaves of a shape, left to right.
fn each_lane(shape: &Shape, mut each: impl FnMut(Lane)) {
    let mut pending = Vec::new();
    let mut next = Some(shape);
    while let Some(shape) = next {
        match shape {
            Shape::Word => each(Lane::Word),
            Shape::Vector => each(Lane::Vector),
            Shape::Product(fields) => pending.extend(fields.iter().rev()),
        }
        next = pending.pop();
    }
}

fn lanes(shape: &Shape, out: &mut Vec<Lane>) {
    each_lane(shape, |lane| out.push(lane));
}

fn width(shape: &Shape) -> usize {
    let mut words = 0;
    each_lane(shape, |lane| words += lane.words());
    words
}

fn result_lane(shape: &Shape) -> Lane {
    match shape {
        Shape::Word => Lane::Word,
        Shape::Vector => Lane::Vector,
        Shape::Product(_) => Lane::Fields(width(shape)),
    }
}

enum Step<'a> {
    Literal(&'a Value),
    Scalar(&'a Comp, Vec<(Sym, Word)>),
    Count(bool, Vec<Word>),
    Call(Sym, Vec<(Lane, Vec<Word>)>, Lane),
    Load(Word, Word),
    Store(Word, Word, [Word; VECTOR_WORDS]),
    Splat(Elements, Word),
    Extract(Elements, Word, Word, usize),
    Binary(
        VectorOp,
        Elements,
        [Word; VECTOR_WORDS],
        [Word; VECTOR_WORDS],
    ),
}

enum Part<'a> {
    Value(&'a Value),
    Tuple(usize),
}

// The value was not planned: the function keeps its ordinary entry.
struct Unplanned;

#[derive(Default)]
struct Plan<'a> {
    steps: Vec<Step<'a>>,
    next: Word,
    called: bool,
}

impl<'a> Plan<'a> {
    fn reserve(&mut self, shape: Shape) -> Slots {
        let start = self.next;
        self.next += width(&shape);
        Slots {
            shape,
            words: (start..self.next).collect(),
            literal: None,
        }
    }
    fn value(&mut self, env: &Scope, v: &'a Value) -> Option<Slots> {
        if !matches!(v, Value::UnboxedTuple(_)) {
            return self.atom(env, v);
        }
        let mut parts = worklist::try_run(Part::Value(v), |part, pending, parts| {
            match part {
                Part::Value(Value::UnboxedTuple(fields)) => {
                    pending.push(Part::Tuple(parts.len()));
                    pending.extend(fields.iter().rev().map(Part::Value));
                }
                Part::Value(v) => parts.push(self.atom(env, v).ok_or(Unplanned)?),
                Part::Tuple(start) => {
                    let mut shapes = vec![];
                    let mut words = vec![];
                    for part in parts.drain(start..) {
                        shapes.push(part.shape);
                        words.extend(part.words);
                    }
                    parts.push(Slots {
                        shape: Shape::Product(shapes),
                        words,
                        literal: None,
                    });
                }
            }
            Ok::<(), Unplanned>(())
        })
        .ok()?;
        parts.pop()
    }

    fn atom(&mut self, env: &Scope, v: &'a Value) -> Option<Slots> {
        match v {
            Value::Var(n) => env.get(n).cloned(),
            Value::UnboxedTuple(_)
            | Value::Thunk(_)
            | Value::Ctor(..)
            | Value::Tuple(_)
            | Value::UnboxedRecord(_) => None,
            _ => {
                self.steps.push(Step::Literal(v));
                let mut slot = self.reserve(Shape::Word);
                if let Value::Int(i) = v {
                    slot.literal = Some(*i);
                }
                Some(slot)
            }
        }
    }

    fn vector(&mut self, b: Builtin, args: &[Slots]) -> Option<Slots> {
        match args {
            [x] if x.shape == Shape::Word => {
                let kind = match b {
                    Builtin::SimdFSplat => Elements::F64x2,
                    Builtin::SimdISplat => Elements::I64x2,
                    Builtin::SimdF32Splat => Elements::F32x4,
                    Builtin::SimdI32Splat => Elements::I32x4,
                    _ => return None,
                };
                self.steps.push(Step::Splat(kind, x.words[0]));
            }
            [x, i] if x.shape == Shape::Vector && i.shape == Shape::Word => {
                let kind = match b {
                    Builtin::SimdFExtract => Elements::F64x2,
                    Builtin::SimdIExtract => Elements::I64x2,
                    Builtin::SimdF32Extract => Elements::F32x4,
                    Builtin::SimdI32Extract => Elements::I32x4,
                    _ => return None,
                };
                let index = usize::try_from(i.literal?).ok()?;
                let per_word = kind.count() / VECTOR_WORDS;
                self.steps.push(Step::Extract(
                    kind,
                    *x.words.get(index / per_word)?,
                    i.words[0],
                    index % per_word,
                ));
                return Some(self.reserve(Shape::Word));
            }
            [x, y] if x.shape == Shape::Vector && y.shape == Shape::Vector => {
                let (op, kind) = match b {
                    Builtin::SimdFAdd => (VectorOp::FAdd, Elements::F64x2),
                    Builtin::SimdFSub => (VectorOp::FSub, Elements::F64x2),
                    Builtin::SimdFMul => (VectorOp::FMul, Elements::F64x2),
                    Builtin::SimdFMin => (VectorOp::SelectLt, Elements::F64x2),
                    Builtin::SimdFMax => (VectorOp::SelectGt, Elements::F64x2),
                    Builtin::SimdIAdd => (VectorOp::Add, Elements::I64x2),
                    Builtin::SimdISub => (VectorOp::Sub, Elements::I64x2),
                    Builtin::SimdIAnd => (VectorOp::And, Elements::I64x2),
                    Builtin::SimdIOr => (VectorOp::Or, Elements::I64x2),
                    Builtin::SimdIXor => (VectorOp::Xor, Elements::I64x2),
                    Builtin::SimdF32Add => (VectorOp::FAdd, Elements::F32x4),
                    Builtin::SimdF32Sub => (VectorOp::FSub, Elements::F32x4),
                    Builtin::SimdF32Mul => (VectorOp::FMul, Elements::F32x4),
                    Builtin::SimdF32Min => (VectorOp::SelectLt, Elements::F32x4),
                    Builtin::SimdF32Max => (VectorOp::SelectGt, Elements::F32x4),
                    Builtin::SimdI32Add => (VectorOp::Add, Elements::I32x4),
                    Builtin::SimdI32Sub => (VectorOp::Sub, Elements::I32x4),
                    Builtin::SimdI32And => (VectorOp::And, Elements::I32x4),
                    Builtin::SimdI32Or => (VectorOp::Or, Elements::I32x4),
                    Builtin::SimdI32Xor => (VectorOp::Xor, Elements::I32x4),
                    _ => return None,
                };
                self.steps.push(Step::Binary(
                    op,
                    kind,
                    x.words.as_slice().try_into().ok()?,
                    y.words.as_slice().try_into().ok()?,
                ));
            }
            _ => return None,
        }
        Some(self.reserve(Shape::Vector))
    }

    fn call(
        &mut self,
        env: &Scope,
        name: Sym,
        args: &'a [Value],
        sig: &Signature,
    ) -> Option<Slots> {
        if args.len() != sig.params.len() {
            return None;
        }
        let mut inputs = vec![];
        for (arg, shape) in args.iter().zip(&sig.params) {
            let value = self.value(env, arg)?;
            if &value.shape != shape {
                return None;
            }
            let mut parts = vec![];
            lanes(shape, &mut parts);
            let mut words = value.words.into_iter();
            for lane in parts {
                inputs.push((lane, words.by_ref().take(lane.words()).collect()));
            }
        }
        self.called = true;
        self.steps
            .push(Step::Call(name, inputs, result_lane(&sig.result)));
        Some(self.reserve(sig.result.clone()))
    }

    fn block(&mut self, mut env: Scope, mut c: &'a Comp, workers: &Workers) -> Option<Slots> {
        // Binds waiting on a nested block, each with the scope it resumes in.
        let mut outer: Vec<(Scope, Sym, &'a Comp)> = Vec::new();
        loop {
            let (rhs, bind) = match c {
                Comp::Bind(rhs, name, tail) => (&**rhs, Some((*name, &**tail))),
                _ => (c, None),
            };
            if let Comp::Case(Value::Var(n), arms) = rhs {
                let (inner, body) = Self::fields(&env, *n, arms)?;
                match bind {
                    Some((name, tail)) => outer.push((mem::replace(&mut env, inner), name, tail)),
                    None => env = inner,
                }
                c = body;
                continue;
            }
            let value = self.step(&env, rhs, workers)?;
            let (name, tail) = if let Some(bind) = bind {
                bind
            } else {
                let Some((scope, name, tail)) = outer.pop() else {
                    return Some(value);
                };
                env = scope;
                (name, tail)
            };
            env.insert(name, value);
            c = tail;
        }
    }

    // Open a product scrutinee: the scope its one arm runs in, and that arm.
    fn fields(env: &Scope, n: Sym, arms: &'a [(CorePat, Comp)]) -> Option<(Scope, &'a Comp)> {
        let [(CorePat::Tuple(names), body)] = arms else {
            return None;
        };
        let scrut = env.get(&n)?;
        let Shape::Product(fields) = &scrut.shape else {
            return None;
        };
        if names.len() != fields.len() {
            return None;
        }
        let mut inner = env.clone();
        let mut words = scrut.words.iter().copied();
        for (name, shape) in names.iter().zip(fields) {
            let part = words.by_ref().take(width(shape)).collect();
            if let Some(name) = name {
                inner.insert(
                    *name,
                    Slots {
                        shape: shape.clone(),
                        words: part,
                        literal: None,
                    },
                );
            }
        }
        Some((inner, body))
    }

    fn buffer(&mut self, env: &Scope, op: Builtin, args: &'a [Value]) -> Option<Slots> {
        let [buffer, index, rest @ ..] = args else {
            return None;
        };
        let buffer = self.value(env, buffer)?;
        let index = self.value(env, index)?;
        if buffer.shape != Shape::Word || index.shape != Shape::Word {
            return None;
        }
        self.called = true;
        let (buf, at) = (buffer.words[0], index.words[0]);
        match (op, rest) {
            (Builtin::TbufLoad2 | Builtin::IbufLoad2, []) => {
                self.steps.push(Step::Load(buf, at));
                Some(self.reserve(Shape::Vector))
            }
            (Builtin::TbufStore2 | Builtin::IbufStore2, [v]) => {
                let v = self.value(env, v)?;
                if v.shape != Shape::Vector {
                    return None;
                }
                self.steps
                    .push(Step::Store(buf, at, v.words.try_into().ok()?));
                Some(self.reserve(Shape::Word))
            }
            _ => None,
        }
    }

    fn vector_op(env: &Scope, b: Builtin, args: &[Value]) -> bool {
        matches!(
            b,
            Builtin::SimdFSplat
                | Builtin::SimdISplat
                | Builtin::SimdF32Splat
                | Builtin::SimdI32Splat
        ) || args.iter().any(
            |v| matches!(v, Value::Var(n) if env.get(n).is_some_and(|s| s.shape == Shape::Vector)),
        )
    }

    fn step(&mut self, env: &Scope, c: &'a Comp, workers: &Workers) -> Option<Slots> {
        match c {
            Comp::Return(v) => self.value(env, v),
            Comp::Call(name, args) => self.call(env, *name, args, workers.get(name)?),
            Comp::Dup(v) | Comp::Drop(v) => {
                let slot = self.value(env, v)?;
                let mut parts = vec![];
                lanes(&slot.shape, &mut parts);
                let mut words = slot.words.into_iter();
                let mut counted = vec![];
                for part in parts {
                    let chunk = words.by_ref().take(part.words());
                    if part == Lane::Word {
                        counted.extend(chunk);
                    } else {
                        chunk.for_each(drop);
                    }
                }
                self.steps
                    .push(Step::Count(matches!(c, Comp::Dup(_)), counted));
                Some(self.reserve(Shape::Word))
            }
            Comp::StrBuiltin(b, args) if packed_buffer(*b) => self.buffer(env, *b, args),
            Comp::StrBuiltin(b, args) if Self::vector_op(env, *b, args) => {
                let args = args
                    .iter()
                    .map(|a| self.value(env, a))
                    .collect::<Option<Vec<_>>>()?;
                self.vector(*b, &args)
            }
            _ if scalar_operands(c) => {
                let mut inputs = vec![];
                for n in fv::comp(c) {
                    let slot = env.get(&n)?;
                    if slot.shape != Shape::Word {
                        return None;
                    }
                    inputs.push((n, slot.words[0]));
                }
                self.steps.push(Step::Scalar(c, inputs));
                Some(self.reserve(Shape::Word))
            }
            _ => None,
        }
    }

    fn build(
        f: &CoreFn,
        body: &'a Comp,
        sig: &Signature,
        workers: &Workers,
    ) -> Option<(Self, Slots)> {
        let mut env = Scope::new();
        let mut plan = Self::default();
        for (name, shape) in f.params.iter().zip(&sig.params) {
            if width(shape) == 0 {
                return None;
            }
            env.insert(*name, plan.reserve(shape.clone()));
        }
        let result = plan.block(env, body, workers)?;
        (result.shape == sig.result && !result.words.is_empty()).then_some((plan, result))
    }
}

pub(super) fn workers(core: &LoweredCore) -> Workers {
    let mut out = Workers::new();
    if core.aggregate_signatures().is_empty() {
        return out;
    }
    for f in &core.fns {
        if let Some(sig) = core.aggregate_signatures().get(&f.name) {
            if f.name.as_str() != ENTRY_POINT
                && !is_free_monad_driver(f.name.as_str())
                && Plan::build(f, &reassoc(&f.body), sig, &Workers::new()).is_some()
            {
                out.insert(f.name, sig.clone());
            }
        }
    }
    out
}

impl<I: Isa> Cg<'_, I> {
    fn emit_steps(
        &mut self,
        isa: &dyn WideIsa,
        plan: Plan<'_>,
        mut regs: Vec<String>,
    ) -> Result<Vec<String>, String> {
        for step in plan.steps {
            match step {
                Step::Literal(v) => regs.push(self.value(&Regs::default(), v)?),
                Step::Scalar(c, inputs) => {
                    let mut env = Regs::default();
                    for (n, i) in inputs {
                        env.insert(n, regs[i].clone());
                    }
                    regs.push(self.lower(&env, c)?);
                }
                Step::Count(dup, words) => {
                    for i in words {
                        self.isa.call_void(
                            &mut self.b,
                            if dup { rt::RC_INC } else { rt::RC_DEC },
                            slice::from_ref(&regs[i]),
                        );
                    }
                    regs.push(self.isa.fresh_zero(&mut self.b));
                }
                Step::Load(buf, at) => {
                    let args = [regs[buf].clone(), self.untag(&regs[at])];
                    self.used_rt.insert(rt::TBUF_READ_PAIR.into());
                    let addr = self.dst(|i, b, d| i.call(b, d, rt::TBUF_READ_PAIR, &args));
                    let base = self.dst(|i, b, d| i.inttoptr(b, d, &addr));
                    // Both words borrow the checked slice until the buffer drop.
                    for n in 0..VECTOR_WORDS {
                        let ptr = self.dst(|i, b, d| i.gep(b, d, &base, idx64(n) * WORD_BYTES));
                        regs.push(self.dst(|i, b, d| i.load(b, d, &ptr)));
                    }
                    self.rc_dec(&regs[buf]);
                    self.rc_dec(&regs[at]);
                }
                Step::Store(buf, at, [lo, hi]) => {
                    let args = [
                        regs[buf].clone(),
                        self.untag(&regs[at]),
                        regs[lo].clone(),
                        regs[hi].clone(),
                    ];
                    self.used_rt.insert(rt::TBUF_WRITE_PAIR.into());
                    regs.push(self.dst(|i, b, d| i.call(b, d, rt::TBUF_WRITE_PAIR, &args)));
                    self.rc_dec(&regs[buf]);
                    self.rc_dec(&regs[at]);
                }
                Step::Splat(kind, i) => {
                    let mut bits = self.unbox(&regs[i]);
                    self.rc_dec(&regs[i]);
                    if kind == Elements::F32x4 {
                        bits = isa.convert32(&mut self.b, Convert32::NarrowFloat, &bits);
                    }
                    if kind.count() > VECTOR_WORDS {
                        let mask = self.isa.const_int(&mut self.b, i64::from(u32::MAX));
                        let low = self.dst(|i, b, d| i.bin(b, d, IntOp::And, &bits, &mask));
                        let shift = self.isa.const_int(&mut self.b, i64::from(u32::BITS));
                        let high = self.dst(|i, b, d| i.bin(b, d, IntOp::Shl, &low, &shift));
                        bits = self.dst(|i, b, d| i.bin(b, d, IntOp::Or, &low, &high));
                    }
                    regs.extend([bits.clone(), bits]);
                }
                Step::Extract(kind, i, index, half) => {
                    let mut bits = regs[i].clone();
                    if half != 0 {
                        let shift = self.isa.const_int(&mut self.b, i64::from(u32::BITS));
                        bits = self.dst(|i, b, d| i.bin(b, d, IntOp::Ashr, &bits, &shift));
                    }
                    let raw = match kind {
                        Elements::I32x4 => isa.convert32(&mut self.b, Convert32::SignExtend, &bits),
                        Elements::F32x4 => isa.convert32(&mut self.b, Convert32::WidenFloat, &bits),
                        _ => bits,
                    };
                    self.rc_dec(&regs[index]);
                    regs.push(self.box_i64(&raw));
                }
                Step::Binary(op, kind, left, right) => {
                    let x = isa.pack(&mut self.b, &left.map(|i| regs[i].clone()), Lane::Vector);
                    let y = isa.pack(&mut self.b, &right.map(|i| regs[i].clone()), Lane::Vector);
                    let value = isa.vector_binary(&mut self.b, op, kind, &x, &y);
                    regs.extend(isa.unpack(&mut self.b, &value, Lane::Vector));
                }
                Step::Call(name, args, result) => {
                    let inputs = args
                        .into_iter()
                        .map(|(lane, ids)| {
                            let values =
                                ids.into_iter().map(|j| regs[j].clone()).collect::<Vec<_>>();
                            (
                                if lane == Lane::Word {
                                    values[0].clone()
                                } else {
                                    isa.pack(&mut self.b, &values, lane)
                                },
                                lane,
                            )
                        })
                        .collect::<Vec<_>>();
                    let dst = self.b.tmp();
                    isa.invoke(
                        &mut self.b,
                        &dst,
                        &wide_symbol(name.as_str()),
                        &inputs,
                        result,
                    );
                    if result == Lane::Word {
                        regs.push(dst);
                    } else {
                        regs.extend(isa.unpack(&mut self.b, &dst, result));
                    }
                }
            }
        }
        debug_assert_eq!(regs.len(), plan.next);
        Ok(regs)
    }

    pub(super) fn direct_body(
        &mut self,
        f: &CoreFn,
        body: &Comp,
        worker: bool,
    ) -> Result<Option<String>, String> {
        let Some(isa) = self.isa.wide() else {
            return Ok(None);
        };
        if is_free_monad_driver(f.name.as_str()) {
            return Ok(None);
        }
        let (name, sig) = if worker {
            let Some(sig) = self.workers.get(&f.name) else {
                return Ok(None);
            };
            (wide_symbol(f.name.as_str()), sig.clone())
        } else {
            if !has_direct_call(body, &self.workers) {
                return Ok(None);
            }
            (
                Self::sym(f.name.as_str()),
                Signature {
                    params: vec![Shape::Word; f.params.len()],
                    result: Shape::Word,
                },
            )
        };
        let Some((plan, out)) = Plan::build(f, body, &sig, &self.workers) else {
            return Ok(None);
        };
        if !worker && !plan.called {
            return Ok(None);
        }
        self.b.reset();
        let mut parts = vec![];
        for shape in &sig.params {
            lanes(shape, &mut parts);
        }
        let params = parts
            .into_iter()
            .enumerate()
            .map(|(n, k)| (format!("%a{n}"), k))
            .collect::<Vec<_>>();
        let lane = result_lane(&sig.result);
        let header = isa.define(&name, &params, lane);
        self.isa.open_entry(&mut self.b);
        let mut inputs = vec![];
        for (p, k) in params {
            if k == Lane::Word {
                inputs.push(p);
            } else {
                inputs.extend(isa.unpack(&mut self.b, &p, k));
            }
        }
        let regs = self.emit_steps(isa, plan, inputs)?;
        let words = out
            .words
            .into_iter()
            .map(|i| regs[i].clone())
            .collect::<Vec<_>>();
        let result = if lane == Lane::Word {
            words[0].clone()
        } else {
            isa.pack(&mut self.b, &words, lane)
        };
        isa.finish(&mut self.b, &result, lane);
        Ok(Some(format!(
            "{header}{}{}",
            self.b.body,
            self.isa.fn_close()
        )))
    }
}

const fn packed_buffer(op: Builtin) -> bool {
    matches!(
        op,
        Builtin::TbufLoad2 | Builtin::IbufLoad2 | Builtin::TbufStore2 | Builtin::IbufStore2
    )
}

fn has_direct_call(mut c: &Comp, workers: &Workers) -> bool {
    let eligible = |rhs: &Comp| match rhs {
        Comp::Call(name, _) => workers.contains_key(name),
        Comp::StrBuiltin(b, _) => packed_buffer(*b),
        _ => false,
    };
    while let Comp::Bind(rhs, _, tail) = c {
        if eligible(rhs) {
            return true;
        }
        c = tail;
    }
    eligible(c)
}
