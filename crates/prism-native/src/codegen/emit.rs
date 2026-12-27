// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

//! Backend-neutral lowering walker. All semantic decisions (tagging, closure
//! layout, case dispatch, RC, tail calls) live here. An `Isa` impl supplies
//! only the instructions of its target (LLVM via inkwell or MLIR's llvm
//! dialect as text). The two targets differ structurally in one place: LLVM
//! merges control flow with phi nodes, MLIR with block arguments, abstracted
//! as `jump_merge`/`open_merge`.

use std::collections::{BTreeMap, BTreeSet};
#[cfg(feature = "mlir")]
use std::fmt::Write;
use std::mem::size_of;
use std::slice;

mod buffer_loop;
mod pipeline;
use super::mangle::unique_loop;
use buffer_loop::Phase;
mod scalar;
mod wide;
pub(crate) use pipeline::{
    closure_summary_with_isa, emit_closure_adapters_with_isa, emit_closure_dispatch_with_isa,
    emit_lowered_with_isa, emit_selected_plan_with_isa, emit_selected_with_isa,
    plan_closures_from_summaries_with_isa, plan_closures_with_isa, ClosurePlan,
    SelectedEmissionError,
};
pub use pipeline::{emit_with_isa, ClosureSummary};

const CLOSURE_TAG_SCHEME: &[u8] = b"prism-closure-tag-v1";
const CLOSURE_TAG_MASK: u64 = i64::MAX.cast_unsigned();

use super::abi::{
    ctor_tag, field_slot_off, idx64, require_scalar_plan, scalar_plan, ScalarPlan, ARITY_OFF,
    NULL_WORD, RESERVED_HEAP_TAGS, TAG_OFF,
};
use super::dispatch::partial_app_body;
use super::isa::{Buf, Cmp, FloatBinOp, FloatIntrinsic, IntOp, Isa};
use super::rt;
use prism_common::sym::Sym;
use prism_common::worklist::{Descend, Stack, Stk};
#[cfg(feature = "mlir")]
use prism_common::{ASCII_PRINTABLE_HI, ASCII_PRINTABLE_LO};
use prism_core::core::arena_escape::ArenaFacts;
use prism_core::core::ranges::{Fact, Scope, TAGGED_INT_VALUE_BITS};

use prism_core::core::builtins::{builtin, AbiArg, AbiResult, Builtin, BuiltinKind, FloatOp};
use prism_core::core::effect_abi::{is_free_monad_driver, EOP};
use prism_core::core::tailrec::{
    loops_as_tail_call, trmc_mode, trmc_resumption_safe, trmc_shape, TrmcMode, TrmcShape,
};
use prism_core::core::{fv, Comp, CoreFn, CoreOp, CorePat, IoOp, LoweredCore, NegLane, Value};
use prism_core::types::{CtorInfo, Type};
use prism_syntax::kw;
use prism_syntax::names::generated_param;

// Variable identity stays `Sym` end-to-end; the value is the SSA register name
// (`%t3`, `%a0`, ...), the legitimate output-edge text.
// Keep representation facts local to the binding. Rebinding a parameter,
// capture or pattern variable always clears a previous proof. These facts
// only suppress machine operations after the ownership check has run.
#[derive(Clone, Default)]
struct Regs {
    buffer_loop: Option<Phase>,
    // Untagged alternatives for the private worker's bounded integers.
    // Ordinary calls, exits and ownership operations keep the word ABI.
    raw_ints: BTreeMap<Sym, String>,
    ranges: Scope,
    floats: BTreeSet<Sym>,
    bindings: BTreeMap<Sym, (String, bool)>,
    // Verified dups spent by the read-only instruction being lowered.
    loan: BTreeSet<Sym>,
    // Cancelled dups whose read is further along the bind spine.
    pending: BTreeMap<Sym, usize>,
}

// How many steps past a dup the emitter looks for the read that spends it.
const LOAN_WINDOW: usize = 32;

// A form that holds computations of its own, as opposed to one whose operands
// are all values.
const fn nests(c: &Comp) -> bool {
    matches!(
        c,
        Comp::Bind(..) | Comp::If(..) | Comp::App(..) | Comp::Case(..) | Comp::WithReuse { .. }
    )
}

// One step of building an aggregate value: emit a value, or allocate the cell
// for a value whose last `usize` field words are ready.
enum Build<'v> {
    Open(&'v Value),
    Close(&'v Value, usize),
}

fn first_step(c: &Comp) -> &Comp {
    match c {
        Comp::Bind(first, _, _) => first,
        _ => c,
    }
}

// Whether `head` observes `x` exactly once without capturing or consuming it.
fn reads_once(head: &Comp, x: Sym) -> bool {
    let is_x = |v: &Value| matches!(v, Value::Var(y) if *y == x);
    match head {
        Comp::StrBuiltin(op, args) if op.reads_arguments() => {
            args.iter().filter(|v| is_x(v)).count() == 1
        }
        Comp::Prim(_, a, b) => is_x(a) != is_x(b),
        Comp::RefGet(v) => is_x(v),
        _ => false,
    }
}

// A step that cannot suspend, branch or release a cell it does not name.
const fn loan_transparent(head: &Comp) -> bool {
    match head {
        Comp::Prim(..)
        | Comp::FloatBuiltin(..)
        | Comp::Neg(..)
        | Comp::Dup(_)
        | Comp::Return(_) => true,
        Comp::StrBuiltin(op, _) => op.reads_arguments(),
        _ => false,
    }
}

// RC insertion has proved a live owner by emitting a dup. Find the read
// that spends it, counting steps along the bind spine. Dups and reads of
// the same name pair innermost first. Any other mention of the name, or a
// step that could suspend, keeps the retain. Only the adjacent step may be
// the tail of the spine.
fn loan_distance(x: Sym, rest: &Comp) -> Option<usize> {
    let mut depth = 0_usize;
    let mut c = rest;
    for distance in 0..LOAN_WINDOW {
        let (head, next) = match c {
            Comp::Bind(head, name, tail) => (&**head, Some((*name, &**tail))),
            _ => (c, None),
        };
        if matches!(head, Comp::Dup(Value::Var(y)) if *y == x) {
            depth += 1;
        } else if reads_once(head, x) {
            if depth == 0 {
                return (distance == 0 || next.is_some()).then_some(distance);
            }
            depth -= 1;
        } else if !loan_transparent(head) || fv::comp(head).contains(&x) {
            return None;
        }
        let (name, tail) = next?;
        if name == x {
            return None;
        }
        c = tail;
    }
    None
}

fn binding_result(mut rhs: &Comp) -> &Comp {
    while let Comp::Bind(_, _, tail) = rhs {
        rhs = tail;
    }
    rhs
}

impl Regs {
    fn get(&self, name: &Sym) -> Option<&String> {
        self.bindings.get(name).map(|(reg, _)| reg)
    }

    fn insert(&mut self, name: Sym, reg: String) {
        self.raw_ints.remove(&name);
        self.floats.remove(&name);
        self.ranges.insert(name, Fact::Unknown);
        self.bindings.insert(name, (reg, false));
    }

    fn loaned(&self, v: &Value) -> bool {
        matches!(v, Value::Var(x) if self.loan.contains(x))
    }

    // Hand `head` every pending loan it reads. A name the adjacent dup
    // already lent keeps its pending count for a later read.
    fn lend(&self, head: &Comp) -> Self {
        let mut next = self.clone();
        for name in self.pending.keys() {
            if self.loan.contains(name) || !reads_once(head, *name) {
                continue;
            }
            next.loan.insert(*name);
            if let Some(count) = next.pending.get_mut(name) {
                *count -= 1;
                if *count == 0 {
                    next.pending.remove(name);
                }
            }
        }
        next
    }

    fn immediate(&self, v: &Value) -> bool {
        match v {
            Value::Var(x) => self
                .bindings
                .get(x)
                .is_some_and(|(_, immediate)| *immediate),
            _ => v.literal_scalar_type().is_some_and(|ty| {
                matches!(
                    scalar_plan(&ty),
                    Ok(ScalarPlan::ZeroWord | ScalarPlan::TaggedImmediate)
                )
            }),
        }
    }

    fn bind(&self, name: Sym, reg: String, rhs: &Comp) -> Self {
        // An inlined expression can end in a comparison after local binds.
        // Only look up aliases in the scope that actually introduced them.
        let immediate = match binding_result(rhs) {
            Comp::Return(v) if !matches!(rhs, Comp::Bind(..)) => self.immediate(v),
            Comp::Io(
                IoOp::Print
                | IoOp::PrintF
                | IoOp::PrintS
                | IoOp::PrintNl
                | IoOp::Srand
                | IoOp::Rand,
                _,
            )
            | Comp::RefSet(..)
            | Comp::Dup(_)
            | Comp::Drop(_) => true,
            Comp::StrBuiltin(b, _) => matches!(b.abi().result(), AbiResult::RetagImmediate),
            Comp::Prim(op, _, _) => matches!(
                op,
                CoreOp::Eq
                    | CoreOp::Ne
                    | CoreOp::Lt
                    | CoreOp::Le
                    | CoreOp::Gt
                    | CoreOp::Ge
                    | CoreOp::Eqf
                    | CoreOp::Nef
                    | CoreOp::Ltf
                    | CoreOp::Lef
                    | CoreOp::Gtf
                    | CoreOp::Gef
            ),
            _ => false,
        };
        let mut next = self.clone();
        next.loan.clear();
        next.raw_ints.remove(&name);
        next.floats.remove(&name);
        let small = next.ranges.bind(name, rhs).immediate();
        next.bindings.insert(name, (reg, immediate || small));
        next
    }
}

fn closure_tag(owner: Sym, ordinal: usize) -> usize {
    let mut hasher = blake3::Hasher::new();
    hasher.update(CLOSURE_TAG_SCHEME);
    hasher.update(owner.as_str().as_bytes());
    hasher.update(&ordinal.to_le_bytes());
    let mut bytes = [0; size_of::<u64>()];
    bytes.copy_from_slice(&hasher.finalize().as_bytes()[..size_of::<u64>()]);
    let mut tag = u64::from_le_bytes(bytes) & CLOSURE_TAG_MASK;
    while RESERVED_HEAP_TAGS
        .iter()
        .any(|(_, reserved)| tag == reserved.cast_unsigned())
    {
        tag = (tag + 1) & CLOSURE_TAG_MASK;
    }
    usize::try_from(tag).expect("closure tags fit the native target word")
}

#[derive(Clone, Debug)]
pub(crate) enum LamBody {
    // An ordinary closure.
    Core(Comp),
    // A curry adapter for under-application. Once saturated with its remaining
    // params it forwards all captured-plus-remaining values to `target` (an
    // index into `lams`), which has the full arity.
    Curry { target: usize },
}

#[derive(Clone, Debug)]
pub(crate) struct LamInfo {
    pub tag: usize,
    pub owner: Sym,
    pub params: Vec<Sym>,
    pub free_vars: Vec<Sym>,
    pub body: LamBody,
}

// TRMC (tail recursion modulo constructor / addition). A function whose
// recursive call feeds exactly one constructor field in tail position, like
// `Cons(y, map(f, rest))`, is split into `prism_N` (a thin wrapper) and
// `prismtrmc_N(args.., hole)`: each step allocates the constructor with a zero
// placeholder in the recursive field, stores the cell into the incoming hole,
// and musttail-recurses on the placeholder's address. Base cases store their
// result into the hole. The wrapper passes a stack slot as the first hole and
// returns its final contents, so the chain runs in constant stack. Ownership is
// unchanged: fields stored at allocation are owned by the new cell as on the
// non-TRMC path, and each hole is written once before anyone reads it. `1 + f(x)`
// tails get the same treatment with an integer accumulator instead of a hole
// (Int `+` is associative and commutative, including bignum promotion).
//
// The decision of WHICH shape a tail realizes (`trmc_mode`/`trmc_shape`) lives
// in `core::tailrec`, shared with the `fip` bounded-stack check so the static
// promise and this emitted code can never classify a tail differently. Only the
// code emission below is backend-specific.
#[derive(Clone)]
struct TrmcCtx {
    name: Sym,
    sym: String,
    arity: usize,
    mode: TrmcMode,
    extra: String,
}

pub(crate) struct Cg<'a, I> {
    pub isa: &'a I,
    b: Buf,
    cur_arity: usize,
    ctors: &'a BTreeMap<String, CtorInfo>,
    fn_arities: BTreeMap<String, usize>,
    workers: wide::Workers,
    pub lams: Vec<LamInfo>,
    // Curry adapters memoized by (target lam, supplied arg count), so dispatch
    // planning and emission agree on adapter tags.
    pub adapters: BTreeMap<(usize, usize), usize>,
    strs: Vec<String>,
    // Distinct literal spellings only: every mention of the same bytes resolves
    // to the same static cell, so sharing is part of the emitted layout, not a
    // size optimization the backend may skip.
    str_index: BTreeMap<String, usize>,
    used_rt: BTreeSet<String>,
    // Owned-libm transcendentals actually called (the `prism_m_*` symbols). These
    // take and return `f64` rather than the `i64` of `used_rt`, so they carry a
    // distinct declaration (see `declare_f`).
    used_fcall: BTreeSet<String>,
    // Arities at which `prismap_n` is actually called. A 0-arg `App` (and any
    // arity with no matching lambda) still needs the function emitted, or it is
    // an undefined symbol at link time.
    pub used_apply: BTreeSet<usize>,
    current_owner: Option<Sym>,
    arena: &'a ArenaFacts,
    entry_ranges: Option<&'a BTreeMap<Sym, Vec<Fact>>>,
    ref_updates: &'a BTreeMap<Sym, BTreeMap<Sym, Sym>>,
    owner_ordinals: BTreeMap<Sym, usize>,
    used_closure_tags: BTreeSet<usize>,
    trmc: Option<TrmcCtx>,
}

impl<'a, I: Isa> Cg<'a, I> {
    fn new(isa: &'a I, ctors: &'a BTreeMap<String, CtorInfo>, core: &'a LoweredCore) -> Self {
        let fn_arities = core
            .fns
            .iter()
            .map(|f| (f.name.to_string(), f.params.len()))
            .collect();
        Self {
            isa,
            b: Buf::default(),
            cur_arity: 0,
            ctors,
            fn_arities,
            workers: if isa.wide().is_some() {
                wide::workers(core)
            } else {
                BTreeMap::new()
            },
            lams: Vec::new(),
            adapters: BTreeMap::new(),
            strs: Vec::new(),
            str_index: BTreeMap::new(),
            used_rt: BTreeSet::new(),
            used_fcall: BTreeSet::new(),
            used_apply: BTreeSet::new(),
            current_owner: None,
            arena: core.arena_facts(),
            entry_ranges: core.entry_ranges(),
            ref_updates: core.ref_updates(),
            owner_ordinals: BTreeMap::new(),
            used_closure_tags: BTreeSet::new(),
            trmc: None,
        }
    }

    pub(crate) fn mint_closure_tag(&mut self, owner: Sym) -> Result<usize, String> {
        let ordinal = self.owner_ordinals.entry(owner).or_default();
        let tag = closure_tag(owner, *ordinal);
        *ordinal += 1;
        if self.used_closure_tags.insert(tag) {
            Ok(tag)
        } else {
            Err(format!("ICE: closure tag collision for `{owner}`"))
        }
    }

    fn dst(&mut self, emit: impl FnOnce(&I, &mut Buf, &str)) -> String {
        let t = self.b.tmp();
        emit(self.isa, &mut self.b, &t);
        t
    }

    fn values(&mut self, regs: &Regs, vs: &[Value]) -> Result<Vec<String>, String> {
        vs.iter().map(|v| self.value(regs, v)).collect()
    }

    fn sym(name: &str) -> String {
        super::native_symbol(name)
    }

    fn fn_arity(&self, name: &str) -> Result<usize, String> {
        self.fn_arities
            .get(name)
            .copied()
            .ok_or_else(|| format!("ICE: unknown function `{name}` in arity table"))
    }

    fn fill_obj(&mut self, ptr: &str, tag: i64, fields: &[String]) -> String {
        assert!(
            RESERVED_HEAP_TAGS
                .iter()
                .all(|(_, reserved)| tag < *reserved),
            "ICE: ctor tag collides with reserved heap tags"
        );
        self.fill_tagged_obj(ptr, tag, fields)
    }

    fn fill_tagged_obj(&mut self, ptr: &str, tag: i64, fields: &[String]) -> String {
        let tag_ptr = self.dst(|i, b, d| i.gep(b, d, ptr, TAG_OFF));
        let tv = self.isa.const_int(&mut self.b, tag);
        self.isa.store(&mut self.b, &tv, &tag_ptr);
        for (i, fv) in fields.iter().enumerate() {
            let off = field_slot_off(i);
            let fp = self.dst(|i, b, d| i.gep(b, d, ptr, off));
            self.isa.store(&mut self.b, fv, &fp);
        }
        self.dst(|i, b, d| i.ptrtoint(b, d, ptr))
    }

    fn alloc_obj(&mut self, tag: i64, fields: &[String]) -> String {
        let ptr = self.alloc_ptr(fields.len(), None);
        self.fill_obj(&ptr, tag, fields)
    }

    fn alloc_closure_obj(&mut self, tag: i64, fields: &[String]) -> String {
        let n = self.isa.const_int(&mut self.b, idx64(fields.len()));
        let ptr = self.dst(|i, b, d| i.call_ptr(b, d, rt::ALLOC_CLOSURE, &[n]));
        self.fill_tagged_obj(&ptr, tag, fields)
    }

    // Ordinary constructors and tail recursion modulo constructors share
    // the same allocation decision. The caller fills the selected cell once.
    fn alloc_ptr(&mut self, arity: usize, token: Option<&str>) -> String {
        let n = self.isa.const_int(&mut self.b, idx64(arity));
        let fresh =
            |cg: &mut Self| cg.dst(|i, b, d| i.call_ptr(b, d, rt::ALLOC, slice::from_ref(&n)));
        let Some(token) = token else {
            return fresh(self);
        };
        let zero = self.isa.const_int(&mut self.b, NULL_WORD);
        let valid = self.dst(|i, b, d| i.icmp(b, d, Cmp::Ne, token, &zero));
        let inspect = self.b.label();
        let allocate = self.b.label();
        let resize = self.b.label();
        let reuse = self.b.label();
        let done = self.b.label();
        self.isa.cond_br(&mut self.b, &valid, &inspect, &allocate);

        // A nonzero token owns an empty shell with rc == 1. When its
        // arity already matches, only the tag and fields need writing.
        self.isa.open_block(&mut self.b, &inspect);
        let shell = self.dst(|i, b, d| i.inttoptr(b, d, token));
        let slot = self.dst(|i, b, d| i.gep(b, d, &shell, ARITY_OFF));
        let capacity = self.dst(|i, b, d| i.load(b, d, &slot));
        let exact = self.dst(|i, b, d| i.icmp(b, d, Cmp::Eq, &capacity, &n));
        self.isa.cond_br(&mut self.b, &exact, &reuse, &resize);
        self.isa.open_block(&mut self.b, &reuse);
        self.isa.jump_merge(&mut self.b, &done, token);

        // Keep the runtime's shrinking protocol and fatal growth check.
        self.isa.open_block(&mut self.b, &resize);
        let args = [token.to_string(), n.clone()];
        let resized = self.dst(|i, b, d| i.call_ptr(b, d, rt::REUSE_ALLOC, &args));
        let smaller = self.dst(|i, b, d| i.ptrtoint(b, d, &resized));
        self.isa.jump_merge(&mut self.b, &done, &smaller);

        self.isa.open_block(&mut self.b, &allocate);
        let fresh = fresh(self);
        let allocated = self.dst(|i, b, d| i.ptrtoint(b, d, &fresh));
        self.isa.jump_merge(&mut self.b, &done, &allocated);

        let word = self.b.tmp();
        self.isa.open_merge(
            &mut self.b,
            &done,
            &word,
            &[
                (token.into(), reuse),
                (smaller, resize),
                (allocated, allocate),
            ],
        );
        self.dst(|i, b, d| i.inttoptr(b, d, &word))
    }

    fn alloc_closure(
        &mut self,
        regs: &Regs,
        params: &[Sym],
        body: &Comp,
    ) -> Result<String, String> {
        // Sort captures explicitly by spelling to keep the closure
        // cell layout (and `_fv` numbering) byte-stable across runs. Each capture
        // fills one word of the cell, an invariant the typed verifier checks on
        // every binding referenced across a suspension, so the capture count
        // sizes the cell exactly.
        let mut free_vars: Vec<Sym> = fv::comp_without(body, params).into_iter().collect();
        free_vars.sort_by_cached_key(|s| s.as_str());

        let owner = self
            .current_owner
            .ok_or_else(|| "ICE: closure without a top-level owner".to_string())?;
        let tag = self.mint_closure_tag(owner)?;
        self.lams.push(LamInfo {
            tag,
            owner,
            params: params.to_vec(),
            free_vars: free_vars.clone(),
            body: LamBody::Core(body.clone()),
        });

        let fvs: Vec<String> = free_vars
            .iter()
            .map(|fv| {
                regs.get(fv)
                    .cloned()
                    .ok_or_else(|| format!("unbound free var {fv}"))
            })
            .collect::<Result<_, _>>()?;
        Ok(self.alloc_closure_obj(idx64(tag), &fvs))
    }

    fn untag(&mut self, v: &str) -> String {
        let one = self.isa.const_int(&mut self.b, 1);
        self.dst(|i, b, d| i.bin(b, d, IntOp::Ashr, v, &one))
    }

    fn retag(&mut self, v: &str) -> String {
        let one = self.isa.const_int(&mut self.b, 1);
        let s = self.dst(|i, b, d| i.bin(b, d, IntOp::Shl, v, &one));
        self.dst(|i, b, d| i.bin(b, d, IntOp::Or, &s, &one))
    }

    fn rc_dec(&mut self, v: &str) {
        self.isa
            .call_void(&mut self.b, rt::RC_DEC, &[v.to_string()]);
    }

    fn unbox(&mut self, p: &str) -> String {
        self.dst(|i, b, d| i.call(b, d, rt::UNBOX, &[p.to_string()]))
    }

    fn box_i64(&mut self, payload: &str) -> String {
        self.dst(|i, b, d| i.call(b, d, rt::BOX, &[payload.to_string()]))
    }

    // Canonicalize a raw i64 into an `Int` word (tagged immediate, or a bignum
    // cell when it overflows the 63-bit tag). Used by the saturating float->int
    // conversions, whose i64::MIN/MAX results do not fit the immediate range.
    fn int_of_long(&mut self, raw: &str) -> String {
        self.used_rt.insert(rt::INT_OF_LONG.into());
        self.dst(|i, b, d| i.call(b, d, rt::INT_OF_LONG, &[raw.to_string()]))
    }

    fn f_in(&mut self, v: &str) -> String {
        let bits = self.unbox(v);
        self.dst(|i, b, d| i.cast_i2f(b, d, &bits))
    }

    fn f_out(&mut self, fv: &str) -> String {
        let bits = self.dst(|i, b, d| i.cast_f2i(b, d, fv));
        self.box_i64(&bits)
    }

    // Every Prism value is a single i64. Pointer tagging keeps the low bit as a
    // discriminant: `1` marks an immediate (small int, bool, unit packed inline),
    // `0` marks a heap cell whose i64 is its aligned address (cells are at least
    // 2-aligned, so a real pointer never sets the low bit). An immediate int `n`
    // is stored as `(n << 1) | 1`, recovered by an arithmetic `>> 1`. This is what
    // makes dup/drop no-ops on immediates: the runtime's inc/dec skip any value
    // with the low bit set or equal to 0 (unit), so emitting refcount ops on a
    // non-cell is always harmless.
    fn value(&mut self, regs: &Regs, v: &Value) -> Result<String, String> {
        if !matches!(
            v,
            Value::Tuple(_) | Value::UnboxedTuple(_) | Value::Ctor(..)
        ) {
            return self.scalar(regs, v);
        }
        // An aggregate builds bottom-up on a heap stack: its fields are emitted
        // left to right, each one whole, then the cell that holds them.
        let mut work = vec![Build::Open(v)];
        let mut done = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                Build::Open(v) => match v {
                    // The wired nullable carries no cell on the native tiers: `Null`
                    // IS the null word and `This(v)` IS its element word, which the
                    // element contract (`types::is_or_null_element`) guarantees is
                    // never zero. The interpreter keeps the tagged form; parity pins
                    // the two layouts to one observable behavior.
                    Value::Ctor(name, _, _) if name.as_str() == kw::CTOR_NULL => {
                        done.push(self.isa.const_int(&mut self.b, NULL_WORD));
                    }
                    Value::Ctor(name, _, fields) if name.as_str() == kw::CTOR_THIS => {
                        let [elem] = fields.as_slice() else {
                            return Err(format!("codegen: {name} expects exactly one field"));
                        };
                        work.push(Build::Open(elem));
                    }
                    Value::Tuple(fields)
                    | Value::UnboxedTuple(fields)
                    | Value::Ctor(_, _, fields) => {
                        work.push(Build::Close(v, fields.len()));
                        work.extend(fields.iter().rev().map(Build::Open));
                    }
                    _ => done.push(self.scalar(regs, v)?),
                },
                Build::Close(v, arity) => {
                    let fvs = done.split_off(done.len() - arity);
                    // The word entry materializes escaping products as tuples.
                    // Direct aggregate calls use the separate verified lane plan.
                    let Value::Ctor(name, tag, fields) = v else {
                        done.push(self.alloc_obj(0, &fvs));
                        continue;
                    };
                    done.push(self.alloc_obj(idx64(*tag), &fvs));
                    // Count the EOp cell each `do op` builds (stderr-only under
                    // PRISM_EFFOP_STATS, so stdout is untouched).
                    if name.as_str() == EOP {
                        // A literal id originates an operation. Handler forwarding
                        // rebuilds the envelope with an id read from the payload.
                        let id = match fields.first() {
                            Some(Value::Int(id)) => *id,
                            _ => rt::DYNAMIC_OP_ID,
                        };
                        let op = self.isa.const_int(&mut self.b, id);
                        self.isa.call_void(&mut self.b, rt::EFFOP_ALLOC, &[op]);
                    }
                }
            }
        }
        done.pop()
            .ok_or_else(|| "ICE: an aggregate value built no word".to_string())
    }

    // A value with no fields of its own: one word, emitted in place.
    fn scalar(&mut self, regs: &Regs, v: &Value) -> Result<String, String> {
        match v {
            Value::Var(x) => regs
                .get(x)
                .cloned()
                .ok_or_else(|| format!("codegen: unbound {x}")),
            // Checked in every profile. The
            // shift is what makes a literal an immediate, and out of range it
            // wraps into a different value in silence. Two comparisons per
            // literal buy a hard failure instead of a wrong program, in the
            // release build that ships.
            Value::Int(n) => {
                if !(-(1i64 << TAGGED_INT_VALUE_BITS)..(1i64 << TAGGED_INT_VALUE_BITS)).contains(n)
                {
                    return Err(format!(
                        "codegen: Int literal {n} outside tagged-immediate range; the \
                         elaborator must box a wider literal as I64/bignum before codegen"
                    ));
                }
                require_scalar_plan(&Type::Int, ScalarPlan::TaggedImmediate, "Int")?;
                Ok(self.isa.const_int(&mut self.b, n.wrapping_shl(1) | 1))
            }
            Value::I64(n) => {
                require_scalar_plan(&Type::I64, ScalarPlan::FreshCell, "I64")?;
                let c = self.isa.const_int(&mut self.b, *n);
                Ok(self.box_i64(&c))
            }
            Value::U64(n) => {
                require_scalar_plan(&Type::U64, ScalarPlan::FreshCell, "U64")?;
                let c = self.isa.const_int(&mut self.b, n.cast_signed());
                Ok(self.box_i64(&c))
            }
            Value::Bool(b) => {
                require_scalar_plan(&Type::Bool, ScalarPlan::TaggedImmediate, "Bool")?;
                Ok(self.isa.const_int(&mut self.b, (i64::from(*b) << 1) | 1))
            }
            Value::Unit => {
                require_scalar_plan(&Type::Unit, ScalarPlan::ZeroWord, "Unit")?;
                Ok(self.isa.const_int(&mut self.b, 0))
            }
            Value::Float(f) => {
                require_scalar_plan(&Type::Float, ScalarPlan::FreshCell, "Float")?;
                let ft = self.isa.const_float(&mut self.b, *f);
                Ok(self.f_out(&ft))
            }
            Value::Str(s) => {
                require_scalar_plan(&Type::Str, ScalarPlan::StaticCell, "Str")?;
                let next = self.strs.len();
                let idx = *self.str_index.entry(s.clone()).or_insert(next);
                if idx == next {
                    self.strs.push(s.clone());
                }
                let nbytes = s.len();
                Ok(self.dst(|i, b, d| i.str_lit(b, d, idx, nbytes)))
            }
            Value::Thunk(inner) => match inner.as_ref() {
                Comp::Lam(params, body) => self.alloc_closure(regs, params, body),
                _ => Err("unsupported thunk form (non-lam)".into()),
            },
            Value::Tuple(_) | Value::UnboxedTuple(_) | Value::Ctor(..) => {
                unreachable!("aggregates build on the work stack")
            }
            Value::UnboxedRecord(_) => {
                Err("unboxed record value reached codegen; records lower positionally".into())
            }
        }
    }

    fn lower_io(&mut self, regs: &Regs, op: IoOp, args: &[Value]) -> Result<String, String> {
        match op {
            IoOp::Print | IoOp::PrintS => {
                let r = self.value(regs, &args[0])?;
                self.isa
                    .call_void(&mut self.b, rt::PRINT_INT, slice::from_ref(&r));
                if !regs.immediate(&args[0]) {
                    self.rc_dec(&r);
                }
            }
            IoOp::PrintF => {
                let r = self.value(regs, &args[0])?;
                // Pass the raw double bits; the runtime formats them with the same
                // shortest-round-trip layout as `show_float` (not C `%g`).
                let bits = self.unbox(&r);
                self.isa
                    .call_void(&mut self.b, rt::PRINT_FLOAT, slice::from_ref(&bits));
                self.rc_dec(&r);
            }
            IoOp::PrintNl => {
                self.isa.call_void(&mut self.b, rt::PRINT_NL, &[]);
            }
            IoOp::ReadInt => {
                // The runtime returns an already-encoded Int (a tagged
                // immediate, or a bignum cell when the value exceeds the
                // 63-bit immediate range), so no retag here: shifting a
                // full-width i64 would silently drop bit 62.
                return Ok(self.dst(|i, b, d| i.call(b, d, rt::READ_INT, &[])));
            }
            IoOp::ReadLine => return Ok(self.dst(|i, b, d| i.call(b, d, rt::READ_LINE, &[]))),
            IoOp::Rand => {
                let t = self.dst(|i, b, d| i.call(b, d, rt::RAND, &[]));
                return Ok(self.retag(&t));
            }
            IoOp::Srand => {
                let r = self.value(regs, &args[0])?;
                let ut = self.untag(&r);
                self.isa
                    .call_void(&mut self.b, rt::SRAND, slice::from_ref(&ut));
            }
        }
        Ok(self.isa.const_int(&mut self.b, 0))
    }

    // For a non-capturing read on the same straight-line path the original
    // token lasts through the instruction. Cancel exactly one retain and
    // its matching release.
    async fn lower_binding(
        &mut self,
        stk: &mut Stk,
        regs: &Regs,
        head: &Comp,
        name: Sym,
        rest: &Comp,
    ) -> Result<Regs, String> {
        if let Comp::Dup(Value::Var(x)) = head {
            let distance = if *x == name {
                None
            } else {
                loan_distance(*x, rest)
            };
            if let Some(distance) = distance {
                let mut next = regs.bind(name, self.isa.fresh_zero(&mut self.b), head);
                if distance == 0 {
                    next.loan.insert(*x);
                } else {
                    *next.pending.entry(*x).or_default() += 1;
                }
                return Ok(next);
            }
        }
        let lent;
        let regs = if regs.pending.is_empty() {
            regs
        } else {
            lent = regs.lend(head);
            let carried = |x: &Sym| reads_once(head, *x) || loan_transparent(head);
            if !lent.pending.keys().all(carried) {
                return Err(format!("unspent loan reaches `{name}`"));
            }
            &lent
        };
        if !self.arena.is_empty() {
            if let Comp::StrBuiltin(op @ (Builtin::TbufNew | Builtin::ArrayNew), args) =
                binding_result(head)
            {
                if self.arena.scratch_local(rest) {
                    // Inlining can leave size computations inside the RHS. Bind
                    // them in a private environment, just as ordinary lowering does.
                    let mut inner = None;
                    let mut rhs = head;
                    while let Comp::Bind(first, binder, tail) = rhs {
                        let local = inner.as_ref().unwrap_or(regs);
                        let next = stk
                            .descend(|s| self.lower_binding(s, local, first, *binder, tail))
                            .await?;
                        inner = Some(next);
                        rhs = tail;
                    }
                    let sym = if *op == Builtin::TbufNew {
                        rt::TBUF_SCRATCH
                    } else {
                        rt::ARRAY_SCRATCH
                    };
                    let local = inner.as_ref().unwrap_or(regs);
                    let reg = self.emit_builtin(local, *op, args, None, sym)?;
                    return Ok(regs.bind(name, reg, head));
                }
            }
        }
        if matches!(regs.buffer_loop, Some(Phase::Unique(_))) {
            if let Comp::Prim(op, a, b) = head {
                if let Some(raw) = self.bounded_math(regs, *op, a, b)? {
                    let mut next = regs.bind(name, self.retag(&raw), head);
                    next.raw_ints.insert(name, raw);
                    return Ok(next);
                }
            }
        }
        if let Some(raw) = self.float_binding(regs, head, name, rest)? {
            let mut next = regs.bind(name, raw, head);
            next.floats.insert(name);
            return Ok(next);
        }
        let dst = self
            .current_owner
            .and_then(|owner| self.ref_updates.get(&owner))
            .and_then(|updates| updates.get(&name))
            .and_then(|cell| regs.get(cell));
        let r = self
            .lower_child(stk, regs, head, dst.map(String::as_str))
            .await?;
        Ok(regs.bind(name, r, head))
    }

    fn lower(&mut self, regs: &Regs, c: &Comp) -> Result<String, String> {
        if nests(c) {
            Stack::new()
                .enter(|stk| self.lower_into(stk, regs, c, None))
                .finish()
        } else {
            self.lower_step(regs, c, None)
        }
    }

    // A subterm of a nesting form. One that nests further becomes its own heap
    // task, so term depth never reaches the native stack; any other lowers in
    // place.
    async fn lower_child(
        &mut self,
        stk: &mut Stk,
        regs: &Regs,
        c: &Comp,
        dst: Option<&str>,
    ) -> Result<String, String> {
        if nests(c) {
            stk.descend(|stk| self.lower_into(stk, regs, c, dst)).await
        } else {
            self.lower_step(regs, c, dst)
        }
    }

    fn raw_integer(&mut self, regs: &Regs, v: &Value, word: &str) -> String {
        if let Value::Var(x) = v {
            if let Some(raw) = regs.raw_ints.get(x) {
                return raw.clone();
            }
        }
        self.untag(word)
    }

    fn bounded_math(
        &mut self,
        regs: &Regs,
        op: CoreOp,
        a: &Value,
        b: &Value,
    ) -> Result<Option<String>, String> {
        if !regs.ranges.primitive(op, a, b).immediate() {
            return Ok(None);
        }
        let instr = match op {
            CoreOp::Add => IntOp::Add,
            CoreOp::Sub => IntOp::Sub,
            CoreOp::Mul => IntOp::Mul,
            _ => return Err("invalid bounded primitive".into()),
        };
        let x = self.value(regs, a)?;
        let y = self.value(regs, b)?;
        let lhs = self.raw_integer(regs, a, &x);
        let rhs = self.raw_integer(regs, b, &y);
        Ok(Some(self.dst(|i, buf, d| i.bin(buf, d, instr, &lhs, &rhs))))
    }

    fn lower_prim(
        &mut self,
        regs: &Regs,
        op: CoreOp,
        a: &Value,
        b: &Value,
    ) -> Result<String, String> {
        if let Some(instr) = scalar::arithmetic(op) {
            let raw = self.float_math(regs, instr, a, b)?;
            return Ok(self.f_out(&raw));
        }
        if let Some(raw) = self.bounded_math(regs, op, a, b)? {
            return Ok(self.retag(&raw));
        }
        let x = self.value(regs, a)?;
        let y = self.value(regs, b)?;
        let left = regs.immediate(a);
        let right = regs.immediate(b);
        // Int producers normalize every in-range result (prism_int.c).
        // A heap integer therefore cannot equal a tagged integer.
        let r = match (op, a, b) {
            (CoreOp::Eq | CoreOp::Ne, _, _) if left || right => self.integer_cmp(op, &x, &y),
            (CoreOp::Lt | CoreOp::Le | CoreOp::Gt | CoreOp::Ge, _, _) if left && right => {
                if matches!(regs.buffer_loop, Some(Phase::Unique(_))) {
                    let lhs = self.raw_integer(regs, a, &x);
                    let rhs = self.raw_integer(regs, b, &y);
                    self.integer_cmp(op, &lhs, &rhs)
                } else {
                    self.integer_cmp(op, &x, &y)
                }
            }
            (CoreOp::Add | CoreOp::Sub, _, Value::Int(n)) => self.prim_addsub(op, &x, &y, Some(*n)),
            (CoreOp::Add, Value::Int(n), _) => self.prim_addsub(op, &y, &x, Some(*n)),
            _ => self.prim(op, &x, &y),
        };
        if !left && !regs.loaned(a) {
            self.rc_dec(&x);
        }
        if !right && !regs.loaned(b) {
            self.rc_dec(&y);
        }
        Ok(r)
    }

    // Only the tail of the bind spine produces the stored value. Resolve
    // the destination in the outer scope before visiting any inner binders.
    async fn lower_into(
        &mut self,
        stk: &mut Stk,
        regs: &Regs,
        c: &Comp,
        dst: Option<&str>,
    ) -> Result<String, String> {
        let (mut c, mut dst) = (c, dst);
        let mut inner: Option<Regs> = None;
        loop {
            let regs = inner.as_ref().unwrap_or(regs);
            match c {
                Comp::Bind(m, x, n) => {
                    let bound = self.lower_binding(stk, regs, m, *x, n).await?;
                    inner = Some(bound);
                    c = n;
                }
                Comp::If(v, t, e) => return self.lower_if(stk, regs, v, t, e, false).await,
                Comp::App(f_comp, args) => {
                    let clos = self.lower_child(stk, regs, f_comp, None).await?;
                    let mut avs = vec![clos.clone()];
                    for a in args {
                        avs.push(self.value(regs, a)?);
                    }
                    self.used_apply.insert(args.len());
                    let f = super::apply_symbol(args.len());
                    let t = self.dst(|i, b, d| i.call(b, d, &f, &avs));
                    self.rc_dec(&clos);
                    return Ok(t);
                }
                Comp::Case(val, arms) => return self.lower_case(stk, regs, val, arms, false).await,
                Comp::WithReuse { token, freed, body } => {
                    let scope = self.reuse_scope(regs, *token, freed)?;
                    inner = Some(scope);
                    (c, dst) = (body, None);
                }
                _ => return self.lower_step(regs, c, dst),
            }
        }
    }

    // Free the cell into a token and bind it for the body.
    fn reuse_scope(&mut self, regs: &Regs, token: Sym, freed: &Value) -> Result<Regs, String> {
        let r = self.value(regs, freed)?;
        let t = self.dst(|i, b, d| i.call(b, d, rt::REUSE_TOKEN, slice::from_ref(&r)));
        let mut scope = regs.clone();
        scope.insert(token, t);
        Ok(scope)
    }

    // Every form whose operands are values: one that holds no computation of
    // its own to lower.
    fn lower_step(&mut self, regs: &Regs, c: &Comp, dst: Option<&str>) -> Result<String, String> {
        match c {
            Comp::Return(v) | Comp::Force(v) => self.value(regs, v),
            Comp::Bind(..)
            | Comp::If(..)
            | Comp::App(..)
            | Comp::Case(..)
            | Comp::WithReuse { .. } => unreachable!("nesting forms lower on the work stack"),
            Comp::Prim(op, a, b) => self.lower_prim(regs, *op, a, b),
            Comp::Call(name, args) => {
                let arity = self.fn_arity(name.as_str())?;
                let mut avs = Vec::new();
                for a in args {
                    avs.push(self.value(regs, a)?);
                }
                if avs.len() >= arity {
                    let f = Self::sym(name.as_str());
                    Ok(self.dst(|i, b, d| i.call(b, d, &f, &avs)))
                } else {
                    let (cap_names, rem_names, body) =
                        partial_app_body(name.as_str(), avs.len(), arity);
                    let mut temp_regs = regs.clone();
                    for (cn, av) in cap_names.iter().zip(&avs) {
                        temp_regs.insert(*cn, av.clone());
                    }
                    self.alloc_closure(&temp_regs, &rem_names, &body)
                }
            }
            Comp::Io(op, args) => self.lower_io(regs, *op, args),
            // `error(v)` is the Exn fault, not a clean exit: an internal string
            // message routes through `prism_fatal`, an `error(n)` int payload
            // through `prism_error_int`. Both report to stderr and terminate with
            // status 1 (the interpreter's fault behavior); the int is not a
            // process exit code (that is the separate `exit` builtin).
            Comp::Error(v) => {
                let r = self.value(regs, v)?;
                if matches!(v, Value::Str(_)) {
                    self.isa.call_void(&mut self.b, rt::FATAL, &[r]);
                } else {
                    let code = self.untag(&r);
                    self.isa.call_void(&mut self.b, rt::ERROR_INT, &[code]);
                }
                Ok(self.isa.const_int(&mut self.b, 0))
            }
            Comp::Lam(..) => Err("bare Lam in lower; should be inside Thunk".into()),
            Comp::FloatBuiltin(op, v) => {
                let a = self.value(regs, v)?;
                let out = match op {
                    // int -> float.
                    FloatOp::ToFloat => {
                        self.used_rt.insert(rt::INT_TO_FLOAT.into());
                        self.dst(|i, b, d| i.call(b, d, rt::INT_TO_FLOAT, slice::from_ref(&a)))
                    }
                    // float -> int, saturating (NaN -> 0). `fptosi_sat` matches the
                    // interpreter's `f as i64`, pinning identical out-of-range
                    // behavior on both backends (plain `fptosi` is UB there). The
                    // saturated i64 can be i64::MIN/MAX, which overflow the 63-bit
                    // tag, so canonicalize through `prism_int_of_long` (promotes to
                    // a bignum when needed) rather than an inline retag.
                    FloatOp::Truncate => {
                        let fa = self.f_in(&a);
                        let r = self.dst(|i, b, d| i.fptosi_sat(b, d, &fa));
                        self.int_of_long(&r)
                    }
                    FloatOp::FloorToInt | FloatOp::CeilToInt => {
                        let intr = if matches!(op, FloatOp::FloorToInt) {
                            FloatIntrinsic::Floor
                        } else {
                            FloatIntrinsic::Ceil
                        };
                        let fa = self.f_in(&a);
                        let ff = self.dst(|i, b, d| i.f_intrinsic(b, d, intr, &fa));
                        let r = self.dst(|i, b, d| i.fptosi_sat(b, d, &ff));
                        self.int_of_long(&r)
                    }
                    // Exact float -> float: a hardware intrinsic, identical on
                    // every IEEE-754 platform.
                    FloatOp::AbsFloat
                    | FloatOp::Sqrt
                    | FloatOp::Floor
                    | FloatOp::Ceil
                    | FloatOp::Round
                    | FloatOp::Trunc => {
                        let intr = match op {
                            FloatOp::AbsFloat => FloatIntrinsic::Fabs,
                            FloatOp::Sqrt => FloatIntrinsic::Sqrt,
                            FloatOp::Floor => FloatIntrinsic::Floor,
                            FloatOp::Ceil => FloatIntrinsic::Ceil,
                            FloatOp::Round => FloatIntrinsic::Round,
                            _ => FloatIntrinsic::Trunc,
                        };
                        let fa = self.f_in(&a);
                        let ff = self.dst(|i, b, d| i.f_intrinsic(b, d, intr, &fa));
                        self.f_out(&ff)
                    }
                    // Transcendental: a call into the owned vendored libm, the same
                    // `prism_m_*` symbol the interpreter FFIs, so the two agree bit
                    // for bit. `runtime_sym` returns `Some` for exactly this class.
                    _ => {
                        let sym = op
                            .runtime_sym()
                            .expect("ICE: non-transcendental FloatOp reached the runtime-call arm");
                        self.used_fcall.insert(sym.to_string());
                        let fa = self.f_in(&a);
                        let ff = self.dst(|i, b, d| i.f_call1(b, d, sym, &fa));
                        self.f_out(&ff)
                    }
                };
                self.rc_dec(&a);
                Ok(out)
            }
            // Genuine unary negation. The float lane is a real `fneg` (sign-bit
            // flip, preserves signed zero, matches the interpreter's `-f` bit for
            // bit). The integer lanes reuse the existing subtract-from-zero
            // lowering: this is a machine-level detail only. The Core node stays a
            // `Neg`, so the content hash and the `Num` negate method never see a `0 - x`.
            Comp::Neg(NegLane::Float, v) => {
                let a = self.value(regs, v)?;
                let fa = self.f_in(&a);
                let rf = self.dst(|i, b, d| i.fneg(b, d, &fa));
                let out = self.f_out(&rf);
                self.rc_dec(&a);
                Ok(out)
            }
            Comp::Neg(NegLane::Int, v) => self.lower_prim(regs, CoreOp::Sub, &Value::Int(0), v),
            Comp::Neg(NegLane::I64, v) => {
                self.lower_builtin(regs, Builtin::I64Sub, &[Value::I64(0), v.clone()], None)
            }
            Comp::UnboxedProject(_, _) => Err(
                "codegen: unboxed record projection is not implemented for the native ABI".into(),
            ),
            Comp::Do(op, _) => Err(format!(
                "effect `{op}` reached codegen unlowered: it is performed outside any lexical \
                 `handle`, which the local free-monad lowering cannot translate. Perform it \
                 inside a `handle` in the same function."
            )),
            Comp::Handle { .. } => Err(
                "`handle` reached codegen unlowered: effect lowering must run before emission \
                 (see typed effect lowering)"
                    .into(),
            ),
            Comp::Mask(..) => Err(
                "`mask` reached codegen unlowered: effect lowering must run before emission \
                 (see typed effect lowering)"
                    .into(),
            ),
            Comp::StrBuiltin(b, args) => self.lower_builtin(regs, *b, args, dst),
            Comp::Dup(v) | Comp::Drop(v) => {
                let r = self.value(regs, v)?;
                if !regs.immediate(v) {
                    let sym = if matches!(c, Comp::Dup(_)) {
                        rt::RC_INC
                    } else {
                        rt::RC_DEC
                    };
                    self.isa.call_void(&mut self.b, sym, &[r]);
                }
                Ok(self.isa.fresh_zero(&mut self.b))
            }
            Comp::Reuse(tok, ctor) => {
                let t = self.value(regs, &Value::Var(*tok))?;
                let (tag, fields) = match ctor {
                    Value::Ctor(_, tg, fs) => (idx64(*tg), fs),
                    Value::Tuple(fs) => (0, fs),
                    _ => return Err("reuse: non-constructor value".into()),
                };
                let fvs = self.values(regs, fields)?;
                let ptr = self.alloc_ptr(fvs.len(), Some(&t));
                Ok(self.fill_obj(&ptr, tag, &fvs))
            }
            // Initialize a constructor in place over an allocator-provided cell:
            // the same tag+field store `Reuse` emits, minus the allocation (the
            // cell already exists, from the arena `bump`). `cell` is an ordinary
            // owned value rather than a reuse token, so it evaluates through
            // `value`; everything downstream is byte-identical to a plain `Ctor`.
            Comp::InitAt(cell, ctor) => {
                let c = self.value(regs, cell)?;
                let (tag, fields) = match ctor {
                    Value::Ctor(_, tg, fs) => (idx64(*tg), fs),
                    Value::Tuple(fs) => (0, fs),
                    _ => return Err("initat: non-constructor value".into()),
                };
                let fvs = self.values(regs, fields)?;
                // The cell flows as a raw i64 (the `bump` result), but `fill_obj`
                // writes through a pointer, exactly as `alloc_obj` does with the
                // pointer `prism_alloc` returns. Reinterpret the word as a pointer
                // first; the store sequence is then byte-identical to a plain
                // `Value::Ctor`.
                let cp = self.dst(|i, b, d| i.inttoptr(b, d, &c));
                Ok(self.fill_obj(&cp, tag, &fvs))
            }
            // Mutable-cell ops for an erased `var`. The cell flows as an ordinary
            // owned value; `value` returns the dup'd reference the rc pass gave
            // this use, which read/write consume (rc_dec the cell after). The
            // stored/initial value moves into the cell, so it is not dropped here.
            Comp::RefNew(v) => {
                let r = self.value(regs, v)?;
                Ok(self.dst(|i, b, d| i.call(b, d, rt::REF_NEW, slice::from_ref(&r))))
            }
            Comp::RefGet(c) => {
                let cv = self.value(regs, c)?;
                let r = self.dst(|i, b, d| i.call(b, d, rt::REF_GET, slice::from_ref(&cv)));
                if !regs.loaned(c) {
                    self.rc_dec(&cv);
                }
                Ok(r)
            }
            Comp::RefSet(c, v) => {
                let cv = self.value(regs, c)?;
                let rv = self.value(regs, v)?;
                self.isa
                    .call_void(&mut self.b, rt::REF_SET, &[cv.clone(), rv]);
                self.rc_dec(&cv);
                Ok(self.isa.fresh_zero(&mut self.b))
            }
        }
    }

    fn lower_builtin(
        &mut self,
        regs: &Regs,
        b: Builtin,
        args: &[Value],
        dst: Option<&str>,
    ) -> Result<String, String> {
        if b.native_deferred() {
            return Err(format!(
                "{}: the content-addressed store bridge is interpreter-only; \
                 the native runtime has no C symbol for it yet",
                b.name()
            ));
        }
        let sym = if b == Builtin::ArenaExit
            && self.current_owner.is_some_and(|f| self.arena.skips_walk(f))
        {
            rt::ARENA_EXIT_CLEAN.to_owned()
        } else {
            b.sym()
        };
        self.emit_builtin(regs, b, args, dst, &sym)
    }

    fn emit_builtin(
        &mut self,
        regs: &Regs,
        b: Builtin,
        args: &[Value],
        dst: Option<&str>,
        sym: &str,
    ) -> Result<String, String> {
        if args.len() != b.runtime_arity() {
            return Err(format!(
                "invalid runtime call to {sym}: expected {} arguments, got {}",
                b.runtime_arity(),
                args.len()
            ));
        }
        if !matches!(builtin(b.name()), Some((_, BuiltinKind::Str))) {
            self.used_rt.insert(sym.to_owned());
        }
        let abi = b.abi();
        let mut avs = Vec::new();
        let mut owned = Vec::new();
        for (i, a) in args.iter().enumerate() {
            if abi.arg(i) == AbiArg::BoxedFloat {
                if let Value::Float(literal) = a {
                    avs.push(
                        self.isa
                            .const_int(&mut self.b, literal.to_bits().cast_signed()),
                    );
                    continue;
                }
                if let Some(raw) = regs.float(a) {
                    avs.push(self.dst(|isa, b, d| isa.cast_f2i(b, d, raw)));
                    continue;
                }
            }
            let v = self.value(regs, a)?;
            avs.push(match abi.arg(i) {
                AbiArg::Immediate => self.raw_integer(regs, a, &v),
                AbiArg::BoxedFloat => self.unbox(&v),
                AbiArg::Raw => v.clone(),
            });
            if !regs.immediate(a) && !regs.loaned(a) {
                owned.push(v);
            }
        }
        // An owned buffer moves into the in-place result. Only the copy
        // path releases it.
        let moved = b == Builtin::TbufSet && args.first().is_some_and(|a| !regs.loaned(a));
        if moved {
            owned.remove(0);
        }
        // All reads and possible exits precede this point. Release
        // the cell's owner just for a non-reentrant buffer update.
        // The owned argument survives and real aliases still copy.
        if let Some(cell) = dst {
            let empty = self.isa.const_int(&mut self.b, NULL_WORD);
            self.isa
                .call_void(&mut self.b, rt::REF_SET, &[cell.to_owned(), empty]);
        }
        let t = match (b, avs.as_slice()) {
            (Builtin::TbufSet, [buffer, index, bits]) => self.buffer_store(
                buffer,
                index,
                bits,
                sym,
                if !moved {
                    scalar::Store::Borrowed
                } else if matches!(regs.buffer_loop, Some(Phase::Unique(_))) {
                    scalar::Store::Unique
                } else {
                    scalar::Store::Owned
                },
                regs.ranges.in_bounds(&args[0], &args[1]),
            ),
            _ => self.dst(|i, b, d| i.call(b, d, sym, &avs)),
        };
        let out = match abi.result() {
            AbiResult::Raw => t,
            AbiResult::RetagImmediate => self.retag(&t),
        };
        // Every builtin borrows its arguments, so the caller releases
        // them after the call, with one exception: `arena_exit` consumes
        // its value argument. That value may be an arena-owned cell
        // whose region the call itself reclaims, so even the no-op
        // release (a header read to see the arena bit) would touch
        // freed memory here; the runtime performs the caller's release
        // inside the call, while the region is still alive.
        if b != Builtin::ArenaExit {
            for v in owned {
                self.rc_dec(&v);
            }
        }
        Ok(out)
    }

    fn lower_tail(&mut self, regs: &Regs, c: &Comp) -> Result<(), String> {
        Stack::new()
            .enter(|stk| self.lower_tail_on(stk, regs, c))
            .finish()
    }

    async fn lower_tail_on(&mut self, stk: &mut Stk, regs: &Regs, c: &Comp) -> Result<(), String> {
        let mut c = c;
        let mut inner: Option<Regs> = None;
        loop {
            let regs = inner.as_ref().unwrap_or(regs);
            match c {
                Comp::Bind(m, x, n) => {
                    if let Comp::Call(g, args) = m.as_ref() {
                        if let Some(t) = self.trmc.as_ref() {
                            if *g == t.name && args.len() == t.arity {
                                if let Some(shape) = trmc_shape(n, x.as_str()) {
                                    let t = t.clone();
                                    return self.trmc_step(regs, args, &shape, &t);
                                }
                            }
                        }
                    }
                    let bound = self.lower_binding(stk, regs, m, *x, n).await?;
                    inner = Some(bound);
                    c = n;
                }
                Comp::If(v, t, e) => {
                    return self.lower_if(stk, regs, v, t, e, true).await.map(|_| ())
                }
                Comp::Case(val, arms) => {
                    return self
                        .lower_case(stk, regs, val, arms, true)
                        .await
                        .map(|_| ())
                }
                // Free the cell into a token, bind it, then lower the body in tail
                // position so a `Reuse`-shaped TRMC tail inside it still loops. Same
                // instruction sequence the threaded `bind (reuse_token ..)` emitted.
                Comp::WithReuse { token, freed, body } => {
                    let scope = self.reuse_scope(regs, *token, freed)?;
                    inner = Some(scope);
                    c = body;
                }
                Comp::Call(name, args) => {
                    if let Some(t) = self.trmc.clone() {
                        if *name == t.name && args.len() == t.arity {
                            let mut avs = self.values(regs, args)?;
                            avs.push(t.extra.clone());
                            let r = self.dst(|i, b, d| i.musttail_call(b, d, &t.sym, &avs));
                            self.isa.ret(&mut self.b, &r);
                        } else {
                            let r = self.lower_step(regs, c, None)?;
                            self.trmc_finish(&r, &t);
                        }
                        return Ok(());
                    }
                    let arity = self.fn_arity(name.as_str())?;
                    if loops_as_tail_call(args.len(), arity, self.cur_arity) {
                        let mut avs: Vec<String> = args
                            .iter()
                            .map(|a| self.value(regs, a))
                            .collect::<Result<_, _>>()?;
                        let f = if regs.buffer_loop.is_some_and(|phase| phase.owner() == *name) {
                            if let Some(bounds) = self.entry_ranges.and_then(|e| e.get(name)) {
                                for ((word, arg), bound) in avs.iter_mut().zip(args).zip(bounds) {
                                    if bound.immediate() {
                                        *word = self.raw_integer(regs, arg, word);
                                    }
                                }
                            }
                            unique_loop(name.as_str())
                        } else {
                            Self::sym(name.as_str())
                        };
                        let t = self.dst(|i, b, d| i.musttail_call(b, d, &f, &avs));
                        self.isa.ret(&mut self.b, &t);
                    } else {
                        let r = self.lower_step(regs, c, None)?;
                        self.isa.ret(&mut self.b, &r);
                    }
                    return Ok(());
                }
                _ => {
                    let r = self.lower_into(stk, regs, c, None).await?;
                    match self.trmc.clone() {
                        Some(t) => self.trmc_finish(&r, &t),
                        None => self.isa.ret(&mut self.b, &r),
                    }
                    return Ok(());
                }
            }
        }
    }

    fn trmc_finish(&mut self, r: &str, t: &TrmcCtx) {
        match t.mode {
            TrmcMode::Hole => {
                let p = self.dst(|i, b, d| i.inttoptr(b, d, &t.extra));
                self.isa.store(&mut self.b, r, &p);
                self.isa.ret(&mut self.b, r);
            }
            TrmcMode::Acc => {
                let s = self.prim(CoreOp::Add, r, &t.extra);
                self.rc_dec(r);
                self.rc_dec(&t.extra);
                self.isa.ret(&mut self.b, &s);
            }
        }
    }

    fn trmc_step(
        &mut self,
        regs: &Regs,
        args: &[Value],
        shape: &TrmcShape<'_>,
        t: &TrmcCtx,
    ) -> Result<(), String> {
        let mut avs = self.values(regs, args)?;
        match shape {
            TrmcShape::Acc(other) => {
                let c = self.value(regs, other)?;
                let acc2 = self.prim(CoreOp::Add, &t.extra, &c);
                self.rc_dec(&t.extra);
                self.rc_dec(&c);
                avs.push(acc2);
            }
            TrmcShape::Ctor {
                token,
                tag,
                fields,
                hole,
            } => {
                let mut fvs = Vec::new();
                for (i, fval) in fields.iter().enumerate() {
                    fvs.push(if i == *hole {
                        self.isa.const_int(&mut self.b, 0)
                    } else {
                        self.value(regs, fval)?
                    });
                }
                let token = token
                    .as_ref()
                    .map(|tok| {
                        regs.get(tok)
                            .map(String::as_str)
                            .ok_or_else(|| format!("codegen: unbound {tok}"))
                    })
                    .transpose()?;
                let ptr = self.alloc_ptr(fields.len(), token);
                let cell = self.fill_obj(&ptr, *tag, &fvs);
                let off = field_slot_off(*hole);
                let hp = self.dst(|i, b, d| i.gep(b, d, &ptr, off));
                let hole_int = self.dst(|i, b, d| i.ptrtoint(b, d, &hp));
                let parent = self.dst(|i, b, d| i.inttoptr(b, d, &t.extra));
                self.isa.store(&mut self.b, &cell, &parent);
                avs.push(hole_int);
            }
        }
        let r = self.dst(|i, b, d| i.musttail_call(b, d, &t.sym, &avs));
        self.isa.ret(&mut self.b, &r);
        Ok(())
    }

    async fn lower_if(
        &mut self,
        stk: &mut Stk,
        regs: &Regs,
        v: &Value,
        t: &Comp,
        e: &Comp,
        tail: bool,
    ) -> Result<String, String> {
        let refined = regs.ranges.then_scope(v).map(|ranges| Regs {
            ranges,
            ..regs.clone()
        });
        let yes = refined.as_ref().unwrap_or(regs);
        let vc = self.value(regs, v)?;
        let one = self.isa.const_int(&mut self.b, 1);
        let c = self.dst(|i, b, d| i.icmp(b, d, Cmp::Ne, &vc, &one));
        let lt = self.b.label();
        let le = self.b.label();
        if tail {
            self.isa.cond_br(&mut self.b, &c, &lt, &le);
            self.isa.open_block(&mut self.b, &lt);
            stk.descend(|stk| self.lower_tail_on(stk, yes, t)).await?;
            self.isa.open_block(&mut self.b, &le);
            stk.descend(|stk| self.lower_tail_on(stk, regs, e)).await?;
            return Ok(String::new());
        }
        let lm = self.b.label();
        self.isa.cond_br(&mut self.b, &c, &lt, &le);
        self.isa.open_block(&mut self.b, &lt);
        let rt = self.lower_child(stk, yes, t, None).await?;
        let pt = self.b.cur.clone();
        self.isa.jump_merge(&mut self.b, &lm, &rt);
        self.isa.open_block(&mut self.b, &le);
        let re = self.lower_child(stk, regs, e, None).await?;
        let pe = self.b.cur.clone();
        self.isa.jump_merge(&mut self.b, &lm, &re);
        let r = self.b.tmp();
        self.isa
            .open_merge(&mut self.b, &lm, &r, &[(rt, pt), (re, pe)]);
        Ok(r)
    }

    async fn lower_case(
        &mut self,
        stk: &mut Stk,
        regs: &Regs,
        val: &Value,
        arms: &[(CorePat, Comp)],
        tail: bool,
    ) -> Result<String, String> {
        let ptr_int = self.value(regs, val)?;
        let ptr = self.dst(|i, b, d| i.inttoptr(b, d, &ptr_int));

        let or_null = arms.iter().any(
            |(p, _)| matches!(p, CorePat::Ctor(name, _) if kw::is_or_null_ctor(name.as_str())),
        );
        let needs_tag = arms.iter().any(|(p, _)| matches!(p, CorePat::Ctor(..)));
        let tag = if or_null {
            // Null-word dispatch: the scrutinee is the wired nullable, so there
            // is no header cell to read (`Null` is the bare zero word). The tag
            // is derived from the word itself; `zext(word != 0)` is exactly the
            // wired tag pair (asserted next to `ctor_tag`).
            let zero = self.isa.const_int(&mut self.b, NULL_WORD);
            let nz = self.dst(|i, b, d| i.icmp(b, d, Cmp::Ne, &ptr_int, &zero));
            Some(self.dst(|i, b, d| i.zext(b, d, &nz)))
        } else if needs_tag {
            let tag_ptr = self.dst(|i, b, d| i.gep(b, d, &ptr, TAG_OFF));
            Some(self.dst(|i, b, d| i.load(b, d, &tag_ptr)))
        } else {
            None
        };

        let merge_lbl = self.b.label();
        let default_lbl = self.b.label();
        let arm_lbls: Vec<String> = arms.iter().map(|_| self.b.label()).collect();

        let wild_idx = arms
            .iter()
            .position(|(p, _)| matches!(p, CorePat::Wild | CorePat::Var(_)));

        if let Some(t) = &tag {
            let mut cases: Vec<(i64, String)> = Vec::new();
            for (i, (pat, _)) in arms.iter().enumerate() {
                if let CorePat::Ctor(name, _) = pat {
                    if let Some(tag) = ctor_tag(self.ctors, name.as_str()) {
                        cases.push((idx64(tag), arm_lbls[i].clone()));
                    }
                }
            }
            self.isa.switch(&mut self.b, t, &default_lbl, &cases);
        } else {
            // No tag dispatch: every arm is tuple/var/wild and irrefutable, so
            // first-match order means the first arm wins.
            self.isa.jump(&mut self.b, &arm_lbls[0]);
        }

        self.isa.open_block(&mut self.b, &default_lbl);
        if let Some(idx) = wild_idx {
            self.isa.jump(&mut self.b, &arm_lbls[idx]);
        } else {
            // Exhaustiveness proves this dead for well-typed code; a compiler bug
            // that slips an uncovered tag here aborts with a diagnostic (matching
            // the interpreter's clean error) rather than executing raw-UB
            // `unreachable`, mirroring the apply-arity trap.
            self.isa.call_void(&mut self.b, rt::MATCH_ERROR, &[]);
            self.isa.unreachable(&mut self.b);
        }

        let mut phis: Vec<(String, String)> = vec![];
        for (arm_idx, (pat, body)) in arms.iter().enumerate() {
            self.isa.open_block(&mut self.b, &arm_lbls[arm_idx]);
            let mut arm_regs = regs.clone();
            match pat {
                CorePat::Ctor(name, fields) if kw::is_or_null_ctor(name.as_str()) => {
                    // `This(x)` binds the scrutinee word itself (the element IS
                    // the value); `Null` has no fields. Never read through the
                    // pointer here: a null scrutinee has no cell.
                    if let Some(Some(vname)) = fields.first() {
                        arm_regs.insert(*vname, ptr_int.clone());
                    }
                }
                CorePat::Ctor(_, fields) | CorePat::Tuple(fields) => {
                    for (fi, sub) in fields.iter().enumerate() {
                        if let Some(vname) = sub {
                            let off = field_slot_off(fi);
                            let fp = self.dst(|i, b, d| i.gep(b, d, &ptr, off));
                            let fv = self.dst(|i, b, d| i.load(b, d, &fp));
                            arm_regs.insert(*vname, fv);
                        }
                    }
                }
                CorePat::Var(vname) => {
                    arm_regs.insert(*vname, ptr_int.clone());
                }
                CorePat::Wild => {}
            }
            if tail {
                stk.descend(|stk| self.lower_tail_on(stk, &arm_regs, body))
                    .await?;
            } else {
                let r = self.lower_child(stk, &arm_regs, body, None).await?;
                let cur = self.b.cur.clone();
                self.isa.jump_merge(&mut self.b, &merge_lbl, &r);
                phis.push((r, cur));
            }
        }

        if tail {
            return Ok(String::new());
        }
        let result = self.b.tmp();
        self.isa.open_merge(&mut self.b, &merge_lbl, &result, &phis);
        Ok(result)
    }

    // Exhaustive over `CoreOp`: adding a primitive is a compile error here rather
    // than a silently mis-lowered op. The int add/sub and comparison lanes share
    // the immediate fast-path scaffold (`both_imm` then `fast`/`slow`/`merge`).
    fn prim(&mut self, op: CoreOp, a: &str, b: &str) -> String {
        match op {
            CoreOp::Addf | CoreOp::Subf | CoreOp::Mulf | CoreOp::Divf => {
                unreachable!("float arithmetic uses scalar operands")
            }
            CoreOp::Eqf | CoreOp::Nef | CoreOp::Ltf | CoreOp::Lef | CoreOp::Gtf | CoreOp::Gef => {
                let fa = self.f_in(a);
                let fb = self.f_in(b);
                let pred = match op {
                    CoreOp::Eqf => Cmp::Eq,
                    CoreOp::Nef => Cmp::Ne,
                    CoreOp::Ltf => Cmp::Lt,
                    CoreOp::Lef => Cmp::Le,
                    CoreOp::Gtf => Cmp::Gt,
                    _ => Cmp::Ge,
                };
                let c = self.dst(|i, bf, d| i.fcmp(bf, d, pred, &fa, &fb));
                let z = self.dst(|i, bf, d| i.zext(bf, d, &c));
                self.retag(&z)
            }
            CoreOp::Mul | CoreOp::Div | CoreOp::Rem => {
                let sym = match op {
                    CoreOp::Mul => rt::INT_MUL,
                    CoreOp::Div => rt::INT_DIV,
                    _ => rt::INT_REM,
                };
                self.used_rt.insert(sym.into());
                let args = [a.to_string(), b.to_string()];
                self.dst(|i, bf, d| i.call(bf, d, sym, &args))
            }
            CoreOp::Add | CoreOp::Sub => self.prim_addsub(op, a, b, None),
            CoreOp::Eq | CoreOp::Ne | CoreOp::Lt | CoreOp::Le | CoreOp::Gt | CoreOp::Ge => {
                self.prim_icmp(op, a, b)
            }
        }
    }

    fn prim_addsub(&mut self, op: CoreOp, a: &str, b: &str, literal: Option<i64>) -> String {
        let cond = self.both_imm(a, b);
        let fast = self.b.label();
        let slow = self.b.label();
        let merge = self.b.label();
        let (instr, sym) = if op == CoreOp::Add {
            (IntOp::Add, rt::INT_ADD)
        } else {
            (IntOp::Sub, rt::INT_SUB)
        };
        self.used_rt.insert(sym.into());
        let fastok = self.b.label();
        self.isa.cond_br(&mut self.b, &cond, &fast, &slow);
        self.isa.open_block(&mut self.b, &fast);
        let rf = if let Some(n) = literal {
            // Changing a tagged word by twice the literal preserves its tag.
            // With a known direction, signed wrap is exactly a reversal of
            // order. Subtract directly so the minimum literal also works.
            let delta = self.isa.const_int(&mut self.b, n.wrapping_shl(1));
            let r = self.dst(|i, bf, d| i.bin(bf, d, instr, a, &delta));
            let increasing = (op == CoreOp::Add) == (n >= 0);
            let pred = if increasing { Cmp::Ge } else { Cmp::Le };
            let fit = self.dst(|i, bf, d| i.icmp(bf, d, pred, &r, a));
            self.isa.cond_br(&mut self.b, &fit, &fastok, &slow);
            self.isa.open_block(&mut self.b, &fastok);
            r
        } else {
            let ua = self.untag(a);
            let ub = self.untag(b);
            let r = self.dst(|i, bf, d| i.bin(bf, d, instr, &ua, &ub));
            let one = self.isa.const_int(&mut self.b, 1);
            let s = self.dst(|i, bf, d| i.bin(bf, d, IntOp::Shl, &r, &one));
            let back = self.dst(|i, bf, d| i.bin(bf, d, IntOp::Ashr, &s, &one));
            let fit = self.dst(|i, bf, d| i.icmp(bf, d, Cmp::Eq, &back, &r));
            self.isa.cond_br(&mut self.b, &fit, &fastok, &slow);
            self.isa.open_block(&mut self.b, &fastok);
            self.dst(|i, bf, d| i.bin(bf, d, IntOp::Or, &s, &one))
        };
        let pf = self.b.cur.clone();
        self.isa.jump_merge(&mut self.b, &merge, &rf);
        self.isa.open_block(&mut self.b, &slow);
        let args = [a.to_string(), b.to_string()];
        let rs = self.dst(|i, bf, d| i.call(bf, d, sym, &args));
        let ps = self.b.cur.clone();
        self.isa.jump_merge(&mut self.b, &merge, &rs);
        let out = self.b.tmp();
        self.isa
            .open_merge(&mut self.b, &merge, &out, &[(rf, pf), (rs, ps)]);
        out
    }

    fn integer_cmp(&mut self, op: CoreOp, a: &str, b: &str) -> String {
        let pred = match op {
            CoreOp::Eq => Cmp::Eq,
            CoreOp::Ne => Cmp::Ne,
            CoreOp::Lt => Cmp::Lt,
            CoreOp::Le => Cmp::Le,
            CoreOp::Gt => Cmp::Gt,
            _ => Cmp::Ge,
        };
        let c = self.dst(|i, bf, d| i.icmp(bf, d, pred, a, b));
        let z = self.dst(|i, bf, d| i.zext(bf, d, &c));
        self.retag(&z)
    }

    fn prim_icmp(&mut self, op: CoreOp, a: &str, b: &str) -> String {
        let cond = self.both_imm(a, b);
        let fast = self.b.label();
        let slow = self.b.label();
        let merge = self.b.label();
        // Tagging is order-preserving, so immediates compare as tagged words.
        self.used_rt.insert(rt::INT_CMP.into());
        self.isa.cond_br(&mut self.b, &cond, &fast, &slow);
        self.isa.open_block(&mut self.b, &fast);
        let rf = self.integer_cmp(op, a, b);
        let pf = self.b.cur.clone();
        self.isa.jump_merge(&mut self.b, &merge, &rf);
        self.isa.open_block(&mut self.b, &slow);
        let args = [a.to_string(), b.to_string()];
        let c = self.dst(|i, bf, d| i.call(bf, d, rt::INT_CMP, &args));
        let zero = self.isa.const_int(&mut self.b, 0);
        let rs = self.integer_cmp(op, &c, &zero);
        let ps = self.b.cur.clone();
        self.isa.jump_merge(&mut self.b, &merge, &rs);
        let out = self.b.tmp();
        self.isa
            .open_merge(&mut self.b, &merge, &out, &[(rf, pf), (rs, ps)]);
        out
    }

    fn both_imm(&mut self, a: &str, b: &str) -> String {
        let t = self.dst(|i, bf, d| i.bin(bf, d, IntOp::And, a, b));
        let one = self.isa.const_int(&mut self.b, 1);
        let bit = self.dst(|i, bf, d| i.bin(bf, d, IntOp::And, &t, &one));
        self.dst(|i, bf, d| i.icmp(bf, d, Cmp::Eq, &bit, &one))
    }

    // Bind each function parameter to its `%a{i}` SSA register and return the
    // ordered list of register names for the function header.
    fn bind_a_params(regs: &mut Regs, params: &[Sym]) -> Vec<String> {
        params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let r = format!("%a{i}");
                regs.insert(*p, r.clone());
                r
            })
            .collect()
    }

    fn function(&mut self, f: &CoreFn, body: &Comp) -> Result<String, String> {
        self.current_owner = Some(f.name);
        if let Some(body) = self.direct_body(f, body, false)? {
            return Ok(body);
        }
        if let Some(mode) = trmc_mode(f.name.as_str(), f.params.len(), body) {
            // The rewrite threads and fills one cell in place, which a second
            // resumption of the surrounding continuation would corrupt. Effect
            // lowering reifies every multishot handler before emission, so a
            // function reaching this rewrite carries no resumable effect node;
            // assert that precondition here so a future pass reordering trips
            // rather than silently miscompiling.
            assert!(
                trmc_resumption_safe(body),
                "TRMC rewrite of `{}` reached a body with a resumable effect node; \
                 effect lowering must run before emission so the in-place hole cannot \
                 be observed by a second resumption",
                f.name.as_str()
            );
            return self.trmc_function(f, body, mode);
        }
        self.b.reset();
        let mut regs = Regs::default();
        let params = Self::bind_a_params(&mut regs, &f.params);
        if self.entry_ranges.is_some() {
            regs.ranges = Scope::enabled();
        }
        if let Some(bounds) = self.entry_ranges.and_then(|e| e.get(&f.name)) {
            for (&x, &bound) in f.params.iter().zip(bounds) {
                regs.ranges.insert(x, bound);
                if let Some((_, flag)) = regs.bindings.get_mut(&x) {
                    *flag = bound.immediate();
                }
            }
        }
        self.cur_arity = f.params.len();
        let header = self.isa.fn_define(&Self::sym(f.name.as_str()), &params);
        self.isa.open_entry(&mut self.b);
        // Count one driver work-step per entry to a free-monad driver (stderr-only
        // under PRISM_DRIVE_STATS, so stdout is untouched). This is the counter
        // whose asymptotics track the trampoline's actual work.
        if is_free_monad_driver(f.name.as_str()) {
            self.isa.call_void(&mut self.b, rt::DRIVE_STEP, &[]);
        }
        if buffer_loop::eligible(f, body) {
            regs.buffer_loop = Some(Phase::First(f.name));
        }
        self.lower_tail(&regs, body)?;
        let mut out = format!("{header}{}{}", self.b.body, self.isa.fn_close());
        if regs.buffer_loop.is_some() {
            self.b.reset();
            out.push_str(&self.isa.fn_define(&unique_loop(f.name.as_str()), &params));
            self.isa.open_entry(&mut self.b);
            regs.buffer_loop = Some(Phase::Unique(f.name));
            // Entry facts cover both the peeled iteration and every backedge.
            // Preserve a plain induction variable through tail recursion.
            if let Some(bounds) = self.entry_ranges.and_then(|e| e.get(&f.name)) {
                for ((&x, param), bound) in f.params.iter().zip(&params).zip(bounds) {
                    if bound.immediate() {
                        regs.raw_ints.insert(x, param.clone());
                        regs.bindings.insert(x, (self.retag(param), true));
                    }
                }
            }
            self.lower_tail(&regs, body)?;
            out.push_str(&self.b.body);
            out.push_str(&self.isa.fn_close());
        }
        Ok(out)
    }

    // The helper family has a disjoint native prefix, and its Core-name suffix
    // uses the same reversible encoding as ordinary functions.
    fn trmc_function(&mut self, f: &CoreFn, body: &Comp, mode: TrmcMode) -> Result<String, String> {
        let sym = super::trmc_symbol(f.name.as_str());
        self.b.reset();
        let mut regs = Regs::default();
        let mut params = Self::bind_a_params(&mut regs, &f.params);
        let extra = format!("%a{}", f.params.len());
        params.push(extra.clone());
        self.cur_arity = params.len();
        self.trmc = Some(TrmcCtx {
            name: f.name,
            sym: sym.clone(),
            arity: f.params.len(),
            mode,
            extra,
        });
        let header = self.isa.fn_define(&sym, &params);
        self.isa.open_entry(&mut self.b);
        let lowered = self.lower_tail(&regs, body);
        self.trmc = None;
        lowered?;
        let helper = format!("{header}{}{}", self.b.body, self.isa.fn_close());

        self.b.reset();
        let params: Vec<String> = (0..f.params.len()).map(|i| format!("%a{i}")).collect();
        let header = self.isa.fn_define(&Self::sym(f.name.as_str()), &params);
        self.isa.open_entry(&mut self.b);
        let mut args = params;
        match mode {
            TrmcMode::Hole => {
                let slot = self.dst(Isa::alloca_word);
                let si = self.dst(|i, b, d| i.ptrtoint(b, d, &slot));
                args.push(si);
                let _ = self.dst(|i, b, d| i.call(b, d, &sym, &args));
                let r = self.dst(|i, b, d| i.load(b, d, &slot));
                self.isa.ret(&mut self.b, &r);
            }
            TrmcMode::Acc => {
                args.push(self.isa.const_int(&mut self.b, 1));
                let r = self.dst(|i, b, d| i.call(b, d, &sym, &args));
                self.isa.ret(&mut self.b, &r);
            }
        }
        Ok(format!(
            "{helper}\n{header}{}{}",
            self.b.body,
            self.isa.fn_close()
        ))
    }

    fn lam_fn(&mut self, idx: usize) -> Result<String, String> {
        self.current_owner = Some(self.lams[idx].owner);
        let tag = self.lams[idx].tag;
        let params = self.lams[idx].params.clone();
        let free_vars = self.lams[idx].free_vars.clone();
        let body = self.lams[idx].body.clone();

        self.b.reset();
        let mut regs = Regs::default();
        let mut all_params = Vec::new();
        for (i, fv) in free_vars.iter().enumerate() {
            let r = format!("%_fv{i}");
            regs.insert(*fv, r.clone());
            all_params.push(r);
        }
        for (i, p) in params.iter().enumerate() {
            let r = format!("%{}", generated_param(i));
            regs.insert(*p, r.clone());
            all_params.push(r);
        }

        self.cur_arity = all_params.len();
        let header = self.isa.fn_define(&super::lam_symbol(tag), &all_params);
        self.isa.open_entry(&mut self.b);
        match body {
            LamBody::Core(c) => self.lower_tail(&regs, &c)?,
            LamBody::Curry { target } => {
                // Captured fields (target fvs ++ already-supplied args) are owned
                // by this adapter's closure, which its caller drops after the
                // call, so dup each before forwarding into the consuming target
                // call. The remaining params arrived owned and forward as-is.
                let captured = free_vars.len();
                for r in all_params.iter().take(captured) {
                    self.isa
                        .call_void(&mut self.b, rt::RC_INC, slice::from_ref(r));
                }
                let target_tag = self.lams[target].tag;
                let r = self.dst(|i, b, d| {
                    i.call(b, d, &super::lam_symbol(target_tag), &all_params);
                });
                self.isa.ret(&mut self.b, &r);
            }
        }
        Ok(format!("{header}{}{}", self.b.body, self.isa.fn_close()))
    }
}

/// Escape a string for an MLIR string literal: printable ASCII verbatim,
/// backslash, quote and non-printables as two-digit hex escapes.
#[cfg(feature = "mlir")]
pub(super) fn escape_str(s: &str) -> String {
    let mut escaped = String::new();
    for b in s.bytes() {
        match b {
            b'\\' => escaped.push_str("\\5C"),
            b'"' => escaped.push_str("\\22"),
            ASCII_PRINTABLE_LO..=ASCII_PRINTABLE_HI => escaped.push(b as char),
            _ => write!(escaped, "\\{b:02X}").unwrap(),
        }
    }
    escaped
}

#[cfg(test)]
mod tests {
    use prism_core::core::builtins::{Builtin, BuiltinKind, BUILTINS};

    use super::super::abi;
    use super::{Comp, CoreOp, IoOp, Regs, Sym, Value};

    #[test]
    fn immediate_proofs_stop_at_shadowing_and_integer_promotion() {
        let x = Sym::fresh();
        let y = Sym::fresh();
        let read = Comp::Io(IoOp::ReadInt, vec![]);
        let byte = Comp::StrBuiltin(Builtin::ByteAt, vec![Value::Str("a".into()), Value::Int(0)]);
        let mut regs = Regs::default().bind(x, "byte".into(), &byte);
        let var = Value::Var(x);
        assert!(regs.immediate(&var));
        assert!(!regs.immediate(&Value::Float(1.0)));
        let add = Comp::Prim(CoreOp::Add, var.clone(), Value::Int(1));
        let unknown = regs.bind(y, "sum".into(), &add);
        assert!(!unknown.immediate(&Value::Var(y)));
        let nested = Comp::Bind(Box::new(read), x, Box::new(Comp::Return(var.clone())));
        let inner = regs.bind(y, "input".into(), &nested);
        assert!(!inner.immediate(&Value::Var(y)));
        regs.insert(x, "field".into());
        assert!(!regs.immediate(&var));
    }

    fn c_def(name: &str) -> i64 {
        let prefix = format!("#define {name} ");
        let line = super::rt::RUNTIME_FILES
            .iter()
            .flat_map(|(_, body, _)| body.lines())
            .find(|l| l.starts_with(&prefix))
            .unwrap_or_else(|| panic!("{name} not defined in any runtime/ module"));
        let val = line[prefix.len()..].trim_end();
        if let Some(inner) = val.strip_prefix('(').and_then(|v| v.strip_suffix(')')) {
            // The parenthesized shift form `(1L << n)` the rc-word markers use.
            let (base, shift) = inner
                .split_once("<<")
                .unwrap_or_else(|| panic!("{name}: unsupported parenthesized define"));
            let base: i64 = base.trim().trim_end_matches('L').parse().unwrap();
            return base << shift.trim().parse::<u32>().unwrap();
        }
        let val = val.trim_end_matches('L');
        val.strip_prefix("0x").map_or_else(
            || val.parse().unwrap(),
            |hex| i64::from_str_radix(hex, 16).unwrap(),
        )
    }

    #[test]
    fn layout_matches_runtime() {
        // The generated mirror against the embedded header text, parsed here
        // by an independent reader: a radix or suffix bug in the build-script
        // parser cannot survive this, and a tag added to the C header without
        // reaching the mirror fails the count below.
        for (name, value) in abi::RESERVED_HEAP_TAGS {
            assert_eq!(c_def(name), value, "{name} drifted from the C header");
        }
        assert_eq!(
            abi::RESERVED_HEAP_TAGS.len(),
            super::rt::RUNTIME_FILES
                .iter()
                .flat_map(|(_, body, _)| body.lines())
                .filter(|l| {
                    l.strip_prefix("#define PRISM_")
                        .and_then(|rest| rest.split_once(' '))
                        .is_some_and(|(name, _)| name.ends_with("_TAG"))
                })
                .count(),
            "the runtime defines a PRISM_*_TAG the generated mirror missed"
        );
        assert_eq!(c_def("PRISM_TAG_W") * abi::WORD_BYTES, abi::TAG_OFF);
        assert_eq!(c_def("PRISM_HDR_WORDS") * abi::WORD_BYTES, abi::HDR_BYTES);
        assert_eq!(c_def("PRISM_RC_W"), 0);
        assert_eq!(c_def("PRISM_WORD_BYTES"), abi::WORD_BYTES);
        assert_eq!(c_def("PRISM_ARITY_W") * abi::WORD_BYTES, abi::ARITY_OFF);
        // Every stored slot (constructor field, closure capture, TRMC hole) is
        // one runtime word wide, starting right after the header: the fixed
        // stride `field_slot_off` bakes in and the C runtime walks with.
        assert_eq!(abi::field_slot_off(0), abi::HDR_BYTES);
        for index in 1..4 {
            assert_eq!(
                abi::field_slot_off(index) - abi::field_slot_off(index - 1),
                abi::WORD_BYTES
            );
        }
    }

    #[test]
    fn static_cell_matches_runtime() {
        // The rc word codegen writes into every static string cell, checked
        // against the embedded header by the independent parser above: the
        // marker is the header's bit, is a single bit, and shares no bit with
        // the other rc-word markers, so no rc-word test can conflate the
        // image-owned, region-owned, and forwarded cases.
        assert_eq!(c_def("PRISM_STATIC_CELL"), abi::STATIC_CELL);
        assert_eq!(abi::STATIC_CELL.count_ones(), 1);
        assert_eq!(abi::STATIC_CELL & c_def("PRISM_ARENA_OWNED"), 0);
        assert_eq!(abi::STATIC_CELL & c_def("PRISM_ARENA_FORWARDED"), 0);
        // The inert mask stays exactly the two ownership markers: a future
        // inert class must extend that one definition, where every rc-writing
        // site already looks, rather than patching sites by hand.
        let inert = "#define PRISM_RC_INERT (PRISM_ARENA_OWNED | PRISM_STATIC_CELL)";
        assert!(
            super::rt::RUNTIME_FILES
                .iter()
                .flat_map(|(_, body, _)| body.lines())
                .any(|l| l.trim_end() == inert),
            "PRISM_RC_INERT changed shape in the runtime header"
        );
    }

    // `Builtin::abi` is exhaustive (no wildcard), so the compiler already forces
    // every variant to declare its convention and rejects a symbol that no
    // `Builtin` produces. This checks the remaining well-formedness invariant the
    // type system cannot: every tagged arg index stays within the builtin's
    // arity and no arg is both immediate and float, so re-arity-ing a builtin
    // trips here rather than mis-tagging a call at runtime.
    #[test]
    fn builtin_abi_within_arity() {
        for &(name, arity, kind) in BUILTINS {
            if kind != BuiltinKind::Str {
                continue;
            }
            let b =
                Builtin::from_name(name).expect("str builtin in BUILTINS has no Builtin variant");
            assert!(
                b.abi().args_within(arity),
                "{name} tags an argument beyond arity {arity}"
            );
        }
    }
}
