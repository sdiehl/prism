use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::Write as _;
use std::rc::Rc;
use std::{io, mem};

use num_bigint::BigInt;

use crate::core::builtins::Builtin;
use crate::core::{Comp, Core, CoreFn, CorePat};
use crate::lineage::provenance::{
    CapEvent, CapOp, EventValue, Observation, OP_CONSOLE_EPRINT, OP_CONSOLE_NEWLINE,
    OP_CONSOLE_PRINT, OP_CONSOLE_READ_INT, OP_CONSOLE_READ_LINE, OP_FS_APPEND_FILE, OP_FS_CALL,
    OP_FS_REMOVE_FILE, OP_FS_WRITE_BYTES, OP_FS_WRITE_FILE, OP_PROC_COLLECT,
    OP_PROC_COLLECT_PIPELINE, OP_RANDOM_RAND,
};
use crate::names::{is_var_op, ENTRY_POINT};
use crate::sym::Sym;
use crate::types::{CONS, FLOAT_BUF, NIL};

/// The `kont`-kind wire codec.
///
/// Serializes a live interpreter continuation (the frame stack, the lowered node
/// graph, and the runtime values it holds) as a portable envelope, and reads one
/// back.
pub mod kont;
#[cfg(test)]
mod runtime_oracle;

mod builtin;
mod fs;
mod mobility;
mod net;
mod node;
mod proc;
mod tape;

pub use builtin::fmt_g;
pub use node::{Atom, Cmp, HandleInfo, Node};
pub use tape::{Obs, Tape};

use builtin::{float_builtin, neg_rv, prim, str_builtin};
use node::{lower, lower_runtime};
use tape::{
    capability_obs, event_args, event_value_of_rv, net_obs, net_outcome, obs_of_rv, rv_of_obs,
    ObsKind,
};

// How values that have no surface syntax render in `show`/`repr`. `print` goes
// through `show`, so these must stay byte-identical to the native runtime's own
// output; keeping them as named constants makes that contract changeable in one
// place rather than as ad-hoc literals.
const UNIT_REPR: &str = "()";
const FUNCTION_REPR: &str = "<function>";
const CONTINUATION_REPR: &str = "<continuation>";
const LOCAL_REF_REPR: &str = "<local-ref>";
const NO_MAIN_FUNCTION: &str = "no main function";

// Why a durable run refuses each kind of whole-exchange host call.
const DURABLE_NO_CHILD: &str = "a durable run cannot spawn a child process";
const DURABLE_NO_FILESYSTEM: &str = "a durable run cannot reach the host filesystem";

// One encoded request the host answers in a single step: the operation it is
// recorded as, what it acts on (for the provenance event), why a durable run
// refuses it, and the host half that answers it.
struct HostExchange {
    op: CapOp,
    subject: String,
    durable: &'static str,
    run: fn(&[u8]) -> Vec<u8>,
}

#[derive(Clone, Debug)]
pub enum Rv {
    Int(i64),
    I64(i64),
    U64(u64),
    Float(f64),
    Bool(bool),
    Unit,
    Str(String),
    Big(BigInt),
    Closure(Rc<[Sym]>, Cmp, Env),
    Thunk(Cmp, Env),
    Data(Sym, Fields),
    Tuple(Fields),
    Array(Fields),
    // An unboxed byte buffer, the storage under `Bytes`. Held as raw bytes (not
    // boxed `Rv`s) so it threads byte-for-byte identically to the native buffer
    // cell; shared via `Rc` for O(1) clone, copied on write for value semantics,
    // mirroring the runtime's rc==1 in-place / shared-copy discipline.
    Buf(Rc<Vec<u8>>),
    // An unboxed typed buffer of raw 8-byte words (`runtime/prism_tbuf.c`), the
    // flat storage under the tensor library. Held as raw bits (not boxed `Rv`s) so
    // it threads bit-for-bit identically to the native buffer cell, including NaN
    // payloads and subnormals; shared via `Rc`, copied on write, mirroring the
    // runtime's rc==1 in-place / shared-copy discipline.
    TBuf(Rc<Vec<u64>>),
    // A baseline 128-bit SIMD vector: two raw 64-bit words (float lanes as their
    // double bit patterns, integer lanes as two's-complement). Opaque: produced
    // and consumed only by the `simd_*` builtins, never shown, compared,
    // serialized, or hashed. Boxed so the two-word payload does not widen the
    // `Rv` enum (which every evaluator frame carries), keeping the recursive
    // render/drop stack depth of ordinary programs unchanged.
    Vec128(Rc<[u64; 2]>),
    // A captured continuation and, when the segment crossed a handler owing a
    // cleanup, the bit shared with the trigger frame that runs those cleanups
    // should the clause body finish without taking the continuation.
    Resume(Rc<[Frame]>, Option<Rc<Cell<bool>>>),
    // Verification-only runtime form for an effect-lowered local `var`. Ordinary
    // source interpretation never constructs it; only the explicit lowered-Core
    // evaluator does.
    Ref(Rc<RefCell<Self>>),
}

// Constructor payloads share structure via Rc, so cloning a value out of an env
// is O(1), not a deep copy. Drop drains children through a worklist rather than
// recursive drop glue, so freeing a deep structure cannot overflow the Rust
// stack (mirroring the C runtime's iterative prism_rc_dec).
#[derive(Clone, Debug)]
pub struct Fields(Rc<Vec<Rv>>);

impl std::ops::Deref for Fields {
    type Target = [Rv];
    fn deref(&self) -> &[Rv] {
        &self.0
    }
}

impl From<Vec<Rv>> for Fields {
    fn from(vs: Vec<Rv>) -> Self {
        Self(Rc::new(vs))
    }
}

impl Drop for Fields {
    fn drop(&mut self) {
        let Some(vs) = Rc::get_mut(&mut self.0) else {
            return;
        };
        if vs.is_empty() {
            return;
        }
        let mut work = mem::take(vs);
        drain(&mut work);
    }
}

// One worklist for every owned-value drop: children of a uniquely held
// container are moved onto the list instead of freed by recursive drop glue, so
// releasing a value or environment chain of any depth uses constant Rust stack.
// A shared child is left in place; the decrement leaves it to its remaining
// owner, whose own final drop re-enters here.
fn drain(work: &mut Vec<Rv>) {
    let mut i = 0;
    while i < work.len() {
        match mem::replace(&mut work[i], Rv::Unit) {
            Rv::Data(_, mut fs) | Rv::Tuple(mut fs) | Rv::Array(mut fs) => {
                if let Some(inner) = Rc::get_mut(&mut fs.0) {
                    work.append(&mut mem::take(inner));
                }
            }
            Rv::Closure(_, _, mut env) | Rv::Thunk(_, mut env) => {
                if let Some(map) = Rc::get_mut(&mut env) {
                    work.extend(mem::take(&mut map.0).into_values());
                }
            }
            Rv::Ref(mut cell) => {
                if let Some(cell) = Rc::get_mut(&mut cell) {
                    work.push(mem::replace(cell.get_mut(), Rv::Unit));
                }
            }
            Rv::Resume(mut frames, _) => {
                if let Some(frames) = Rc::get_mut(&mut frames) {
                    for f in frames {
                        let (Frame::Bind(_, _, env)
                        | Frame::Args(_, env)
                        | Frame::Handle(_, env)
                        | Frame::Unwind(_, env)) = f
                        else {
                            continue;
                        };
                        if let Some(map) = Rc::get_mut(env) {
                            work.extend(mem::take(&mut map.0).into_values());
                        }
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
}

type Env = Rc<EnvMap>;

// A closure or thunk environment. The map lives behind a newtype so that the
// final drop of a deep environment chain drains through the same worklist as
// `Fields`; the bare `Rc<BTreeMap>` it replaced freed one recursive-glue level
// per captured environment, which overflowed any fixed thread stack.
#[derive(Clone, Debug, Default)]
pub struct EnvMap(BTreeMap<Sym, Rv>);

impl std::ops::Deref for EnvMap {
    type Target = BTreeMap<Sym, Rv>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for EnvMap {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl From<BTreeMap<Sym, Rv>> for EnvMap {
    fn from(map: BTreeMap<Sym, Rv>) -> Self {
        Self(map)
    }
}

impl Drop for EnvMap {
    fn drop(&mut self) {
        // The worklist has to collect the map's values into a Vec, so skip the
        // allocation when no value can reach another `Rv` (the common case).
        if self.0.values().all(Rv::shallow) {
            return;
        }
        let mut work: Vec<Rv> = mem::take(&mut self.0).into_values().collect();
        drain(&mut work);
    }
}

// Pending work lives on a heap stack of frames, so object-program recursion
// never grows the Rust call stack. A captured continuation is the slice of
// frames between a `do` and its handler (handler included: deep semantics);
// resuming pushes a clone of that slice back, which keeps resume multishot.
#[derive(Clone, Debug)]
pub enum Frame {
    Bind(Sym, Cmp, Env),
    Args(Rc<[Atom]>, Env),
    Restore(Sym),
    Handle(Rc<HandleInfo>, Env),
    Mask(Rc<[Sym]>),
    // The cleanup clause of the handler frame pushed right above it, run once
    // when that handler is left: after its `return` clause on the normal path,
    // or from a trigger when a clause body drops the continuation.
    Unwind(Cmp, Env),
    // The cleanups a clause body owes for the continuation it holds, innermost
    // first. The bit is shared with that continuation: taking it clears the
    // bit, and a body that finishes with the bit still set runs the list before
    // its answer flows on.
    Trigger(Rc<Cell<bool>>, Vec<Cleanup>),
    // An answer held back while the cleanups still ahead of it run.
    Held(Rv, Vec<Cleanup>),
    // The floor of a landed continuation: its frames sit above this one and the
    // landing host's own continuation below. An effect performed above it never
    // reaches a handler below it.
    Landed,
}

// A cleanup clause closed by its handler's environment.
type Cleanup = (Cmp, Env);

// Run `pending` ahead of `v`, in order, then return `v` unchanged. Each cleanup
// answers unit, which the `Frame::Held` left behind discards on the way back.
fn cleanup_then(stack: &mut Vec<Frame>, v: Rv, pending: &[Cleanup]) -> State {
    match pending.split_first() {
        None => State::Ret(v),
        Some(((fin, env), rest)) => {
            stack.push(Frame::Held(v, rest.to_vec()));
            State::Eval(Rc::clone(fin), env.clone())
        }
    }
}

enum State {
    Eval(Cmp, Env),
    Ret(Rv),
}

// How a run of the machine loop ended: with a final value, or paused at a step
// budget with its whole pending state (the frame stack and the next transition)
// still live, ready to be snapshotted into a `kont` envelope or resumed in place.
enum Outcome {
    Done(Rv),
    Suspended { stack: Vec<Frame>, state: State },
}

impl Rv {
    /// Runtime shape tag. `print`/`show` dispatch on this, so the test corpus
    /// must exercise a direct `print` of each printable kind (see the
    /// `print_kind_coverage` oracle) or a backend mishandling of one shape can
    /// hide behind cases that only ever print strings.
    #[must_use]
    pub const fn kind(&self) -> &'static str {
        match self {
            Self::Int(_) => "Int",
            Self::I64(_) => "I64",
            Self::U64(_) => "U64",
            Self::Float(_) => "Float",
            Self::Bool(_) => "Bool",
            Self::Unit => "Unit",
            Self::Str(_) => "Str",
            Self::Big(_) => "Big",
            Self::Closure(..) => "Closure",
            Self::Thunk(..) => "Thunk",
            Self::Data(..) => "Data",
            Self::Tuple(_) => "Tuple",
            Self::Array(_) => "Array",
            Self::Buf(_) => "Buf",
            Self::TBuf(_) => FLOAT_BUF,
            Self::Vec128(_) => "Vec128",
            Self::Resume(..) => "Resume",
            Self::Ref(_) => "Ref",
        }
    }

    // Whether dropping this value can reach another `Rv`. A container holding
    // only shallow values frees without the `drain` worklist.
    const fn shallow(&self) -> bool {
        !matches!(
            self,
            Self::Closure(..)
                | Self::Thunk(..)
                | Self::Data(..)
                | Self::Tuple(_)
                | Self::Array(_)
                | Self::Resume(..)
                | Self::Ref(_)
        )
    }

    #[must_use]
    pub fn show(&self) -> String {
        self.render(false)
    }

    // Like `show`, but renders a value as it would be written as a literal:
    // strings quoted and escaped, including strings nested in lists, tuples, and
    // constructors. Used for result display (the REPL), where a bare `foo` is
    // ambiguous with an identifier; `print` keeps using `show` for raw output so
    // the backends stay byte-identical.
    #[must_use]
    pub fn repr(&self) -> String {
        self.render(true)
    }

    // The shared body of `show`/`repr`: `quote` only affects how strings render
    // (quoted and escaped vs raw), and it threads through list/tuple/constructor
    // fields. Arrays always render their elements unquoted (`repr` of an array
    // historically deferred to `show`), so the `Array` arm recurses via `show`.
    fn render(&self, quote: bool) -> String {
        let mut out = String::new();
        let mut pending = Vec::new();
        let mut piece = Piece::Value(self, quote);
        loop {
            match piece {
                Piece::Text(text) => out.push_str(text),
                Piece::Value(value, quote) => value.render_head(quote, &mut out, &mut pending),
            }
            match pending.pop() {
                Some(next) => piece = next,
                None => return out,
            }
        }
    }

    // Write everything of this value that precedes its first field, and queue
    // the fields, their separators and the closing text behind it. Fields are
    // rendered by the caller's loop, so nesting depth costs heap, not stack.
    fn render_head<'a>(&'a self, quote: bool, out: &mut String, pending: &mut Vec<Piece<'a>>) {
        match self {
            Self::Int(n) | Self::I64(n) => {
                let _ = write!(out, "{n}");
            }
            Self::U64(n) => {
                let _ = write!(out, "{n}");
            }
            Self::Float(f) => out.push_str(&fmt_g(*f)),
            Self::Bool(b) => {
                let _ = write!(out, "{b}");
            }
            Self::Unit => out.push_str(UNIT_REPR),
            Self::Str(s) if quote => {
                let _ = write!(out, "{s:?}");
            }
            Self::Str(s) => out.push_str(s),
            Self::Big(n) => {
                let _ = write!(out, "{n}");
            }
            Self::Closure(..) | Self::Thunk(..) => out.push_str(FUNCTION_REPR),
            Self::Resume(..) => out.push_str(CONTINUATION_REPR),
            Self::Ref(_) => out.push_str(LOCAL_REF_REPR),
            // Opaque: a SIMD vector has no surface representation. It only ever
            // reaches here through a diagnostic path, never ordinary output.
            Self::Vec128(_) => out.push_str("<simd>"),
            Self::Data(name, fs) => match self.list_elems() {
                Some(es) => {
                    out.push('[');
                    queue_fields(pending, es.into_iter(), "]", quote);
                }
                None if fs.is_empty() => {
                    let _ = write!(out, "{name}");
                }
                None => {
                    let _ = write!(out, "{name}(");
                    queue_fields(pending, fs.iter(), ")", quote);
                }
            },
            Self::Tuple(fs) => {
                out.push('(');
                queue_fields(pending, fs.iter(), ")", quote);
            }
            Self::Array(es) => {
                out.push_str("[|");
                queue_fields(pending, es.iter(), "|]", false);
            }
            // A raw buffer has no surface literal; render its bytes as lowercase
            // hex for debugging. Normal programs print a `Bytes` through its
            // stdlib `Show`, never a bare buffer through this path.
            Self::Buf(bytes) => {
                out.push_str("buf\"");
                for b in bytes.iter() {
                    let _ = write!(out, "{b:02x}");
                }
                out.push('"');
            }
            // A debug fallback: the tensor library owns user-facing rendering.
            Self::TBuf(words) => {
                let elems: Vec<String> = words.iter().map(|w| fmt_g(f64::from_bits(*w))).collect();
                let _ = write!(out, "fbuf[{}]", elems.join(", "));
            }
        }
    }

    fn list_elems(&self) -> Option<Vec<&Self>> {
        let mut es = Vec::new();
        let mut cur = self;
        loop {
            match cur {
                Self::Data(n, fs) if n.as_str() == NIL && fs.is_empty() => return Some(es),
                Self::Data(n, fs) if n.as_str() == CONS && fs.len() == 2 => {
                    es.push(&fs[0]);
                    cur = &fs[1];
                }
                _ => return None,
            }
        }
    }
}

// One pending piece of a rendered value: a field still to render (with whether
// its strings are quoted), or fixed text between and after fields.
enum Piece<'a> {
    Value(&'a Rv, bool),
    Text(&'static str),
}

// Queue `fields` separated by commas and followed by `close`, so they pop in
// source order.
fn queue_fields<'a>(
    pending: &mut Vec<Piece<'a>>,
    fields: impl DoubleEndedIterator<Item = &'a Rv>,
    close: &'static str,
    quote: bool,
) {
    pending.push(Piece::Text(close));
    for (index, field) in fields.rev().enumerate() {
        if index > 0 {
            pending.push(Piece::Text(", "));
        }
        pending.push(Piece::Value(field, quote));
    }
}

/// What a machine knows about the identity of the program it runs.
enum Mobility<'a> {
    /// A host that offers no mobility. Sealing and landing are classified
    /// refusals, not failures: nobody could check the envelope either way.
    Unarmed,
    /// A host that can name this program, once something asks it to.
    Deferred(Identity<'a>),
    /// The answer, derived once. The failure side keeps why, because a host that
    /// armed mobility and then could not name its own program is broken in a way
    /// a program cannot be expected to handle.
    Forced(Result<String, String>),
}

/// A host's ability to name the program it is running.
///
/// Deriving the digest hashes the whole namespace, so this is a thunk: a run
/// that never moves a computation never forces it. Every entry point that
/// executes a program takes one as `Option`, and `None` is a host that offers
/// no mobility at all, where sealing and landing are classified refusals
/// rather than envelopes bound to an identity nobody could check. Spelling it
/// out at every entry keeps one program from succeeding through the CLI and
/// refusing through the library.
pub type Identity<'a> = &'a dyn Fn() -> Result<String, String>;

// Stdout and stdin are host-supplied so the interpreter never picks them itself:
// as the differential oracle and the wasm engine it must capture the transcript,
// while the native CLI streams to a real terminal. `out_sink` receives
// `print`/`println` bytes; `input` feeds `read_int`/`read_line`. The one channel
// that is not host-supplied is stderr: `eprint` writes to the process's own
// stderr, mirroring the native runtime's fd 2 (it is program output, not a
// compiler diagnostic), and is recorded on the tape as an output observation so
// replay reproduces it. The captured `term` transcript is stdout only, so a
// program's stderr never contaminates the oracle's comparison.
pub struct Machine<'a> {
    fns: BTreeMap<Sym, (Rc<[Sym]>, Cmp)>,
    pub out: Vec<Rv>,
    pub term: String,
    rng: u64,
    fn_name: Sym,
    // The definition each open landing interrupted, outermost first.
    landings: Vec<Sym>,
    out_sink: &'a mut dyn io::Write,
    input: &'a mut dyn io::BufRead,
    args: Rc<[String]>,
    // Set by `exit(n)`: evaluation unwinds and the host maps it to a process
    // exit (CLI) or a returned status (REPL/wasm), never a `process::exit` here.
    exit: Option<i32>,
    // Governs capability I/O for record/replay/debug. `Live` is the ordinary
    // path (no behavior change). See [`Tape`].
    tape: Tape,
    // Observations performed so far, and whether the run stopped at a replay
    // budget. `halted` unwinds like `exit`, so replay-to-N stops in constant
    // stack without special-casing every frame.
    observed: usize,
    halted: bool,
    // The provenance event stream, captured at the same observe sites as the tape
    // frames whenever the tape is not `Live` (record or replay). `Some` mirrors
    // "this run is being observed"; a live run leaves it `None` and pays nothing.
    // Record and replay of one trace produce an identical stream by determinism.
    events: Option<Vec<CapEvent>>,
    observations: Option<Vec<Observation>>,
    // Suspension: `step_budget` pauses the loop after that many machine steps (a
    // whole-program checkpoint), `steps` counts them. `None` is the ordinary
    // unbounded run. Steps are pure state transitions, so a given budget stops the
    // machine at a deterministic point, the basis of the `kont` snapshot.
    step_budget: Option<usize>,
    steps: usize,
    // A bounded call also stops once its continuation stack passes this depth.
    frame_budget: Option<usize>,
    // The step ruler: when armed, every observation (capability read or output
    // boundary) is marked with the machine step at which it fired. Diagnostic
    // only: marks are collected in every tape mode, never enter the tape or the
    // provenance stream, and an unarmed run pays nothing (the preview is built
    // lazily). See `prism exec steps` and the suspend cut report.
    ruler: Option<Vec<StepMark>>,
    // The program's execution identity: the digest a mobility envelope sealed
    // here is stamped with, and the one a landing envelope is checked against.
    identity: Mobility<'a>,
    // A named cut predicate (`--at-call` / `--at-op`): when armed, the machine
    // watches the deterministic step stream for the named program point and, on
    // reaching it, records the equivalent step budget plus the def stack and
    // pauses there. Interpreter-only and armed only by the suspend/debug drivers,
    // so tier/backend parity is untouched and the program cannot observe it.
    cut: Option<CutState>,
}

/// One observation on the machine-step clock: the step at which it fired, its
/// canonical operation label, and a short rendering of what it read or wrote.
#[derive(Debug, Clone)]
pub struct StepMark {
    pub step: usize,
    pub op: &'static str,
    pub preview: String,
}

/// A named cut predicate for a suspend: pause at a program point named by a
/// definition or a capability op, instead of by an opaque step count.
///
/// Both are pure functions of the deterministic step stream, so the pause they
/// pick reduces to a single equivalent `--at N` and reproduces the identical
/// snapshot. Diagnostic-only and interpreter-only: the program cannot observe
/// which predicate armed the machine, only whether it ran.
#[derive(Debug, Clone)]
pub enum CutPredicate {
    /// Pause on entering the `nth` (1-based) call to the global definition `def`.
    Call { def: Sym, nth: usize },
    /// Pause just before the `nth` (1-based) performance of the capability op
    /// whose canonical label is `op` (`Console.print`, `FileSystem.read_file`, ...).
    Op { op: &'static str, nth: usize },
}

/// What a fired [`CutPredicate`] recorded: the equivalent `--at N` budget that
/// reproduces the pause, and the call-provenance stack at that point.
#[derive(Debug, Clone)]
pub struct CutOutcome {
    /// The `--at N` budget that pauses at the identical machine state. The named
    /// cut is exactly as reproducible as this step count.
    pub equiv_at: usize,
    /// The def stack at the cut, outermost caller first, the paused definition
    /// last: `[main, ..., f]`.
    pub def_stack: Vec<Sym>,
}

// The armed cut and its progress. `seen` counts matching events; the predicate
// fires when it reaches its `nth`, recording an outcome once and never again.
// Held only when a suspend/debug driver arms it, so an ordinary run pays nothing
// and cannot observe it.
struct CutState {
    pred: CutPredicate,
    seen: usize,
    outcome: Option<CutOutcome>,
}

// The borrowed `dyn Write`/`dyn BufRead` handles are not `Debug`; show only the
// captured transcript state, which is what a dump wants anyway.
impl std::fmt::Debug for Machine<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Machine")
            .field("out", &self.out)
            .field("term", &self.term)
            .field("exit", &self.exit)
            .finish_non_exhaustive()
    }
}

#[derive(Debug)]
pub struct Run {
    pub value: Rv,
    pub out: Vec<Rv>,
    pub term: String,
    // `Some(code)` when the program called `exit(code)`; the host decides what
    // a process exit means in its context.
    pub exit: Option<i32>,
    // Machine transitions the run took, the interpreter's unit of work. A pure
    // function of the program and its input, so two runs of the same source take
    // the same count on every machine, which is what lets a harness compare it
    // against a recorded baseline.
    pub steps: usize,
}

/// What a run of an example shows its reader.
///
/// The `print` transcript if it printed anything, otherwise the value it
/// returned. The doctest expectation
/// blocks and the browser Run button both read this, so a committed `output`
/// block holds exactly what clicking Run on the same example displays.
#[derive(Debug)]
pub enum Observed {
    Printed(String),
    Value(String),
}

impl Run {
    #[must_use]
    pub fn observed(&self) -> Observed {
        if self.term.is_empty() {
            Observed::Value(self.value.show())
        } else {
            Observed::Printed(self.term.clone())
        }
    }
}

// SplitMix64 default seed, shared with the C runtime (`PRISM_RNG_SEED` in
// `runtime/prism_io.c`) so the interpreter and native backends produce
// identical streams from an unseeded `rand`. A free choice of initial state:
// it happens to equal the gamma below but is a distinct quantity, so the
// `rng_constants_match_the_c_runtime` test pins each constant to its own C
// counterpart, never to the other.
const DEFAULT_SEED: u64 = 0x9E37_79B9_7F4A_7C15;

// SplitMix64's Weyl-sequence increment (the "gamma", 2^64 / golden ratio),
// `PRISM_RNG_GAMMA` in the C runtime. A fixed generator parameter that advances
// the internal state on every draw.
const SPLITMIX_GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;

const fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(SPLITMIX_GAMMA);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

impl<'a> Machine<'a> {
    #[must_use]
    pub fn new(
        globals: &BTreeMap<Sym, CoreFn>,
        out_sink: &'a mut dyn io::Write,
        input: &'a mut dyn io::BufRead,
    ) -> Self {
        Self::new_with_args(globals, out_sink, input, Vec::new())
    }

    #[must_use]
    pub fn new_with_args(
        globals: &BTreeMap<Sym, CoreFn>,
        out_sink: &'a mut dyn io::Write,
        input: &'a mut dyn io::BufRead,
        args: Vec<String>,
    ) -> Self {
        Self::new_with_lowerer(globals, out_sink, input, args, lower)
    }

    fn new_lowered_with_args(
        globals: &BTreeMap<Sym, CoreFn>,
        out_sink: &'a mut dyn io::Write,
        input: &'a mut dyn io::BufRead,
        args: Vec<String>,
    ) -> Self {
        Self::new_with_lowerer(globals, out_sink, input, args, lower_runtime)
    }

    fn new_with_lowerer(
        globals: &BTreeMap<Sym, CoreFn>,
        out_sink: &'a mut dyn io::Write,
        input: &'a mut dyn io::BufRead,
        args: Vec<String>,
        lowerer: fn(&Comp) -> Cmp,
    ) -> Self {
        // A machine owns the socket table for as long as it runs. Handing it over
        // here is what keeps handle numbering a property of the program rather
        // than of what ran on this thread before it, and closes anything a run
        // that ended abruptly left open.
        net::reset();
        Self {
            fns: globals
                .iter()
                .map(|(k, f)| (*k, (Rc::from(f.params.as_slice()), lowerer(&f.body))))
                .collect(),
            out: Vec::new(),
            term: String::new(),
            rng: DEFAULT_SEED,
            fn_name: ENTRY_POINT.into(),
            landings: Vec::new(),
            out_sink,
            input,
            args: Rc::from(args),
            exit: None,
            tape: Tape::Live,
            observed: 0,
            halted: false,
            events: None,
            observations: None,
            step_budget: None,
            frame_budget: None,
            steps: 0,
            identity: Mobility::Unarmed,
            ruler: None,
            cut: None,
        }
    }

    /// Arm mobility: from here on the program may seal and land envelopes, each
    /// stamped with the digest `identity` derives.
    pub fn arm_mobility(&mut self, identity: Identity<'a>) {
        self.identity = Mobility::Deferred(identity);
    }

    /// Arm mobility with a digest the host has already derived.
    ///
    /// The suspend/resume drivers compute the bundle eagerly because they stamp
    /// it onto the checkpoint either way; handing it over here means a
    /// continuation that teleports after a cut is bound to the same identity
    /// its checkpoint carries.
    pub fn arm_mobility_forced(&mut self, bundle: String) {
        self.identity = Mobility::Forced(Ok(bundle));
    }

    // The execution identity, derived at most once.
    //
    // `Ok(None)` is an unarmed host, which is a fact about where the program is
    // running and so an ordinary refusal. `Err` is a host that promised an
    // identity and could not produce one, which is a broken host rather than a
    // program-level answer, so the cause travels out as a fault instead of
    // collapsing into the same code. Both outcomes are memoized: a failed
    // derivation is as expensive as a successful one, and retrying it once per
    // sealed envelope would hash the whole namespace again to reach the same
    // answer.
    fn execution_identity(&mut self) -> Result<Option<String>, String> {
        if let Mobility::Deferred(f) = self.identity {
            self.identity = Mobility::Forced(f());
        }
        match &self.identity {
            Mobility::Unarmed => Ok(None),
            Mobility::Forced(Ok(bundle)) => Ok(Some(bundle.clone())),
            Mobility::Forced(Err(cause)) => Err(format!(
                "this host cannot name the program it is running, so no mobility                  envelope can be stamped or checked: {cause}"
            )),
            // `Deferred` was replaced above.
            Mobility::Deferred(_) => unreachable!(),
        }
    }

    /// Arm the step ruler: from here on, every observation is marked with the
    /// machine step at which it fired.
    pub fn arm_ruler(&mut self) {
        self.ruler = Some(Vec::new());
    }

    /// The marks collected since [`arm_ruler`](Self::arm_ruler), in step order.
    pub fn take_ruler(&mut self) -> Vec<StepMark> {
        self.ruler.take().unwrap_or_default()
    }

    /// Machine steps taken so far.
    #[must_use]
    pub const fn steps_taken(&self) -> usize {
        self.steps
    }

    // Mark one observation on the step ruler, when armed. The preview closure
    // only runs on an armed machine, so ordinary runs pay nothing for it.
    fn mark(&mut self, op: &'static str, preview: impl FnOnce() -> String) {
        if let Some(marks) = &mut self.ruler {
            marks.push(StepMark {
                step: self.steps,
                op,
                preview: preview(),
            });
        }
    }

    /// Arm a named cut predicate: the machine watches the step stream for the
    /// named program point and records where it lands. Interpreter-only.
    pub fn arm_cut(&mut self, pred: CutPredicate) {
        self.cut = Some(CutState {
            pred,
            seen: 0,
            outcome: None,
        });
    }

    /// The outcome of an armed cut, if its predicate fired. `None` when nothing
    /// was armed or the program ended before the k-th event.
    pub fn take_cut_outcome(&mut self) -> Option<CutOutcome> {
        self.cut.take().and_then(|cut| cut.outcome)
    }

    // The call-provenance stack at this instant: the caller chain the live
    // `Restore` frames record, outermost first, then the definition currently
    // executing. Read off the frame stack the machine already keeps, so it costs
    // nothing per call and materializes only at a cut; tail calls (whose frames
    // collapse) and resumed continuations (whose frames are back on the stack)
    // are handled for free, because the frames are the ground truth.
    fn def_stack(&self, stack: &[Frame]) -> Vec<Sym> {
        let mut defs: Vec<Sym> = stack
            .iter()
            .filter_map(|frame| match frame {
                Frame::Restore(name) => Some(*name),
                _ => None,
            })
            .collect();
        defs.push(self.fn_name);
        defs
    }

    // Record entry to global definition `name`'s body for an armed `--at-call`
    // cut. On the k-th matching entry it captures the def stack and the
    // equivalent `--at N` budget (the current step count: pausing after this
    // call transition lands on the same state `--at N` would), then arms that
    // budget so the ordinary suspend path performs the pause identically.
    fn note_call_entry(&mut self, name: Sym, stack: &[Frame]) {
        // Only an unfired call cut for this definition acts; anything else returns
        // on the match alone.
        let Some(CutState {
            pred: CutPredicate::Call { def, nth },
            outcome: None,
            ..
        }) = &self.cut
        else {
            return;
        };
        if *def != name {
            return;
        }
        let nth = *nth;
        let cut = self.cut.as_mut().expect("cut is armed");
        cut.seen += 1;
        if cut.seen < nth {
            return;
        }
        let equiv_at = self.steps;
        let def_stack = self.def_stack(stack);
        self.cut.as_mut().expect("cut is armed").outcome = Some(CutOutcome {
            equiv_at,
            def_stack,
        });
        self.step_budget = Some(equiv_at);
    }

    // Test an armed `--at-op` cut against the transition the machine is about to
    // take. On the k-th performance of the named op it captures the def stack and
    // the equivalent `--at N` budget (the current step count, before the op runs),
    // and returns `true` so the loop pauses here, before the op's effect. Pausing
    // at this same point via `--at N` yields the identical snapshot.
    fn note_op_before(&mut self, state: &State, stack: &[Frame]) -> bool {
        // Only an unfired op cut inspects transitions; a call cut or a spent cut
        // pays only this match, never the label lookup.
        let Some(CutState {
            pred: CutPredicate::Op { op, nth },
            outcome: None,
            ..
        }) = &self.cut
        else {
            return false;
        };
        let (target, nth) = (*op, *nth);
        let State::Eval(node, _) = state else {
            return false;
        };
        if op_label_of(node) != Some(target) {
            return false;
        }
        let cut = self.cut.as_mut().expect("cut is armed");
        cut.seen += 1;
        if cut.seen < nth {
            return false;
        }
        let equiv_at = self.steps;
        let def_stack = self.def_stack(stack);
        self.cut.as_mut().expect("cut is armed").outcome = Some(CutOutcome {
            equiv_at,
            def_stack,
        });
        true
    }

    /// Governs this machine's capability I/O for record/replay/debug.
    ///
    /// Record and replay also arm the provenance event stream, so a recorded run
    /// and a replay of its trace carry the identical observation events.
    pub fn set_tape(&mut self, tape: Tape) {
        self.events = match tape {
            Tape::Live => None,
            Tape::Record(_) | Tape::Replay { .. } | Tape::Durable { .. } => Some(Vec::new()),
        };
        self.observations = match tape {
            Tape::Live => None,
            Tape::Record(_) | Tape::Replay { .. } | Tape::Durable { .. } => Some(Vec::new()),
        };
        self.tape = tape;
    }

    // Append one capability observation to the provenance stream, when armed. The
    // op label and arguments are known at the call site; the result is the value
    // the observation produced (a real read under record, a served frame under
    // replay), so the same event is recorded either way.
    fn record_event(&mut self, op: CapOp, args: Vec<EventValue>, result: &Rv) {
        if let Some(events) = &mut self.events {
            let event = CapEvent {
                op,
                args,
                result: event_value_of_rv(result),
            };
            events.push(event.clone());
            if let Some(observations) = &mut self.observations {
                observations.push(Observation::Capability(event));
            }
        }
    }

    // Keep the original provenance shape for writes. The recorded digest
    // includes the old prefix on append, which replay must never read back.
    fn write_observation(&mut self, op: CapOp, mut args: Vec<EventValue>, digest: Option<String>) {
        let result = if args.len() > 1 {
            args.pop().unwrap_or(EventValue::Unit)
        } else {
            EventValue::Unit
        };
        let event = CapEvent { op, args, result };
        if let Some(events) = &mut self.events {
            events.push(event.clone());
        }
        if let Some(observations) = &mut self.observations {
            observations.push(
                match (event.args.first().and_then(EventValue::as_str), digest) {
                    (Some(path), Some(digest)) => Observation::FileCommit {
                        path: path.to_owned(),
                        digest,
                    },
                    _ => Observation::Capability(event),
                },
            );
        }
    }

    // A replay consumes the complete operation before control can reach the
    // socket table. Only the live and recording paths can invoke the host.
    fn observe_net(&mut self, name: Builtin, op: CapOp, vals: &[Rv]) -> Result<Rv, String> {
        if matches!(self.tape, Tape::Durable { .. }) {
            return Err(format!(
                "{}: durable execution cannot reopen a peer",
                op.label()
            ));
        }
        if self.budget_hit() {
            self.halted = true;
            return Ok(Rv::Unit);
        }
        let value = if matches!(self.tape, Tape::Replay { .. }) {
            let (index, frame) = self.next_frame()?;
            net::replay(op, vals, frame).map_err(|why| {
                format!(
                    "replay: trace does not match program at event {index} ({}): {why}",
                    op.label()
                )
            })?
        } else {
            str_builtin(name, vals, &self.args)?
        };
        if self.events.is_some() || matches!(self.tape, Tape::Record(_)) {
            let (ok, result) = net_outcome(&value);
            let mut args = event_args(vals);
            args.push(EventValue::Bool(ok));
            let event = CapEvent { op, args, result };
            if let Tape::Record(frames) = &mut self.tape {
                frames.push(net::frame(&event)?);
            }
            if let Some(events) = &mut self.events {
                events.push(event);
            }
        }
        if !matches!(self.tape, Tape::Live) {
            self.observed += 1;
        }
        self.mark(op.label(), || value.show());
        Ok(value)
    }

    fn record_output(&mut self, op: CapOp, text: String) {
        if let Some(observations) = &mut self.observations {
            observations.push(match op {
                OP_CONSOLE_EPRINT => Observation::Stderr(text.into_bytes()),
                OP_CONSOLE_PRINT | OP_CONSOLE_NEWLINE => Observation::Stdout(text.into_bytes()),
                _ => unreachable!("only console output operations record output"),
            });
        }
    }

    // True when a replay/durable budget is set and already reached, so the next
    // observation must halt the run instead of being performed. Under `Durable`
    // this is the deterministic mid-run crash: the run stops with exactly the
    // observations committed so far durably on disk.
    const fn budget_hit(&self) -> bool {
        match &self.tape {
            Tape::Replay {
                budget: Some(b), ..
            }
            | Tape::Durable {
                budget: Some(b), ..
            } => self.observed >= *b,
            _ => false,
        }
    }

    // Serve the next already-committed frame of a durable run, advancing the
    // cursor, or `None` once the committed prefix is exhausted (the point the run
    // goes live and starts appending). Returns the frame's zero-based index so a
    // mismatch can name the failing event, exactly like `next_frame`.
    fn durable_next_committed(&mut self) -> Option<(usize, Obs)> {
        if let Tape::Durable { frames, cursor, .. } = &mut self.tape {
            if *cursor < frames.len() {
                let index = *cursor;
                let frame = frames[index].clone();
                *cursor += 1;
                return Some((index, frame));
            }
        }
        None
    }

    // Commit one observation to the durable log, the sole persistence point of a
    // live durable step. The append flushes the frame and advances the log's
    // committed extent atomically, so a crash after it recovers the frame and one
    // before it does not.
    fn durable_commit(&mut self, obs: &Obs) -> Result<(), String> {
        if let Tape::Durable { log, .. } = &mut self.tape {
            log.append(obs)
                .map_err(|e| format!("durable log append failed: {e}"))?;
        }
        Ok(())
    }

    // Consume the next recorded frame under `Replay`, advancing the cursor. The
    // returned index is that frame's zero-based position in the trace, so a
    // mismatch downstream can name the failing event. A spent trace is a mismatch:
    // the program asked for more than was recorded.
    fn next_frame(&mut self) -> Result<(usize, Obs), String> {
        match &mut self.tape {
            Tape::Replay { frames, cursor, .. } => {
                let index = *cursor;
                let f = frames.get(index).cloned().ok_or_else(|| {
                    format!(
                        "replay: trace exhausted before the program finished \
                         (needed event {index}, trace has {})",
                        frames.len()
                    )
                })?;
                *cursor += 1;
                Ok((index, f))
            }
            _ => Err("next_frame off a non-replay tape".into()),
        }
    }

    // Perform one capability read of the given kind. Under `Live` the real read
    // runs. Under `Record` it runs and its result is logged. Under `Replay` the
    // recorded value is served and the real read is skipped. Reaching a replay
    // budget sets `halted` and returns a placeholder the unwinding discards.
    fn observe(
        &mut self,
        op: CapOp,
        args: Vec<EventValue>,
        kind: ObsKind,
        real: impl FnOnce(&mut Self) -> Result<Rv, String>,
    ) -> Result<Rv, String> {
        if matches!(self.tape, Tape::Live) {
            let v = real(self)?;
            self.mark(op.label(), || v.show());
            return Ok(v);
        }
        if self.budget_hit() {
            self.halted = true;
            return Ok(Rv::Unit);
        }
        let key = tape::request_key(op, &args);
        let committed = if matches!(self.tape, Tape::Replay { .. }) {
            Some(self.next_frame()?)
        } else {
            self.durable_next_committed()
        };
        let (v, digest) = if let Some((index, frame)) = committed {
            let result = tape::answer(index, op, &key, &frame)?;
            let (result, digest) = tape::unpack_write(op, result)?;
            let v = rv_of_obs(kind, &result).map_err(|e| e.explain(index, op.label(), &result))?;
            (v, digest)
        } else {
            let v = real(self)?;
            let result = obs_of_rv(kind, &v)?;
            let (result, digest) = tape::pack_write(op, &args, result)?;
            let frame = tape::bind_request(&key, &result);
            self.durable_commit(&frame)?;
            if let Tape::Record(frames) = &mut self.tape {
                frames.push(frame);
            }
            (v, digest)
        };
        if matches!(
            op,
            OP_FS_WRITE_FILE | OP_FS_WRITE_BYTES | OP_FS_APPEND_FILE | OP_FS_REMOVE_FILE
        ) {
            self.write_observation(op, args, digest);
        } else {
            self.record_event(op, args, &v);
        }
        self.observed += 1;
        self.mark(op.label(), || v.show());
        Ok(v)
    }

    // Run one child process through the tape. A pipeline is the same exchange
    // with every stage in one frame.
    fn observe_proc(&mut self, req: &[u8], pipeline: bool) -> Result<Rv, String> {
        let exchange = if pipeline {
            HostExchange {
                op: OP_PROC_COLLECT_PIPELINE,
                subject: proc::program_of(req, true),
                durable: DURABLE_NO_CHILD,
                run: proc::collect_pipeline,
            }
        } else {
            HostExchange {
                op: OP_PROC_COLLECT,
                subject: proc::program_of(req, false),
                durable: DURABLE_NO_CHILD,
                run: proc::collect,
            }
        };
        self.observe_exchange(req, exchange)
    }

    // Perform one filesystem operation through the tape, on the same terms as a
    // child process.
    fn observe_fs(&mut self, req: &[u8]) -> Result<Rv, String> {
        let exchange = HostExchange {
            op: OP_FS_CALL,
            subject: fs::subject_of(req),
            durable: DURABLE_NO_FILESYSTEM,
            run: fs::call,
        };
        self.observe_exchange(req, exchange)
    }

    // One encoded request answered by the host in one step. The frame is the
    // request's digest followed by the response, so a replay serves a recorded
    // outcome only to the request that produced it and fails loudly on any
    // other. A durable run refuses: resuming one would re-serve an outcome
    // without redoing an effect on the world that was never part of the trace.
    fn observe_exchange(&mut self, req: &[u8], exchange: HostExchange) -> Result<Rv, String> {
        let HostExchange {
            op,
            subject,
            durable,
            run,
        } = exchange;
        if matches!(self.tape, Tape::Durable { .. }) {
            return Err(format!("{}: {durable}", op.label()));
        }
        let digest = *blake3::hash(req).as_bytes();
        let args = vec![EventValue::Str(subject), EventValue::Bytes(digest.to_vec())];
        let request = req.to_vec();
        let framed = self.observe(op, args, ObsKind::Bytes, move |_| {
            let mut frame = digest.to_vec();
            frame.extend(run(&request));
            Ok(Rv::Buf(Rc::new(frame)))
        })?;
        match framed {
            Rv::Buf(b) if b.get(..digest.len()) == Some(&digest[..]) => {
                Ok(Rv::Buf(Rc::new(b[digest.len()..].to_vec())))
            }
            Rv::Buf(_) => Err(tape::command_mismatch(self.observed.saturating_sub(1))),
            halted => Ok(halted),
        }
    }

    // Perform one output observation. Under `Replay` the recorded `Out` boundary
    // is consumed and the output re-performed live (reproducing the transcript);
    // under `Record` the output fires and an `Out` boundary is logged. `op` and
    // `preview` label the boundary on the step ruler when it is armed.
    fn observe_out(
        &mut self,
        op: CapOp,
        preview: impl FnOnce() -> String,
        emit: impl FnOnce(&mut Self) -> Result<(), String>,
    ) -> Result<(), String> {
        if matches!(self.tape, Tape::Live) {
            emit(self)?;
            self.mark(op.label(), preview);
            return Ok(());
        }
        if self.budget_hit() {
            self.halted = true;
            return Ok(());
        }
        let output = preview();
        let key = tape::request_key(op, &[EventValue::Str(output.clone())]);
        let boundary = tape::bind_request(&key, &Obs::Out);
        let replay = matches!(self.tape, Tape::Replay { .. });
        let committed = if replay {
            Some(self.next_frame()?)
        } else {
            self.durable_next_committed()
        };
        if let Some((index, frame)) = committed {
            if frame != boundary {
                return Err(format!("replay: trace does not match program at event {index}: expected an output for {}", op.label()));
            }
            if replay {
                emit(self)?;
            }
        } else {
            self.durable_commit(&boundary)?;
            emit(self)?;
            if let Tape::Record(frames) = &mut self.tape {
                frames.push(boundary);
            }
        }
        self.record_output(op, output.clone());
        self.observed += 1;
        self.mark(op.label(), || output);
        Ok(())
    }

    // Host entry adapter for a checked function with an existing value environment.
    // Share the suspension clock without encoding or publishing a checkpoint.
    pub(crate) fn bounded_call(
        &mut self,
        function: &CoreFn,
        env: EnvMap,
        budget: usize,
    ) -> Result<Result<Rv, Vec<Sym>>, String> {
        self.fn_name = function.name;
        self.step_budget = Some(budget);
        match self.run_loop(Vec::new(), State::Eval(lower(&function.body), Rc::new(env)))? {
            Outcome::Done(value) => Ok(Ok(value)),
            Outcome::Suspended { stack, .. } => Ok(Err(self.def_stack(&stack))),
        }
    }

    /// # Errors
    /// Fails with a runtime error message.
    pub fn eval(&mut self, c: &Comp) -> Result<Rv, String> {
        self.comp(&Env::default(), c)
    }

    /// # Errors
    /// Fails with a runtime error message.
    pub fn comp(&mut self, env: &Env, c: &Comp) -> Result<Rv, String> {
        self.exec(lower(c), env.clone())
    }

    fn comp_lowered(&mut self, env: &Env, c: &Comp) -> Result<Rv, String> {
        self.exec(lower_runtime(c), env.clone())
    }

    fn exec(&mut self, root: Cmp, env: Env) -> Result<Rv, String> {
        match self.run_loop(Vec::new(), State::Eval(root, env))? {
            Outcome::Done(v) => Ok(v),
            // A bare `exec` never sets a step budget, so it cannot suspend; the
            // suspend/resume drivers use `run_loop` directly.
            Outcome::Suspended { .. } => Err("evaluation suspended without a resume driver".into()),
        }
    }

    // The machine loop, started from an arbitrary pending state so a resumed
    // continuation picks up exactly where a suspend left off. It ends either with a
    // final value or, if a step budget is set and reached, paused with its whole
    // live state handed back for snapshotting.
    fn run_loop(&mut self, stack: Vec<Frame>, state: State) -> Result<Outcome, String> {
        let open = self.landings.len();
        let outcome = self.drive(stack, state);
        let Some(&host) = self.landings.get(open) else {
            return outcome;
        };
        // The run ended inside a landed continuation: a fault, an `exit`, or a
        // pause. The landing host's own continuation resumes under its own name,
        // an exit answers what the landing would have, and a pause is refused
        // because a landed suffix is not a resumable snapshot.
        self.fn_name = host;
        self.landings.truncate(open);
        match outcome? {
            Outcome::Done(_) => Ok(Outcome::Done(mobility::landed())),
            Outcome::Suspended { .. } => Err("landed continuation paused unexpectedly".into()),
        }
    }

    fn drive(&mut self, mut stack: Vec<Frame>, mut state: State) -> Result<Outcome, String> {
        loop {
            // `exit` short-circuits the whole program: stop unwinding and hand
            // the last value back so the host can act on `self.exit`. A replay
            // budget halt unwinds the same way (replay-to-N stops here).
            if self.exit.is_some() || self.halted {
                if let State::Ret(v) = state {
                    return Ok(Outcome::Done(v));
                }
            }
            // An `--at-op` cut pauses before the transition that would perform the
            // named op, so the effect has not yet run and the snapshot matches the
            // equivalent `--at N`. Checked before the budget so the two paths pause
            // at the identical loop position.
            if self.cut.is_some() && self.note_op_before(&state, &stack) {
                return Ok(Outcome::Suspended { stack, state });
            }
            // A step budget pauses the machine with its state intact. Checked before
            // the transition so the resumed run re-performs exactly the step the
            // suspend stopped short of, never skipping or repeating one.
            if let Some(budget) = self.step_budget {
                let deep = self.frame_budget.is_some_and(|frames| stack.len() > frames);
                if self.steps >= budget || deep {
                    return Ok(Outcome::Suspended { stack, state });
                }
            }
            self.steps += 1;
            state = match state {
                State::Eval(c, env) => self.step(&mut stack, &c, env)?,
                State::Ret(v) => match stack.pop() {
                    None => return Ok(Outcome::Done(v)),
                    Some(frame) => self.cont(&mut stack, frame, v)?,
                },
            };
        }
    }

    fn step(&mut self, stack: &mut Vec<Frame>, c: &Node, env: Env) -> Result<State, String> {
        Ok(match c {
            Node::Return(a) => State::Ret(atom(&env, a)?),
            Node::Bind(m, x, n) => {
                stack.push(Frame::Bind(*x, Rc::clone(n), env.clone()));
                State::Eval(Rc::clone(m), env)
            }
            Node::Force(a) => match atom(&env, a)? {
                Rv::Thunk(c, e) => State::Eval(c, e),
                other => State::Ret(other),
            },
            Node::Lam(ps, body) => State::Ret(Rv::Closure(Rc::clone(ps), Rc::clone(body), env)),
            Node::App(m, args) => {
                stack.push(Frame::Args(Rc::clone(args), env.clone()));
                State::Eval(Rc::clone(m), env)
            }
            Node::If(a, t, e) => match atom(&env, a)? {
                Rv::Bool(true) => State::Eval(Rc::clone(t), env),
                Rv::Bool(false) => State::Eval(Rc::clone(e), env),
                _ => return Err("if on non-boolean".into()),
            },
            Node::Prim(op, a, b) => State::Ret(prim(*op, &atom(&env, a)?, &atom(&env, b)?)?),
            Node::Call(name, args) => {
                let (params, body) = self
                    .fns
                    .get(name)
                    .ok_or_else(|| format!("unknown function {name}"))?;
                let avs = atoms(&env, args)?;
                if avs.len() < params.len() {
                    let mut cenv = BTreeMap::new();
                    for (p, a) in params.iter().zip(&avs) {
                        cenv.insert(*p, a.clone());
                    }
                    State::Ret(Rv::Closure(
                        Rc::from(&params[avs.len()..]),
                        Rc::clone(body),
                        Rc::new(cenv.into()),
                    ))
                } else {
                    // ANF saturates every call, so over-application is a lowering
                    // bug. Trap rather than let `zip` silently drop the extra args:
                    // as the differential oracle we must diverge from a broken
                    // backend here, not agree with it.
                    if avs.len() > params.len() {
                        return Err(format!(
                            "over-application of `{name}`: {} args for {} params",
                            avs.len(),
                            params.len()
                        ));
                    }
                    let mut e2 = BTreeMap::new();
                    for (p, a) in params.iter().zip(avs) {
                        e2.insert(*p, a);
                    }
                    let body = Rc::clone(body);
                    let prev = mem::replace(&mut self.fn_name, *name);
                    // A Restore already on top means we are in tail position:
                    // collapsing keeps tail calls O(1) space.
                    if !matches!(stack.last(), Some(Frame::Restore(_))) {
                        stack.push(Frame::Restore(prev));
                    }
                    // An armed `--at-call` cut records this body entry (after the
                    // Restore push, so the def stack reads correctly) and arms the
                    // equivalent step budget when it is the k-th entry.
                    if self.cut.is_some() {
                        self.note_call_entry(*name, stack);
                    }
                    State::Eval(body, Rc::new(e2.into()))
                }
            }
            Node::Print(a) => {
                let rv = atom(&env, a)?;
                let s = rv.show();
                self.out.push(rv);
                self.observe_out(
                    OP_CONSOLE_PRINT,
                    || s.clone(),
                    |m| {
                        write!(m.out_sink, "{s}").map_err(|e| format!("print: {e}"))?;
                        m.out_sink.flush().ok();
                        m.term.push_str(&s);
                        Ok(())
                    },
                )?;
                State::Ret(Rv::Unit)
            }
            Node::PrintNl => {
                self.observe_out(
                    OP_CONSOLE_NEWLINE,
                    || "\n".to_string(),
                    |m| {
                        writeln!(m.out_sink).map_err(|e| format!("println: {e}"))?;
                        m.out_sink.flush().ok();
                        m.term.push('\n');
                        Ok(())
                    },
                )?;
                State::Ret(Rv::Unit)
            }
            Node::Rand => {
                State::Ret(self.observe(OP_RANDOM_RAND, Vec::new(), ObsKind::Int, |m| {
                    Ok(Rv::Int((splitmix64(&mut m.rng) >> 2).cast_signed()))
                })?)
            }
            Node::Srand(a) => {
                self.rng = match atom(&env, a)? {
                    Rv::Int(n) => n.cast_unsigned(),
                    _ => return Err("srand: expected Int".into()),
                };
                State::Ret(Rv::Unit)
            }
            Node::ReadInt => {
                State::Ret(
                    self.observe(OP_CONSOLE_READ_INT, Vec::new(), ObsKind::Int, |m| {
                        let mut line = String::new();
                        m.input
                            .read_line(&mut line)
                            .map_err(|e| format!("read_int: {e}"))?;
                        line.trim()
                            .parse::<i64>()
                            .map(Rv::Int)
                            .map_err(|e| format!("read_int: {e}"))
                    })?,
                )
            }
            Node::ReadLine => {
                State::Ret(
                    self.observe(OP_CONSOLE_READ_LINE, Vec::new(), ObsKind::Str, |m| {
                        let mut line = String::new();
                        m.input
                            .read_line(&mut line)
                            .map_err(|e| format!("read_line: {e}"))?;
                        let s = line.strip_suffix('\n').unwrap_or(&line);
                        Ok(Rv::Str(s.strip_suffix('\r').unwrap_or(s).into()))
                    })?,
                )
            }
            Node::Error(a) => {
                return Err(match atom(&env, a)? {
                    Rv::Str(s) => s,
                    Rv::Int(n) => format!("error({n})"),
                    _ => "error(1)".into(),
                })
            }
            Node::Case(a, arms) => {
                let scrut = atom(&env, a)?;
                for (pat, body) in arms {
                    if let Some(binds) = match_pat(pat, &scrut) {
                        if binds.is_empty() {
                            return Ok(State::Eval(Rc::clone(body), env));
                        }
                        let mut env2 = env;
                        Rc::make_mut(&mut env2).extend(binds);
                        return Ok(State::Eval(Rc::clone(body), env2));
                    }
                }
                return Err(format!("no matching pattern in `{}`", self.fn_name));
            }
            Node::FloatBuiltin(name, a) => State::Ret(float_builtin(*name, atom(&env, a)?)?),
            Node::Neg(lane, a) => State::Ret(neg_rv(*lane, &atom(&env, a)?)?),
            Node::StrBuiltin(name, args) => {
                let vals = atoms(&env, args)?;
                // `exit(n)` is a host action, not a value: record the code and
                // let the exec loop unwind rather than killing the process here.
                #[allow(clippy::cast_possible_truncation)]
                if let (Builtin::Exit, [Rv::Int(n)]) = (*name, vals.as_slice()) {
                    self.exit = Some(*n as i32);
                    State::Ret(Rv::Unit)
                } else if let Some((kind, op)) = capability_obs(*name) {
                    // A world read (file/env): route through the tape so it is
                    // recorded or served from a trace like the other capabilities.
                    let nm = *name;
                    let ev_args = event_args(&vals);
                    let v =
                        self.observe(op, ev_args, kind, move |m| str_builtin(nm, &vals, &m.args))?;
                    State::Ret(v)
                } else if let Some(op) = net_obs(*name) {
                    State::Ret(self.observe_net(*name, op, &vals)?)
                } else if let (Builtin::ProcCollect, [Rv::Buf(req)]) = (*name, vals.as_slice()) {
                    State::Ret(self.observe_proc(req, false)?)
                } else if let (Builtin::ProcPipeline, [Rv::Buf(req)]) = (*name, vals.as_slice()) {
                    State::Ret(self.observe_proc(req, true)?)
                } else if let (Builtin::FsCall, [Rv::Buf(req)]) = (*name, vals.as_slice()) {
                    State::Ret(self.observe_fs(req)?)
                } else if let (Builtin::KontEncode, [work]) = (*name, vals.as_slice()) {
                    // The mobility envelope. Both halves need the machine
                    // itself (one to stamp the run's identity onto the bytes,
                    // the other to re-enter the loop on them), which is why
                    // they are here and not among the value-returning builtins.
                    State::Ret(mobility::seal(self, work)?)
                } else if let (Builtin::KontResume, [envelope]) = (*name, vals.as_slice()) {
                    mobility::land(self, stack, envelope)?
                } else if let (Builtin::Eprint, [Rv::Str(s)]) = (*name, vals.as_slice()) {
                    // Program output on stderr, not a compiler diagnostic: it goes
                    // to the process's real fd 2 exactly as the native runtime's
                    // does, and takes an output boundary on the tape so a replay
                    // reproduces it. This is the sole `eprint` write site; the
                    // value-returning builtin path refuses the builtin.
                    let s = s.clone();
                    let preview = s.clone();
                    self.observe_out(
                        OP_CONSOLE_EPRINT,
                        move || preview,
                        move |_| {
                            eprint!("{s}");
                            let _ = std::io::stderr().flush();
                            Ok(())
                        },
                    )?;
                    State::Ret(Rv::Unit)
                } else {
                    State::Ret(str_builtin(*name, &vals, &self.args)?)
                }
            }
            Node::Do(op, args) => {
                let avs = atoms(&env, args)?;
                self.perform(stack, *op, avs)?
            }
            Node::Handle(hi) => {
                if let Some(fin) = &hi.finally_body {
                    stack.push(Frame::Unwind(Rc::clone(fin), env.clone()));
                }
                stack.push(Frame::Handle(Rc::clone(hi), env.clone()));
                State::Eval(Rc::clone(&hi.body), env)
            }
            Node::Mask(ops, body) => {
                stack.push(Frame::Mask(Rc::clone(ops)));
                State::Eval(Rc::clone(body), env)
            }
            // Verification-only semantics for the runtime Core forms. RC and
            // allocation choices are deliberately erased; operand evaluation,
            // local mutation, constructor identity, and deterministic faults
            // remain observable.
            Node::RcNoop(value) => {
                let _ = atom(&env, value)?;
                State::Ret(Rv::Unit)
            }
            Node::WithReuse { token, freed, body } => {
                let _ = atom(&env, freed)?;
                let mut next = env;
                Rc::make_mut(&mut next).insert(*token, Rv::Unit);
                State::Eval(Rc::clone(body), next)
            }
            Node::Reuse(token, value) => {
                env.get(token)
                    .ok_or_else(|| format!("unbound reuse token {token} at runtime"))?;
                match atom(&env, value)? {
                    value @ (Rv::Data(..) | Rv::Tuple(_)) => State::Ret(value),
                    _ => return Err("reuse: non-constructor value".into()),
                }
            }
            Node::InitAt(cell, value) => {
                let _ = atom(&env, cell)?;
                match atom(&env, value)? {
                    value @ (Rv::Data(..) | Rv::Tuple(_)) => State::Ret(value),
                    _ => return Err("init_at: non-constructor value".into()),
                }
            }
            Node::RefNew(value) => State::Ret(Rv::Ref(Rc::new(RefCell::new(atom(&env, value)?)))),
            Node::RefGet(cell) => match atom(&env, cell)? {
                Rv::Ref(cell) => {
                    let value = cell
                        .try_borrow()
                        .map_err(|_| "ref_get: cell is already mutably borrowed")?
                        .clone();
                    State::Ret(value)
                }
                _ => return Err("ref_get: non-reference cell".into()),
            },
            Node::RefSet(cell, value) => match atom(&env, cell)? {
                Rv::Ref(cell) => {
                    let value = atom(&env, value)?;
                    *cell
                        .try_borrow_mut()
                        .map_err(|_| "ref_set: cell is already borrowed")? = value;
                    State::Ret(Rv::Unit)
                }
                _ => return Err("ref_set: non-reference cell".into()),
            },
            Node::Bump(args) => match atoms(&env, args)?.as_slice() {
                [Rv::Int(_)] => State::Ret(Rv::Unit),
                _ => return Err("bump: wrong args in lowered verifier".into()),
            },
            // Region brackets: no regions in the verifier, so enter yields a
            // placeholder token and exit is the identity on the activation's
            // result, both unobservable (the native contract).
            //
            // Modeling regions by value identity is correct and deliberate: the
            // region policy is a resource decision and the interpreter is the
            // value oracle. The consequence is that differential parity against
            // this interpreter is not coverage of any of the following, each of
            // which is a resource property with no value counterpart here, and
            // each of which is therefore checked natively instead, by the region
            // and promotion counters the runtime reports:
            //
            //   - Region allocation. `Bump` yields unit, so no cell exists and
            //     nothing distinguishes a region cell from a heap cell; a silent
            //     fallback to per-cell malloc is invisible on this side.
            //   - Escape promotion. `ArenaExit` is the identity, so nothing is
            //     copied; a result that natively costs one deep copy per
            //     reachable cell costs zero here.
            //   - Sharing across promotion. Identity preserves sharing for free,
            //     so a native walk that expands a shared sub-DAG into a tree,
            //     which is exponential in the sharing depth and still yields the
            //     identical value, produces no divergence to observe.
            //   - Reclamation. Nothing was allocated, so the wholesale teardown
            //     at the activation's return has no counterpart, and neither does
            //     failing to perform it.
            //   - Region identity and nesting. Enter yields one constant token
            //     rather than a distinct region, so nested activations and the
            //     depth at which a cell was allocated are indistinguishable.
            Node::ArenaEnter => State::Ret(Rv::Int(0)),
            Node::ArenaExit(args) => match atoms(&env, args)?.as_slice() {
                [Rv::Int(_), v] => State::Ret(v.clone()),
                _ => return Err("arena_exit: wrong args in lowered verifier".into()),
            },
            // Stack-budget brackets: the verifier's frames are heap cells, so
            // every hop nests and none is ever deferred to the driver. Whether
            // a hop nests or bounces is a resource decision with no value
            // counterpart, checked natively by the runtime's depth trap.
            Node::DriveEnter => State::Ret(Rv::Int(1)),
            Node::DriveLeave(args) => match atoms(&env, args)?.as_slice() {
                [Rv::Int(_), v] => State::Ret(v.clone()),
                _ => return Err("drive_leave: wrong args in lowered verifier".into()),
            },
        })
    }

    fn cont(&mut self, stack: &mut Vec<Frame>, frame: Frame, v: Rv) -> Result<State, String> {
        Ok(match frame {
            Frame::Bind(x, n, mut env) => {
                Rc::make_mut(&mut env).insert(x, v);
                State::Eval(n, env)
            }
            Frame::Restore(name) => {
                self.fn_name = name;
                State::Ret(v)
            }
            Frame::Args(args, env) => {
                let avs = atoms(&env, &args)?;
                match v {
                    Rv::Closure(ps, body, mut cenv) => {
                        let e = Rc::make_mut(&mut cenv);
                        if avs.len() < ps.len() {
                            for (p, a) in ps.iter().zip(&avs) {
                                e.insert(*p, a.clone());
                            }
                            State::Ret(Rv::Closure(Rc::from(&ps[avs.len()..]), body, cenv))
                        } else {
                            // The sibling of the `Node::Call` over-application trap:
                            // saturated application evaluates the body, but ANF never
                            // over-applies, so surplus args are a lowering bug. Trap
                            // rather than let `zip` silently drop them.
                            if avs.len() > ps.len() {
                                return Err(format!(
                                    "over-application of closure: {} args for {} params",
                                    avs.len(),
                                    ps.len()
                                ));
                            }
                            for (p, a) in ps.iter().zip(avs) {
                                e.insert(*p, a);
                            }
                            State::Eval(body, cenv)
                        }
                    }
                    Rv::Resume(frames, armed) => {
                        // resume takes exactly one argument; more is a lowering bug.
                        if avs.len() > 1 {
                            return Err(format!(
                                "resume applied to {} arguments, expected 1",
                                avs.len()
                            ));
                        }
                        let arg = avs
                            .into_iter()
                            .next()
                            .ok_or_else(|| "resume requires an argument".to_string())?;
                        // The continuation is taken: the cleanups its clause
                        // body owed run inside the reinstated segment instead.
                        if let Some(armed) = armed {
                            armed.set(false);
                        }
                        stack.extend(frames.iter().cloned());
                        State::Ret(arg)
                    }
                    _ => return Err(format!("applied a non-function in `{}`", self.fn_name)),
                }
            }
            Frame::Mask(_) => State::Ret(v),
            Frame::Handle(hi, env) => match (&hi.return_var, &hi.return_body) {
                (Some(rv), Some(rb)) => {
                    let mut env2 = env;
                    Rc::make_mut(&mut env2).insert(*rv, v);
                    State::Eval(Rc::clone(rb), env2)
                }
                _ => State::Ret(v),
            },
            Frame::Unwind(fin, env) => {
                stack.push(Frame::Held(v, Vec::new()));
                State::Eval(fin, env)
            }
            Frame::Trigger(armed, owed) => {
                if armed.get() {
                    cleanup_then(stack, v, &owed)
                } else {
                    State::Ret(v)
                }
            }
            Frame::Held(held, rest) => cleanup_then(stack, held, &rest),
            Frame::Landed => {
                if let Some(host) = self.landings.pop() {
                    self.fn_name = host;
                }
                State::Ret(mobility::landed())
            }
        })
    }

    fn perform(&mut self, stack: &mut Vec<Frame>, op: Sym, args: Vec<Rv>) -> Result<State, String> {
        let mut captured = Vec::new();
        // The cleanups owed by the handlers crossed on the way out, innermost
        // first. They stay in the captured segment for the resumed path and go
        // onto one trigger frame for the abandoned one.
        let mut pending: Vec<Cleanup> = Vec::new();
        // Each mask frame for this op's effect crossed on the way out makes
        // the walk skip one more matching handler.
        let mut skip = 0usize;
        while let Some(frame) = stack.pop() {
            match frame {
                // A call boundary crossed while unwinding to the handler belongs
                // to the captured continuation: keep it so a later `resume`
                // restores the caller's `fn_name` (else post-resume diagnostics
                // name the wrong function). `Sym` is `Copy`, so this both updates
                // the live name and records the frame.
                Frame::Restore(name) => {
                    self.fn_name = name;
                    captured.push(Frame::Restore(name));
                }
                // An effect performed with a pending application on the stack:
                // capture the application frame into the continuation so `resume`
                // re-applies the args to the resumed value. ANF keeps application
                // heads value-only so this rarely fires, but dropping the frame
                // would silently resume with the un-applied function.
                Frame::Args(a, e) => captured.push(Frame::Args(a, e)),
                Frame::Mask(ops) => {
                    if ops.contains(&op) {
                        skip += 1;
                    }
                    captured.push(Frame::Mask(ops));
                }
                Frame::Unwind(fin, env) => {
                    pending.push((Rc::clone(&fin), env.clone()));
                    captured.push(Frame::Unwind(fin, env));
                }
                // A clause body still owing cleanups, or a cleanup run already
                // under way, owes them here as well: once this segment is
                // dropped, nothing inside it runs again.
                Frame::Trigger(armed, owed) => {
                    if armed.get() {
                        pending.extend(owed.iter().cloned());
                    }
                    captured.push(Frame::Trigger(armed, owed));
                }
                Frame::Held(held, rest) => {
                    pending.extend(rest.iter().cloned());
                    captured.push(Frame::Held(held, rest));
                }
                Frame::Landed => break,
                Frame::Handle(hi, henv) if hi.ops.contains_key(&op) => {
                    // A masked op skips one matching handler; otherwise this
                    // handler catches it, binding the op args and the captured
                    // continuation as `resume`.
                    if skip > 0 {
                        skip -= 1;
                        captured.push(Frame::Handle(hi, henv));
                    } else {
                        let (params, resume_var, body) = &hi.ops[&op];
                        // The op is performed with exactly its declared arity; a
                        // mismatch is a lowering bug that `zip` would otherwise hide
                        // by dropping surplus args or leaving params unbound.
                        if params.len() != args.len() {
                            return Err(format!(
                                "effect `{op}` performed with {} argument(s), handler binds {}",
                                args.len(),
                                params.len()
                            ));
                        }
                        let body = Rc::clone(body);
                        let mut env2 = henv.clone();
                        captured.push(Frame::Handle(Rc::clone(&hi), henv));
                        captured.reverse();
                        // The clause body runs above a trigger holding the
                        // cleanups it owes; taking the continuation disarms it.
                        // A local read/write returns a state transformer that
                        // always resumes. Its intermediate return does not
                        // abandon the cleanups in the captured segment.
                        let armed = (!pending.is_empty() && !is_var_op(op.as_str()))
                            .then(|| Rc::new(Cell::new(true)));
                        if let Some(armed) = &armed {
                            stack.push(Frame::Trigger(Rc::clone(armed), pending));
                        }
                        let e = Rc::make_mut(&mut env2);
                        for (p, a) in params.iter().zip(args) {
                            e.insert(*p, a);
                        }
                        e.insert(*resume_var, Rv::Resume(Rc::from(captured), armed));
                        return Ok(State::Eval(body, env2));
                    }
                }
                other => captured.push(other),
            }
        }
        Err(format!("unhandled effect `{op}`"))
    }
}

// An atom without fields, evaluated in place, or the head and fields of a
// constructor (named) or tuple (unnamed).
enum Shallow<'a> {
    Done(Rv),
    Fields(Option<Sym>, &'a [Atom]),
}

fn shallow<'a>(env: &Env, a: &'a Atom) -> Result<Shallow<'a>, String> {
    Ok(Shallow::Done(match a {
        Atom::Var(x) => env
            .get(x)
            .cloned()
            .ok_or_else(|| format!("unbound {x} at runtime"))?,
        Atom::Int(n) => Rv::Int(*n),
        Atom::I64(n) => Rv::I64(*n),
        Atom::U64(n) => Rv::U64(*n),
        Atom::Float(f) => Rv::Float(*f),
        Atom::Bool(b) => Rv::Bool(*b),
        Atom::Unit => Rv::Unit,
        Atom::Str(s) => Rv::Str(s.clone()),
        Atom::Thunk(c) => Rv::Thunk(Rc::clone(c), env.clone()),
        Atom::Ctor(name, vs) => return Ok(Shallow::Fields(Some(*name), vs)),
        Atom::Tuple(vs) => return Ok(Shallow::Fields(None, vs)),
    }))
}

fn product(head: Option<Sym>, fields: Vec<Rv>) -> Rv {
    match head {
        Some(name) => Rv::Data(name, fields.into()),
        None => Rv::Tuple(fields.into()),
    }
}

fn atom(env: &Env, a: &Atom) -> Result<Rv, String> {
    Ok(match shallow(env, a)? {
        Shallow::Done(v) => v,
        Shallow::Fields(head, fields) => product(head, atoms(env, fields)?),
    })
}

fn atoms(env: &Env, args: &[Atom]) -> Result<Vec<Rv>, String> {
    let mut out = Vec::with_capacity(args.len());
    for a in args {
        out.push(match shallow(env, a)? {
            Shallow::Done(v) => v,
            Shallow::Fields(head, fields) => nested(env, head, fields)?,
        });
    }
    Ok(out)
}

// One step of building a nested product: evaluate an atom, or assemble the
// last `usize` finished fields under a head.
enum Assemble<'a> {
    Open(&'a Atom),
    Close(Option<Sym>, usize),
}

// A constructor or tuple that is itself a field. Its fields are evaluated left
// to right on a heap stack, so nesting depth never reaches the native stack.
fn nested(env: &Env, head: Option<Sym>, fields: &[Atom]) -> Result<Rv, String> {
    let mut work = vec![Assemble::Close(head, fields.len())];
    work.extend(fields.iter().rev().map(Assemble::Open));
    let mut done = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Assemble::Open(a) => match shallow(env, a)? {
                Shallow::Done(v) => done.push(v),
                Shallow::Fields(head, fields) => {
                    work.push(Assemble::Close(head, fields.len()));
                    work.extend(fields.iter().rev().map(Assemble::Open));
                }
            },
            Assemble::Close(head, arity) => {
                let fields = done.split_off(done.len() - arity);
                done.push(product(head, fields));
            }
        }
    }
    done.pop()
        .ok_or_else(|| "a nested product built no value".to_string())
}

// The owned math surface for the interpreter. On native it FFIs the vendored
// `prism_m_*` C symbols (linked into this binary), the identical implementation
// native codegen calls, so interpreter and native agree bit for bit. On wasm,
// where there is no C to link, it falls back to the pure-Rust `libm` crate, a
// documented ~1 ULP browser-only divergence from native (there is no native
// backend in the browser to diverge from).
// `pub` (doc-hidden) so the conformance gate (`tests/float_math_conformance.rs`)
// can diff this interpreter path against the native runtime bit for bit.
#[doc(hidden)]
#[cfg(not(target_arch = "wasm32"))]
pub mod owned_math {
    // SAFETY (whole module): every `prism_m_*` is a pure `extern "C"` function
    // taking and returning plain `f64`, defined in runtime/prism_libm.c and linked
    // into this binary. The calls touch no memory and cannot fault, so each is
    // sound. This is one of the crate's audited `unsafe` sites (see Cargo.toml
    // `unsafe_code`).
    #![allow(unsafe_code)]
    extern "C" {
        fn prism_m_sin(x: f64) -> f64;
        fn prism_m_cos(x: f64) -> f64;
        fn prism_m_tan(x: f64) -> f64;
        fn prism_m_asin(x: f64) -> f64;
        fn prism_m_acos(x: f64) -> f64;
        fn prism_m_atan(x: f64) -> f64;
        fn prism_m_sinh(x: f64) -> f64;
        fn prism_m_cosh(x: f64) -> f64;
        fn prism_m_tanh(x: f64) -> f64;
        fn prism_m_exp(x: f64) -> f64;
        fn prism_m_exp2(x: f64) -> f64;
        fn prism_m_expm1(x: f64) -> f64;
        fn prism_m_log(x: f64) -> f64;
        fn prism_m_log2(x: f64) -> f64;
        fn prism_m_log10(x: f64) -> f64;
        fn prism_m_log1p(x: f64) -> f64;
        fn prism_m_cbrt(x: f64) -> f64;
        fn prism_m_pow(x: f64, y: f64) -> f64;
        fn prism_m_atan2(y: f64, x: f64) -> f64;
        fn prism_m_hypot(x: f64, y: f64) -> f64;
        fn prism_m_fmod(x: f64, y: f64) -> f64;
    }
    macro_rules! unary {
        ($($name:ident => $ffi:ident),* $(,)?) => {
            $(#[must_use] pub fn $name(x: f64) -> f64 { unsafe { $ffi(x) } })*
        };
    }
    macro_rules! binary {
        ($($name:ident => $ffi:ident),* $(,)?) => {
            $(#[must_use] pub fn $name(x: f64, y: f64) -> f64 { unsafe { $ffi(x, y) } })*
        };
    }
    unary! {
        sin => prism_m_sin, cos => prism_m_cos, tan => prism_m_tan,
        asin => prism_m_asin, acos => prism_m_acos, atan => prism_m_atan,
        sinh => prism_m_sinh, cosh => prism_m_cosh, tanh => prism_m_tanh,
        exp => prism_m_exp, exp2 => prism_m_exp2, expm1 => prism_m_expm1,
        log => prism_m_log, log2 => prism_m_log2, log10 => prism_m_log10,
        log1p => prism_m_log1p, cbrt => prism_m_cbrt,
    }
    binary! {
        pow => prism_m_pow, atan2 => prism_m_atan2,
        hypot => prism_m_hypot, fmod => prism_m_fmod,
    }
}

#[cfg(target_arch = "wasm32")]
mod owned_math {
    pub(super) use libm::{
        acos, asin, atan, atan2, cbrt, cos, cosh, exp, exp2, expm1, fmod, hypot, log, log10, log1p,
        log2, pow, sin, sinh, tan, tanh,
    };
}

// Core patterns are shallow after match compilation: a ctor or tuple test whose
// fields are plain binders, or a catch-all that binds the whole scrutinee.
fn match_pat(p: &CorePat, v: &Rv) -> Option<Vec<(Sym, Rv)>> {
    match (p, v) {
        (CorePat::Wild, _) => Some(vec![]),
        (CorePat::Var(x), _) => Some(vec![(*x, v.clone())]),
        (CorePat::Ctor(name, fields), Rv::Data(dname, vals))
            if name == dname && fields.len() == vals.len() =>
        {
            Some(bind_fields(fields, vals))
        }
        (CorePat::Tuple(fields), Rv::Tuple(vals)) if fields.len() == vals.len() => {
            Some(bind_fields(fields, vals))
        }
        _ => None,
    }
}

// Bind each named field position to its value, ignoring wildcard positions.
fn bind_fields(fields: &[Option<Sym>], vals: &[Rv]) -> Vec<(Sym, Rv)> {
    fields
        .iter()
        .zip(vals.iter())
        .filter_map(|(b, val)| b.map(|s| (s, val.clone())))
        .collect()
}

#[must_use]
pub fn globals(core: &Core) -> BTreeMap<Sym, CoreFn> {
    core.fns.iter().map(|f| (f.name, f.clone())).collect()
}

/// Run `core` capturing all `print` output into the returned [`Run`]'s `term`.
///
/// This is the differential oracle and the wasm path, and it reads input from
/// an empty source. Nothing reaches real stdout or stdin; a program's own
/// `eprint` still goes to the process's stderr, as it does natively, and is
/// recorded on the tape.
///
/// # Errors
/// Fails when `main` is missing or evaluation faults.
pub fn run(core: &Core, identity: Option<Identity<'_>>) -> Result<Run, String> {
    let mut sink: Vec<u8> = Vec::new();
    let mut input = io::Cursor::new(Vec::new());
    run_io(core, &mut sink, &mut input, identity)
}

/// Run `core` with a host-supplied output sink and input source.
///
/// The native CLI passes real stdout/stdin here for live streaming; the oracle
/// passes in-memory buffers. `term` always carries the exact transcript
/// regardless of the sink.
///
/// # Errors
/// Fails when `main` is missing or evaluation faults.
pub fn run_io(
    core: &Core,
    out_sink: &mut dyn io::Write,
    input: &mut dyn io::BufRead,
    identity: Option<Identity<'_>>,
) -> Result<Run, String> {
    run_io_with_args(core, out_sink, input, Vec::new(), identity)
}

/// Like [`run_io`], with explicit host-provided program arguments for
/// `args_count`/`arg`.
///
/// # Errors
/// Fails when `main` is missing or evaluation faults.
pub fn run_io_with_args<'a>(
    core: &Core,
    out_sink: &'a mut dyn io::Write,
    input: &'a mut dyn io::BufRead,
    args: Vec<String>,
    identity: Option<Identity<'a>>,
) -> Result<Run, String> {
    run_io_limited(
        core,
        out_sink,
        input,
        args,
        identity,
        None,
        Sym::new(ENTRY_POINT),
    )
}

/// The limits of one bounded run. A missing frame limit leaves the stack free.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    pub steps: usize,
    pub frames: Option<usize>,
}

/// How a bounded run reports a continuation stack past its frame limit.
pub const STACK_OVERFLOW: &str = "test overflowed its stack";

pub(crate) fn run_io_limited<'a>(
    core: &Core,
    out_sink: &'a mut dyn io::Write,
    input: &'a mut dyn io::BufRead,
    args: Vec<String>,
    identity: Option<Identity<'a>>,
    budget: Option<Budget>,
    entry: Sym,
) -> Result<Run, String> {
    let g = globals(core);
    let main = g.get(&entry).ok_or(NO_MAIN_FUNCTION)?;
    let mut m = Machine::new_with_args(&g, out_sink, input, args);
    if let Some(identity) = identity {
        m.arm_mobility(identity);
    }
    let value = if let Some(Budget { steps, frames }) = budget {
        m.frame_budget = frames;
        let called = m.bounded_call(main, EnvMap::default(), steps)?;
        let spent = m.steps >= steps;
        called.map_err(|_| match frames {
            Some(frames) if !spent => format!("{STACK_OVERFLOW} of {frames} frames"),
            _ => format!("test exhausted its budget of {steps} interpreter steps"),
        })?
    } else {
        m.comp(&Env::default(), &main.body)?
    };
    Ok(Run {
        value,
        out: m.out,
        term: m.term,
        exit: m.exit,
        steps: m.steps,
    })
}

/// The result of a traced run: the transcript plus the observation trace and how
/// far the run got.
#[derive(Debug)]
pub struct TracedRun {
    /// The full `print` transcript, exactly as it reached the sink.
    pub term: String,
    /// `Some(code)` when the program called `exit(code)`.
    pub exit: Option<i32>,
    /// Under `Record`, the observations captured; under `Replay`, the trace
    /// that was served (unchanged), so a debugger can inspect it.
    pub frames: Vec<Obs>,
    /// Observations performed before the run ended (finished or hit a budget).
    pub observed: usize,
    /// Whether the run stopped at a replay budget rather than running to
    /// completion, which is how replay-to-N halts.
    pub halted: bool,
    /// The provenance events captured under record or replay: one per capability
    /// observation, in order. A recording and a replay of its trace produce the
    /// identical sequence.
    pub events: Vec<CapEvent>,
    /// Complete ordered observable behavior captured at the evaluator boundary.
    pub observations: Vec<Observation>,
    /// Runtime fault captured by the observation-only entry point.
    pub fault: Option<String>,
}

/// Run `core` under a [`Tape`], returning the transcript and the observation
/// trace.
///
/// This is the one entry the record/replay/debug drivers share: `Record`
/// captures a trace against the real world, `Replay` reproduces a recorded run
/// (byte-identically, by determinism), and a `Replay` with a budget halts after
/// N observations for reverse-step debugging.
///
/// # Errors
/// Fails when `main` is missing, evaluation faults, or a replayed trace does not
/// match the program.
pub fn run_traced(
    core: &Core,
    out_sink: &mut dyn io::Write,
    input: &mut dyn io::BufRead,
    tape: Tape,
    identity: Option<Identity<'_>>,
) -> Result<TracedRun, String> {
    run_traced_with_args(core, out_sink, input, tape, Vec::new(), identity)
}

/// Like [`run_traced`], with explicit host-provided program arguments.
///
/// # Errors
/// Fails when `main` is missing, evaluation faults, or a replayed trace does not
/// match the program.
pub fn run_traced_with_args<'a>(
    core: &Core,
    out_sink: &'a mut dyn io::Write,
    input: &'a mut dyn io::BufRead,
    tape: Tape,
    args: Vec<String>,
    identity: Option<Identity<'a>>,
) -> Result<TracedRun, String> {
    let g = globals(core);
    let main = g.get(&Sym::new(ENTRY_POINT)).ok_or(NO_MAIN_FUNCTION)?;
    let mut m = Machine::new_with_args(&g, out_sink, input, args);
    if let Some(identity) = identity {
        m.arm_mobility(identity);
    }
    m.set_tape(tape);
    let value = m.comp(&Env::default(), &main.body)?;
    if let Some(observations) = &mut m.observations {
        if let Some(exit) = m.exit {
            observations.push(Observation::Exit(exit));
        } else {
            observations.push(Observation::Return(value.show()));
        }
    }
    let events = m.events.take().unwrap_or_default();
    let observations = m.observations.take().unwrap_or_default();
    // A durable run's authoritative trace is the on-disk log; the in-memory
    // `frames` here is only the committed prefix it replayed, which the driver
    // ignores in favor of reading the committed log back from disk.
    let frames = match m.tape {
        Tape::Record(frames) | Tape::Replay { frames, .. } | Tape::Durable { frames, .. } => frames,
        Tape::Live => Vec::new(),
    };
    Ok(TracedRun {
        term: m.term,
        exit: m.exit,
        frames,
        observed: m.observed,
        halted: m.halted,
        events,
        observations,
        fault: None,
    })
}

/// Run while preserving runtime faults as terminal observations.
///
/// Unlike [`run_traced_with_args`], a language-level runtime fault is returned
/// in the artifact rather than discarded through `Err`; frontend failures remain
/// outside this Core-level entry point.
pub fn run_observed_with_args<'a>(
    core: &Core,
    out_sink: &'a mut dyn io::Write,
    input: &'a mut dyn io::BufRead,
    args: Vec<String>,
    identity: Option<Identity<'a>>,
) -> TracedRun {
    run_observed_mode(core, out_sink, input, args, false, identity)
}

/// Verification-only observation entry for effect-lowered / RC / reuse Core.
///
/// Ordinary source interpretation intentionally rejects runtime-only Core nodes;
/// this explicit seam gives optimizer gates their semantics without changing the
/// source interpreter's accepted IR.
pub(crate) fn run_observed_lowered_with_args(
    core: &Core,
    out_sink: &mut dyn io::Write,
    input: &mut dyn io::BufRead,
    args: Vec<String>,
) -> TracedRun {
    // Lowered Core is a verification seam, never a host that moves computations.
    run_observed_mode(core, out_sink, input, args, true, None)
}

fn run_observed_mode<'a>(
    core: &Core,
    out_sink: &'a mut dyn io::Write,
    input: &'a mut dyn io::BufRead,
    args: Vec<String>,
    lowered: bool,
    identity: Option<Identity<'a>>,
) -> TracedRun {
    let g = globals(core);
    let Some(main) = g.get(&Sym::new(ENTRY_POINT)) else {
        let fault = NO_MAIN_FUNCTION.to_string();
        return TracedRun {
            term: String::new(),
            exit: None,
            frames: Vec::new(),
            observed: 0,
            halted: false,
            events: Vec::new(),
            observations: vec![Observation::Fault(fault.clone())],
            fault: Some(fault),
        };
    };
    let mut m = if lowered {
        Machine::new_lowered_with_args(&g, out_sink, input, args)
    } else {
        Machine::new_with_args(&g, out_sink, input, args)
    };
    if let Some(identity) = identity {
        m.arm_mobility(identity);
    }
    m.set_tape(Tape::Record(Vec::new()));
    let result = if lowered {
        m.comp_lowered(&Env::default(), &main.body)
    } else {
        m.comp(&Env::default(), &main.body)
    };
    let fault = match result {
        Ok(value) => {
            if let Some(observations) = &mut m.observations {
                if let Some(exit) = m.exit {
                    observations.push(Observation::Exit(exit));
                } else {
                    observations.push(Observation::Return(value.show()));
                }
            }
            None
        }
        Err(fault) => {
            if let Some(observations) = &mut m.observations {
                observations.push(Observation::Fault(fault.clone()));
            }
            Some(fault)
        }
    };
    let frames = match m.tape {
        Tape::Record(frames) => frames,
        Tape::Live | Tape::Replay { .. } | Tape::Durable { .. } => {
            unreachable!("observed run records")
        }
    };
    TracedRun {
        term: m.term,
        exit: m.exit,
        frames,
        observed: m.observed,
        halted: m.halted,
        events: m.events.take().unwrap_or_default(),
        observations: m.observations.take().unwrap_or_default(),
        fault,
    }
}

/// The result of a suspendable run: either the program ran to completion, or it
/// paused at the step budget with its whole state captured as a [`kont::Kont`].
#[derive(Debug)]
pub enum Checkpoint {
    /// The program finished before the budget; there was nothing to suspend.
    Done(Run),
    /// The program paused; the continuation is the whole suspended machine. The
    /// prefix output has already streamed to the caller's sink.
    Suspended(kont::Kont),
}

// Snapshot the machine's scalar registers and the loop's live state into a
// `Kont`. The prefix trace rides along when the run was recording, so the snapshot
// is a complete replayable record (a whole suspended program), not only a
// continuation; a live run carries no trace.
fn snapshot(m: Machine<'_>, bundle: String, stack: Vec<Frame>, state: State) -> kont::Kont {
    let state = match state {
        State::Eval(c, env) => kont::KontState::Eval(c, env),
        State::Ret(v) => kont::KontState::Ret(v),
    };
    let trace = match m.tape {
        Tape::Record(frames) | Tape::Replay { frames, .. } | Tape::Durable { frames, .. } => frames,
        Tape::Live => Vec::new(),
    };
    let observations = m.observations.unwrap_or_default();
    kont::Kont {
        bundle,
        // A suspension is wherever the step budget ran out, so nothing has been
        // proved about what it captured. Only a `teleport` seal, whose closure
        // the compiler checked, claims otherwise.
        portable: kont::Portability::Unchecked,
        // Filled in by the encoder, which is the only place that knows what the
        // capture graph serializes to.
        stack,
        state,
        rng: m.rng,
        fn_name: m.fn_name,
        observed: m.observed,
        exit: m.exit,
        trace,
        observations,
    }
}

/// Run `core`, pausing after `budget` machine steps.
///
/// The whole live continuation is captured as a [`kont::Kont`] tagged with
/// `bundle` (the program's code-identity digest, checked when it is later resumed).
/// Output streams to `out_sink` up to the pause exactly as an ordinary run would;
/// a `budget` past the program's length simply runs to completion ([`Checkpoint::Done`]).
///
/// # Errors
/// Fails when `main` is missing or evaluation faults before the budget.
pub fn run_suspending(
    core: &Core,
    bundle: String,
    budget: usize,
    out_sink: &mut dyn io::Write,
    input: &mut dyn io::BufRead,
) -> Result<Checkpoint, String> {
    run_suspending_in(&globals(core), bundle, budget, out_sink, input)
}

/// Like [`run_suspending`] but over an already-built global table.
///
/// Building the table deep-clones every function body, so a caller that runs the
/// same program under many budgets (mapping line boundaries) builds it once and
/// reuses it here rather than paying that clone per budget.
///
/// # Errors
/// Fails when `main` is missing or evaluation faults before the budget.
pub fn run_suspending_in(
    g: &BTreeMap<Sym, CoreFn>,
    bundle: String,
    budget: usize,
    out_sink: &mut dyn io::Write,
    input: &mut dyn io::BufRead,
) -> Result<Checkpoint, String> {
    Ok(run_suspending_inner(g, bundle, budget, out_sink, input, false)?.0)
}

/// Like [`run_suspending_in`] with the step ruler armed.
///
/// Alongside the checkpoint, returns the observations performed before the
/// cut, each marked with the machine step at which it fired, so a suspend can
/// report where on the observation timeline it paused.
///
/// # Errors
/// Fails when `main` is missing or evaluation faults before the budget.
pub fn run_suspending_ruled(
    core: &Core,
    bundle: String,
    budget: usize,
    out_sink: &mut dyn io::Write,
    input: &mut dyn io::BufRead,
) -> Result<(Checkpoint, Vec<StepMark>), String> {
    run_suspending_inner(&globals(core), bundle, budget, out_sink, input, true)
}

fn run_suspending_inner(
    g: &BTreeMap<Sym, CoreFn>,
    bundle: String,
    budget: usize,
    out_sink: &mut dyn io::Write,
    input: &mut dyn io::BufRead,
    ruler: bool,
) -> Result<(Checkpoint, Vec<StepMark>), String> {
    let main = g.get(&Sym::new(ENTRY_POINT)).ok_or(NO_MAIN_FUNCTION)?;
    let root = lower(&main.body);
    let mut m = Machine::new(g, out_sink, input);
    m.arm_mobility_forced(bundle.clone());
    m.set_tape(Tape::Record(Vec::new()));
    if ruler {
        m.arm_ruler();
    }
    m.step_budget = Some(budget);
    match m.run_loop(Vec::new(), State::Eval(root, Env::default()))? {
        Outcome::Done(value) => {
            let marks = m.take_ruler();
            Ok((
                Checkpoint::Done(Run {
                    value,
                    out: m.out,
                    term: m.term,
                    exit: m.exit,
                    steps: m.steps,
                }),
                marks,
            ))
        }
        Outcome::Suspended { stack, state } => {
            let marks = m.take_ruler();
            Ok((
                Checkpoint::Suspended(snapshot(m, bundle, stack, state)),
                marks,
            ))
        }
    }
}

// The canonical capability-op label the machine will perform when it steps this
// node, or `None` for a node that performs no observable capability op. The single
// source of truth for what `--at-op` counts, aligned with the labels the step
// ruler records at the observe sites. Pure: it only inspects the node, never runs
// it, so a cut can recognize an op before its effect fires.
fn op_label_of(node: &Node) -> Option<&'static str> {
    let op = match node {
        Node::Print(_) => OP_CONSOLE_PRINT,
        Node::PrintNl => OP_CONSOLE_NEWLINE,
        Node::ReadInt => OP_CONSOLE_READ_INT,
        Node::ReadLine => OP_CONSOLE_READ_LINE,
        Node::Rand => OP_RANDOM_RAND,
        Node::StrBuiltin(Builtin::Eprint, _) => OP_CONSOLE_EPRINT,
        Node::StrBuiltin(name, _) => match capability_obs(*name) {
            Some((_, op)) => op,
            None => net_obs(*name)?,
        },
        _ => return None,
    };
    Some(op.label())
}

/// Run `core` under a suspend armed with a named cut predicate.
///
/// Runs forward with the step ruler and the cut armed. On the predicate's k-th
/// event the machine pauses at the point named, capturing the whole live
/// continuation as a [`kont::Kont`] and reporting the equivalent `--at N` budget
/// and the def stack. A program that ends before the k-th event runs to
/// completion ([`Checkpoint::Done`]) with no outcome. The cut is a pure function
/// of the deterministic step stream, so the snapshot equals `--at equiv_at`.
///
/// # Errors
/// Fails when `main` is missing or evaluation faults before the cut.
pub fn run_suspending_at_cut(
    core: &Core,
    bundle: String,
    pred: CutPredicate,
    out_sink: &mut dyn io::Write,
    input: &mut dyn io::BufRead,
) -> Result<(Checkpoint, Vec<StepMark>, Option<CutOutcome>), String> {
    let g = globals(core);
    let main = g.get(&Sym::new(ENTRY_POINT)).ok_or(NO_MAIN_FUNCTION)?;
    let root = lower(&main.body);
    let mut m = Machine::new(&g, out_sink, input);
    m.set_tape(Tape::Record(Vec::new()));
    m.arm_ruler();
    m.arm_cut(pred);
    match m.run_loop(Vec::new(), State::Eval(root, Env::default()))? {
        Outcome::Done(value) => {
            let marks = m.take_ruler();
            let outcome = m.take_cut_outcome();
            Ok((
                Checkpoint::Done(Run {
                    value,
                    out: m.out,
                    term: m.term,
                    exit: m.exit,
                    steps: m.steps,
                }),
                marks,
                outcome,
            ))
        }
        Outcome::Suspended { stack, state } => {
            let marks = m.take_ruler();
            let outcome = m.take_cut_outcome();
            Ok((
                Checkpoint::Suspended(snapshot(m, bundle, stack, state)),
                marks,
                outcome,
            ))
        }
    }
}

/// Run the whole program with the step ruler armed.
///
/// A full live run whose every observation is marked with the machine step at
/// which it fired. Returns the run (whose `steps` is the total taken) and the
/// marks in step order.
///
/// # Errors
/// Fails when `main` is missing or evaluation faults.
pub fn run_ruler(
    core: &Core,
    out_sink: &mut dyn io::Write,
    input: &mut dyn io::BufRead,
) -> Result<(Run, Vec<StepMark>), String> {
    let g = globals(core);
    let main = g.get(&Sym::new(ENTRY_POINT)).ok_or(NO_MAIN_FUNCTION)?;
    let mut m = Machine::new(&g, out_sink, input);
    m.arm_ruler();
    let value = m.comp(&Env::default(), &main.body)?;
    let marks = m.take_ruler();
    Ok((
        Run {
            value,
            out: m.out,
            term: m.term,
            exit: m.exit,
            steps: m.steps,
        },
        marks,
    ))
}

/// Resume a decoded [`kont::Kont`] against `core` and run it to completion.
///
/// The caller must have verified `kont.bundle` matches `core`'s code identity
/// before calling: resume trusts that the continuation's by-name code references
/// resolve in this program's function table. Output streams to `out_sink` from the
/// resume point on, so a suspend-run's prefix output followed by this suffix output
/// reproduces an uninterrupted run byte for byte.
///
/// # Errors
/// Fails if evaluation faults after the resume point.
pub fn resume_kont(
    core: &Core,
    kont: kont::Kont,
    out_sink: &mut dyn io::Write,
    input: &mut dyn io::BufRead,
) -> Result<Run, String> {
    let g = globals(core);
    let mut m = Machine::new(&g, out_sink, input);
    // The caller has already checked this digest against the program, so the
    // resumed continuation may itself move a computation under the same identity.
    m.arm_mobility_forced(kont.bundle.clone());
    m.set_tape(Tape::Record(kont.trace.clone()));
    m.observations = Some(kont.observations.clone());
    // Restore the registers the loop threads across the cut so the resumed run
    // continues the same random stream and observation count.
    m.rng = kont.rng;
    m.fn_name = kont.fn_name;
    m.observed = kont.observed;
    m.exit = kont.exit;
    let state = match kont.state {
        kont::KontState::Eval(c, env) => State::Eval(c, env),
        kont::KontState::Ret(v) => State::Ret(v),
    };
    match m.run_loop(kont.stack, state)? {
        Outcome::Done(value) => Ok(Run {
            value,
            out: m.out,
            term: m.term,
            exit: m.exit,
            steps: m.steps,
        }),
        // No step budget is set on a resume, so the loop cannot pause again.
        Outcome::Suspended { .. } => Err("resumed continuation paused unexpectedly".into()),
    }
}

/// Resume while retaining the snapshot's observation prefix and capturing a
/// terminal return, exit, or fault in one complete trace.
pub fn resume_kont_observed(
    core: &Core,
    kont: kont::Kont,
    out_sink: &mut dyn io::Write,
    input: &mut dyn io::BufRead,
) -> TracedRun {
    let g = globals(core);
    let mut m = Machine::new(&g, out_sink, input);
    m.arm_mobility_forced(kont.bundle.clone());
    m.set_tape(Tape::Record(kont.trace.clone()));
    m.observations = Some(kont.observations.clone());
    m.rng = kont.rng;
    m.fn_name = kont.fn_name;
    m.observed = kont.observed;
    m.exit = kont.exit;
    let state = match kont.state {
        kont::KontState::Eval(c, env) => State::Eval(c, env),
        kont::KontState::Ret(v) => State::Ret(v),
    };
    let result = m.run_loop(kont.stack, state);
    let fault = match result {
        Ok(Outcome::Done(value)) => {
            if let Some(observations) = &mut m.observations {
                if let Some(exit) = m.exit {
                    observations.push(Observation::Exit(exit));
                } else {
                    observations.push(Observation::Return(value.show()));
                }
            }
            None
        }
        Ok(Outcome::Suspended { .. }) => {
            let fault = "resumed continuation paused unexpectedly".to_string();
            if let Some(observations) = &mut m.observations {
                observations.push(Observation::Fault(fault.clone()));
            }
            Some(fault)
        }
        Err(fault) => {
            if let Some(observations) = &mut m.observations {
                observations.push(Observation::Fault(fault.clone()));
            }
            Some(fault)
        }
    };
    let frames = match m.tape {
        Tape::Record(frames) => frames,
        Tape::Live | Tape::Replay { .. } | Tape::Durable { .. } => {
            unreachable!("observed resume records")
        }
    };
    let observations = m.observations.take().unwrap_or_default();
    let term = observations
        .iter()
        .filter_map(|observation| match observation {
            Observation::Stdout(bytes) => Some(String::from_utf8_lossy(bytes)),
            _ => None,
        })
        .collect::<String>();
    TracedRun {
        term,
        exit: m.exit,
        frames,
        observed: m.observed,
        halted: m.halted,
        events: m.events.take().unwrap_or_default(),
        observations,
        fault,
    }
}

#[cfg(test)]
mod tests {
    use std::fmt::Write as _;
    use std::str::FromStr;

    use num_bigint::BigInt;

    use crate::core::{Comp, Core, CoreFn, Value};
    use crate::lineage::provenance::{EventValue, Observation, OP_PROCESS_SYSTEM};
    use crate::stack_gate;

    use super::builtin::big_of_str;
    use super::tape::{bind_request, request_key};
    use super::OP_CONSOLE_EPRINT;
    use super::{
        fmt_g, run_observed_lowered_with_args, run_observed_with_args, run_traced,
        runtime_oracle::rt_oracle, splitmix64, Builtin, Obs, Rv, Sym, Tape, TracedRun,
        DEFAULT_SEED, SPLITMIX_GAMMA,
    };

    // A value nested far past what a small native stack holds still prints.
    #[test]
    fn deep_values_render_on_the_heap() {
        stack_gate::run(|| {
            let mut v = Rv::Int(7);
            for _ in 0..stack_gate::DEPTH {
                v = Rv::Tuple(vec![v, Rv::Unit].into());
            }
            let text = v.show();
            assert_eq!(text.matches('7').count(), 1);
            assert_eq!(text.matches("()").count(), stack_gate::DEPTH);
        });
    }

    // Both halves of the generator are re-declared in the C runtime; a drift in
    // either constant would silently fork the interpreter and native streams.
    #[test]
    fn rng_constants_match_the_c_runtime() {
        let c = include_str!("../../runtime/prism_io.c");
        for (name, value) in [
            ("PRISM_RNG_SEED", DEFAULT_SEED),
            ("PRISM_RNG_GAMMA", SPLITMIX_GAMMA),
        ] {
            let line = format!("#define {name} 0x{value:X}UL");
            assert!(c.contains(&line), "runtime/prism_io.c must pin `{line}`");
        }
    }

    // `fmt_g` renders the shortest decimal that round-trips back to the same
    // double: full precision, no truncation, scientific only outside [-4, 16).
    // Reference values match Python `repr`. The C runtime and Lean oracle must
    // agree byte for byte (proven against C by `prism_show_float_matches_fmt_g`).
    #[test]
    fn fmt_g_is_shortest_round_trip() {
        let cases: &[(f64, &str)] = &[
            (0.0, "0"),
            (-0.0, "-0"),
            (1.0, "1"),
            (-1.0, "-1"),
            (0.1, "0.1"),
            (0.5, "0.5"),
            (1.5, "1.5"),
            (0.1 + 0.2, "0.30000000000000004"),
            (1.0 / 3.0, "0.3333333333333333"),
            (10.0 / 3.0, "3.3333333333333335"),
            (std::f64::consts::PI, "3.141592653589793"),
            (12.34, "12.34"),
            (100.0, "100"),
            (1_000_000.0, "1000000"),
            (0.0001, "0.0001"),
            (0.00001, "1e-05"),
            (1e15, "1000000000000000"),
            (1e16, "1e+16"),
            (1e100, "1e+100"),
            (1e-100, "1e-100"),
            (1.234_567_89e-5, "1.23456789e-05"),
        ];
        for &(d, want) in cases {
            assert_eq!(fmt_g(d), want, "fmt_g({d})");
            assert_eq!(fmt_g(d).parse::<f64>(), Ok(d), "round-trip fmt_g({d})");
        }
        assert_eq!(fmt_g(f64::NAN), "nan");
        assert_eq!(fmt_g(f64::INFINITY), "inf");
        assert_eq!(fmt_g(f64::NEG_INFINITY), "-inf");
    }

    fn main_core(body: Comp) -> Core {
        Core {
            fns: vec![CoreFn {
                name: Sym::new(crate::names::ENTRY_POINT),
                params: Vec::new(),
                body,
                dict_arity: 0,
            }],
        }
    }

    fn observe_lowered(body: Comp) -> TracedRun {
        let mut output = Vec::new();
        let mut input = std::io::Cursor::new(Vec::new());
        run_observed_lowered_with_args(&main_core(body), &mut output, &mut input, Vec::new())
    }

    #[test]
    fn lowered_runtime_drive_brackets_grant_and_pass_the_hop_through() {
        let unit = Sym::new("unit");
        let hop = Sym::new("hop");
        let body = Comp::Bind(
            Box::new(Comp::StrBuiltin(Builtin::DriveEnter, vec![])),
            unit,
            Box::new(Comp::Bind(
                Box::new(Comp::Return(Value::Int(7))),
                hop,
                Box::new(Comp::StrBuiltin(
                    Builtin::DriveLeave,
                    vec![Value::Var(unit), Value::Var(hop)],
                )),
            )),
        );
        assert_eq!(
            observe_lowered(body).observations,
            vec![Observation::Return("7".into())]
        );
    }

    #[test]
    fn lowered_runtime_mutable_refs_sequence() {
        let cell = Sym::new("cell");
        let before = Sym::new("before");
        let ignored = Sym::new("ignored");
        let after = Sym::new("after");
        let body = Comp::Bind(
            Box::new(Comp::RefNew(Value::Int(1))),
            cell,
            Box::new(Comp::Bind(
                Box::new(Comp::RefGet(Value::Var(cell))),
                before,
                Box::new(Comp::Bind(
                    Box::new(Comp::RefSet(Value::Var(cell), Value::Int(9))),
                    ignored,
                    Box::new(Comp::Bind(
                        Box::new(Comp::RefGet(Value::Var(cell))),
                        after,
                        Box::new(Comp::Return(Value::Tuple(vec![
                            Value::Var(before),
                            Value::Var(after),
                        ]))),
                    )),
                )),
            )),
        );
        assert_eq!(
            observe_lowered(body).observations,
            vec![Observation::Return("(1, 9)".into())]
        );
    }

    #[test]
    fn lowered_runtime_reuse_and_init_at_preserve_values() {
        let token = Sym::new("reuse_token");
        let reused = Sym::new("reused");
        let raw_cell = Sym::new("raw_cell");
        let initialized = Sym::new("initialized");
        let body = Comp::WithReuse {
            token,
            freed: Value::Ctor(Sym::new("Old"), 0, vec![Value::Int(0)]),
            body: Box::new(Comp::Bind(
                Box::new(Comp::Reuse(
                    token,
                    Value::Ctor(Sym::new("New"), 1, vec![Value::Int(7)]),
                )),
                reused,
                Box::new(Comp::Bind(
                    Box::new(Comp::StrBuiltin(Builtin::Bump, vec![Value::Int(2)])),
                    raw_cell,
                    Box::new(Comp::Bind(
                        Box::new(Comp::InitAt(
                            Value::Var(raw_cell),
                            Value::Tuple(vec![Value::Int(8), Value::Int(9)]),
                        )),
                        initialized,
                        Box::new(Comp::Return(Value::Tuple(vec![
                            Value::Var(reused),
                            Value::Var(initialized),
                        ]))),
                    )),
                )),
            )),
        };
        assert_eq!(
            observe_lowered(body).observations,
            vec![Observation::Return("(New(7), (8, 9))".into())]
        );
    }

    #[test]
    fn lowered_runtime_rc_nodes_evaluate_operand_then_return_unit() {
        let dup = Sym::new("dup");
        let drop = Sym::new("drop");
        let body = Comp::Bind(
            Box::new(Comp::Dup(Value::Int(1))),
            dup,
            Box::new(Comp::Bind(
                Box::new(Comp::Drop(Value::Int(2))),
                drop,
                Box::new(Comp::Return(Value::Tuple(vec![
                    Value::Var(dup),
                    Value::Var(drop),
                ]))),
            )),
        );
        assert_eq!(
            observe_lowered(body).observations,
            vec![Observation::Return("((), ())".into())]
        );
    }

    #[test]
    fn lowered_runtime_ref_type_fault_is_deterministic() {
        assert_eq!(
            observe_lowered(Comp::RefGet(Value::Int(0))).observations,
            vec![Observation::Fault("ref_get: non-reference cell".into())]
        );
    }

    #[test]
    #[should_panic(expected = "use the explicit lowered verifier")]
    fn ordinary_observer_still_rejects_runtime_core() {
        let mut output = Vec::new();
        let mut input = std::io::Cursor::new(Vec::new());
        let _ = run_observed_with_args(
            &main_core(Comp::Dup(Value::Int(1))),
            &mut output,
            &mut input,
            Vec::new(),
            None,
        );
    }

    #[test]
    fn replay_serves_system_from_trace() {
        let x = Sym::new("system_result");
        let core = main_core(Comp::Bind(
            Box::new(Comp::StrBuiltin(
                Builtin::System,
                vec![Value::Str("exit 99".to_string())],
            )),
            x,
            Box::new(Comp::Return(Value::Var(x))),
        ));
        let mut out = Vec::new();
        let mut input = std::io::Cursor::new(Vec::new());

        let run = run_traced(
            &core,
            &mut out,
            &mut input,
            Tape::Replay {
                frames: vec![bind_request(
                    &request_key(OP_PROCESS_SYSTEM, &[EventValue::Str("exit 99".into())]),
                    &Obs::Int(7),
                )],
                cursor: 0,
                budget: None,
            },
            None,
        )
        .expect("system should replay from the trace");

        assert_eq!(run.observed, 1);
        assert_eq!(run.events.len(), 1);
        assert_eq!(run.events[0].op, OP_PROCESS_SYSTEM);
        assert_eq!(run.events[0].result, EventValue::Int(7));
    }

    #[test]
    fn replay_eprint_consumes_output_frame() {
        let core = main_core(Comp::StrBuiltin(
            Builtin::Eprint,
            vec![Value::Str("replayed stderr\n".to_string())],
        ));
        let mut out = Vec::new();
        let mut input = std::io::Cursor::new(Vec::new());

        let run = run_traced(
            &core,
            &mut out,
            &mut input,
            Tape::Replay {
                frames: vec![bind_request(
                    &request_key(
                        OP_CONSOLE_EPRINT,
                        &[EventValue::Str("replayed stderr\n".into())],
                    ),
                    &Obs::Out,
                )],
                cursor: 0,
                budget: None,
            },
            None,
        )
        .expect("eprint should consume an output frame under replay");

        assert_eq!(run.observed, 1);
    }

    // The C runtime's float printer is the native backend's source of truth and
    // must match the interpreter's `fmt_g` byte for byte (they are differentially
    // tested). Pass exact bit patterns so no C literal parsing intervenes, then
    // run `prism_show_float` as the oracle.
    #[test]
    fn prism_show_float_matches_fmt_g() {
        let vals: &[f64] = &[
            0.0,
            -0.0,
            1.0,
            -1.0,
            0.1,
            0.5,
            1.5,
            0.1 + 0.2,
            1.0 / 3.0,
            10.0 / 3.0,
            std::f64::consts::PI,
            12.34,
            100.0,
            1_000_000.0,
            0.0001,
            0.00001,
            1e15,
            1e16,
            1e100,
            1e-100,
            1.234_567_89e-5,
            123.456,
            9.999_999e5,
            f64::MAX,
            f64::MIN_POSITIVE,
        ];
        let want: Vec<String> = vals.iter().map(|&d| fmt_g(d)).collect();
        let mut body = String::from("long prism_show_float(long);\n");
        for &d in vals {
            let bits = d.to_bits().cast_signed();
            let _ = writeln!(
                body,
                "{{ long b = {bits}L; print_str(prism_show_float(b)); }}"
            );
        }
        let Some(lines) = rt_oracle(&body) else {
            return;
        };
        assert_eq!(
            lines, want,
            "C prism_show_float diverged from interpreter fmt_g"
        );
    }

    // An unseeded `rand` must stream identical values on every backend, so the
    // interpreter's SplitMix64 and the C runtime's must be the same generator.
    // Check the interpreter to a hand-verified golden vector, then run the C
    // runtime as the oracle: its `prism_prim_rand()` (which drops the low 2 bits) must
    // equal `splitmix64() >> 2`. Drift in either implementation fails here, not
    // only in the end-to-end corpus.
    #[test]
    fn splitmix64_matches_runtime() {
        let mut state = DEFAULT_SEED;
        let golden: Vec<u64> = (0..4).map(|_| splitmix64(&mut state)).collect();
        assert_eq!(
            golden,
            [
                0x6E78_9E6A_A1B9_65F4,
                0x06C4_5D18_8009_454F,
                0xF88B_B8A8_724C_81EC,
                0x1B39_896A_51A8_749B,
            ]
        );

        let Some(lines) =
            rt_oracle("for (int i = 0; i < 4; i++) printf(\"%ld\\n\", prism_prim_rand());")
        else {
            return;
        };
        let want: Vec<String> = golden.iter().map(|z| (z >> 2).to_string()).collect();
        assert_eq!(
            lines, want,
            "C runtime rand() stream diverged from interpreter"
        );
    }

    // Bignum decimal parsing must agree with the C runtime's `prism_big_of_str`
    // so a literal that overflows the immediate parses to the same value on every
    // backend. Check the interpreter against golden values, then run the C runtime
    // as the oracle: it must parse each literal to the same value and reject the
    // same inputs (ok=0, surfaced as "ERR") the interpreter rejects with None.
    #[test]
    fn big_of_str_matches_runtime() {
        let cases = [
            ("0", "0"),
            ("  42 ", "42"),
            (
                "-170141183460469231731687303715884105728",
                "-170141183460469231731687303715884105728",
            ),
            (
                "99999999999999999999999999999999",
                "99999999999999999999999999999999",
            ),
            ("+1000000000000000000000", "1000000000000000000000"),
        ];
        for &(input, want) in &cases {
            assert_eq!(
                big_of_str(input),
                Some(BigInt::from_str(want).unwrap()),
                "big_of_str({input:?})"
            );
        }
        assert_eq!(big_of_str("12x3"), None);
        assert_eq!(big_of_str(""), None);

        // Both the accepted literals and the rejected ones go through the C
        // parser; "ERR" mirrors the interpreter's None.
        let inputs: Vec<&str> = cases.iter().map(|&(i, _)| i).chain(["12x3", ""]).collect();
        let want: Vec<String> = inputs
            .iter()
            .map(|s| big_of_str(s).map_or_else(|| "ERR".to_owned(), |b| b.to_string()))
            .collect();
        let mut body = String::new();
        for s in &inputs {
            let _ = writeln!(
                body,
                "{{ const char *t = \"{esc}\"; long c = prism_str_lit(t, (long)strlen(t)); \
                 int ok = 0; long b = prism_big_of_str(c, &ok); \
                 if (!ok) printf(\"ERR\\n\"); else print_str(prism_big_show(b)); }}",
                esc = s.escape_default()
            );
        }
        let Some(lines) = rt_oracle(&body) else {
            return;
        };
        assert_eq!(
            lines, want,
            "C runtime big_of_str diverged from interpreter"
        );
    }
}
