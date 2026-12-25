//! Record and replay observation machinery.
//!
//! The observation kinds, the tape modes that govern one run's capability I/O,
//! and the frame/event codecs the machine's observe sites share.

use std::fs;
use std::rc::Rc;
use std::slice;

use crate::core::builtins::Builtin;
use crate::debug::durable::DurableLog;
use crate::debug::trace;
use crate::lineage::provenance::{
    sha256_hex, CapEvent, CapOp, EventValue, OP_CLOCK_MONO_NOW, OP_CLOCK_WALL_NOW, OP_ENTROPY_READ,
    OP_ENV_ARG, OP_ENV_ARGS_COUNT, OP_ENV_GETENV, OP_ENV_PROBE_ENABLED, OP_FS_APPEND_FILE,
    OP_FS_CALL, OP_FS_FILE_EXISTS, OP_FS_READ_FILE, OP_FS_READ_FILE_BYTES, OP_FS_REMOVE_FILE,
    OP_FS_WRITE_BYTES, OP_FS_WRITE_FILE, OP_NET_ACCEPT, OP_NET_CLOSE, OP_NET_CONNECT,
    OP_NET_LISTEN, OP_NET_LOCAL_ADDR, OP_NET_PEER_ADDR, OP_NET_POLL, OP_NET_RECV, OP_NET_SEND,
    OP_PROCESS_SYSTEM, OP_PROC_COLLECT, OP_PROC_COLLECT_PIPELINE, OP_STORE_GET, OP_STORE_HAS,
    OP_STORE_PUT,
};

use super::Rv;

/// One recorded observation on a program's execution: the result of a
/// capability read, a network exchange or an output boundary.
///
/// This is the in-memory form of a `.replay` frame; the string codec that makes
/// it durable lives in `crate::debug::trace`, mirroring `Replay.pr`'s tags
/// (I/S/B/O/N). A whole run's trace is the ordered list of these observations, and
/// determinism makes the list a complete, replayable record of the run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Obs {
    Int(i64),
    Str(String),
    Bool(bool),
    Out,
    Net(String),
    /// Request digest followed by a self-delimiting result frame.
    Capability(String),
}

/// How the interpreter's capability I/O is governed for one run.
///
/// `Live` performs real I/O (the ordinary path). `Record` performs real I/O and
/// logs every observation. `Replay` serves each capability read from a recorded
/// trace and re-performs outputs live, so a deterministic program reproduces its
/// original transcript byte for byte; an optional `budget` halts the run after
/// that many observations, which is the mechanism behind replay-to-N stepping.
///
/// `Durable` is the crash-safe form: the same observation stream, but persisted
/// to an on-disk [`DurableLog`] as it is produced, so a process killed mid-run
/// resumes byte-identically. It is the production form of `Replay.pr`'s `durable`
/// handler, moved onto the interpreter's observe sites and the atomic, index-
/// committed log substrate. It is reached only through the explicit durable-run
/// driver, never by an ordinary interpret/record/replay, so those paths and every
/// program's observation trace are untouched.
#[derive(Debug)]
pub enum Tape {
    Live,
    Record(Vec<Obs>),
    Replay {
        frames: Vec<Obs>,
        cursor: usize,
        budget: Option<usize>,
    },
    /// Replay the committed prefix (`frames`, up to `cursor`) with no real I/O,
    /// then perform each further observation live and append it to `log`,
    /// committing it durably before the run advances. `budget` halts the run
    /// after that many observations: the deterministic mid-run crash used to
    /// prove a resume continues byte-identically. A durable output is committed
    /// before it is emitted, and a committed output is dropped (not re-emitted)
    /// on resume, so an already-persisted output is never printed twice.
    Durable {
        log: DurableLog,
        frames: Vec<Obs>,
        cursor: usize,
        budget: Option<usize>,
    },
}

// The observation kind a capability read must yield, so a replayed trace that
// does not match the program (wrong variant at the cursor) is a detectable
// error rather than a silent divergence.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum ObsKind {
    Int,
    Str,
    Bool,
    // A raw byte read (`read_bytes`). It has no valid-UTF-8 `Str` form, so it
    // rides the trace as a `Str` frame carrying lowercase hex, which keeps the
    // frame format (and the `Replay.pr` agreement) unchanged while still
    // round-tripping arbitrary bytes.
    Bytes,
    Unit,
    FileResult,
}

// Lowercase hex, one frame's worth of bytes. Must stay byte-identical to
// `Data.Bytes.hex_encode`/`hex_decode`, since a byte read recorded by the
// interpreter and one recorded by `Replay.pr` are the same trace.
fn hex_encode_bytes(v: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(v.len() * 2);
    for &b in v {
        s.push(DIGITS[(b >> 4) as usize] as char);
        s.push(DIGITS[(b & 0xf) as usize] as char);
    }
    s
}

fn hex_decode_bytes(s: &str) -> Result<Vec<u8>, String> {
    let b = s.as_bytes();
    if !b.len().is_multiple_of(2) {
        return Err(format!("replay: odd-length hex byte frame {s:?}"));
    }
    let nib = |c: u8| -> Result<u8, String> {
        match c {
            b'0'..=b'9' => Ok(c - b'0'),
            b'a'..=b'f' => Ok(c - b'a' + 10),
            _ => Err(format!("replay: non-hex byte frame {s:?}")),
        }
    };
    (0..b.len() / 2)
        .map(|i| Ok((nib(b[2 * i])? << 4) | nib(b[2 * i + 1])?))
        .collect()
}

// Log a real read's result as the matching observation frame.
pub(super) fn obs_of_rv(kind: ObsKind, v: &Rv) -> Result<Obs, String> {
    match (kind, v) {
        (ObsKind::Unit, Rv::Unit) => Ok(Obs::Out),
        (ObsKind::FileResult, Rv::Data(ctor, fields)) => match (ctor.as_str(), &fields[..]) {
            ("Ok", [Rv::Unit]) => Ok(Obs::Out),
            ("Err", [Rv::Str(error)]) => Ok(Obs::Str(error.clone())),
            _ => Err("invalid file operation result".into()),
        },
        (ObsKind::Int, Rv::Int(n)) => Ok(Obs::Int(*n)),
        (ObsKind::Str, Rv::Str(s)) => Ok(Obs::Str(s.clone())),
        (ObsKind::Bool, Rv::Bool(b)) => Ok(Obs::Bool(*b)),
        (ObsKind::Bytes, Rv::Buf(v)) => Ok(Obs::Str(hex_encode_bytes(v))),
        _ => Err(format!(
            "record: capability read produced {v:?}, not a {kind:?}"
        )),
    }
}

// Why a recorded frame could not serve the read the program performed: either the
// frame is the wrong kind (a genuine program/trace divergence) or the frame itself
// is corrupt (a malformed byte payload). The two are distinct so replay can name a
// mismatch by event index while passing a corrupt-trace error through verbatim.
pub(super) enum FrameError {
    Kind,
    Malformed(String),
}

impl FrameError {
    // The user-facing message. A mismatch names the zero-based event index, the
    // operation the program expected at that point, and what the trace holds
    // instead; a malformed frame keeps its own decode error.
    pub(super) fn explain(self, index: usize, expected: &str, frame: &Obs) -> String {
        match self {
            Self::Malformed(m) => m,
            Self::Kind => format!(
                "replay: trace does not match program at event {index}: \
                 expected {expected}, but the recorded frame is {}",
                obs_label(frame)
            ),
        }
    }
}

// A human label for a recorded frame, for the "got" side of a mismatch message.
pub(super) const fn obs_label(frame: &Obs) -> &'static str {
    match frame {
        Obs::Int(_) => "an integer read",
        Obs::Str(_) => "a string read",
        Obs::Bool(_) => "a boolean read",
        Obs::Out => "an output",
        Obs::Capability(_) => "a capability observation",
        Obs::Net(_) => "a network observation",
    }
}

// Serve a recorded frame as a value, checking it is the kind the program asked
// for at this point in the trace.
pub(super) fn rv_of_obs(kind: ObsKind, frame: &Obs) -> Result<Rv, FrameError> {
    match (kind, frame) {
        (ObsKind::Unit, Obs::Out) => Ok(Rv::Unit),
        (ObsKind::FileResult, Obs::Out) => Ok(Rv::Data("Ok".into(), vec![Rv::Unit].into())),
        (ObsKind::FileResult, Obs::Str(error)) => {
            Ok(Rv::Data("Err".into(), vec![Rv::Str(error.clone())].into()))
        }
        (ObsKind::Int, Obs::Int(n)) => Ok(Rv::Int(*n)),
        (ObsKind::Str, Obs::Str(s)) => Ok(Rv::Str(s.clone())),
        (ObsKind::Bool, Obs::Bool(b)) => Ok(Rv::Bool(*b)),
        (ObsKind::Bytes, Obs::Str(s)) => hex_decode_bytes(s)
            .map(|b| Rv::Buf(Rc::new(b)))
            .map_err(FrameError::Malformed),
        _ => Err(FrameError::Kind),
    }
}

// The observation kind and canonical provenance operation label a capability
// `StrBuiltin` yields, or `None` for a builtin that is not a world read (so it
// stays on the ordinary pure path). The two facts travel together so the observe
// site records the frame and the provenance event from one lookup.
pub(super) const fn capability_obs(b: Builtin) -> Option<(ObsKind, CapOp)> {
    match b {
        Builtin::WriteFile => Some((ObsKind::FileResult, OP_FS_WRITE_FILE)),
        Builtin::WriteBytesFile => Some((ObsKind::FileResult, OP_FS_WRITE_BYTES)),
        Builtin::AppendFile => Some((ObsKind::FileResult, OP_FS_APPEND_FILE)),
        Builtin::RemoveFile => Some((ObsKind::Unit, OP_FS_REMOVE_FILE)),
        Builtin::ReadFile => Some((ObsKind::Str, OP_FS_READ_FILE)),
        Builtin::Getenv => Some((ObsKind::Str, OP_ENV_GETENV)),
        Builtin::Arg => Some((ObsKind::Str, OP_ENV_ARG)),
        Builtin::ReadBytesFile => Some((ObsKind::Bytes, OP_FS_READ_FILE_BYTES)),
        Builtin::FileExists => Some((ObsKind::Bool, OP_FS_FILE_EXISTS)),
        Builtin::ArgsCount => Some((ObsKind::Int, OP_ENV_ARGS_COUNT)),
        // A probe test is an environment read (of the runtime's probe allow-list)
        // that the program branches on, so it takes a tape frame like any other:
        // an unrecorded read would make a replayed run depend on the environment
        // it replays in rather than on the trace.
        Builtin::ProbeEnabled => Some((ObsKind::Bool, OP_ENV_PROBE_ENABLED)),
        Builtin::StoreGet => Some((ObsKind::Str, OP_STORE_GET)),
        Builtin::StoreHas => Some((ObsKind::Bool, OP_STORE_HAS)),
        Builtin::StorePut => Some((ObsKind::Unit, OP_STORE_PUT)),
        Builtin::WallNow => Some((ObsKind::Int, OP_CLOCK_WALL_NOW)),
        Builtin::MonoNow => Some((ObsKind::Int, OP_CLOCK_MONO_NOW)),
        Builtin::Entropy => Some((ObsKind::Int, OP_ENTROPY_READ)),
        Builtin::System => Some((ObsKind::Int, OP_PROCESS_SYSTEM)),
        _ => None,
    }
}

pub(super) const fn net_obs(b: Builtin) -> Option<CapOp> {
    match b {
        Builtin::NetListen => Some(OP_NET_LISTEN),
        Builtin::NetAccept => Some(OP_NET_ACCEPT),
        Builtin::NetConnect => Some(OP_NET_CONNECT),
        Builtin::NetRecv => Some(OP_NET_RECV),
        Builtin::NetSend => Some(OP_NET_SEND),
        Builtin::NetClose => Some(OP_NET_CLOSE),
        Builtin::NetLocalAddr => Some(OP_NET_LOCAL_ADDR),
        Builtin::NetPoll => Some(OP_NET_POLL),
        Builtin::NetPeerAddr => Some(OP_NET_PEER_ADDR),
        _ => None,
    }
}

// The outcome half of a `Net` frame, split into the side it took and that side's
// payload. Every socket operation answers a `Result`, and `CapEvent` has one
// result slot, so the side rides at the end of the argument list and the slot
// carries the payload: the value produced on success (a logical handle, a byte
// count, an address, the bytes read) or the `NetError` classification code on
// failure. Splitting them keeps the two apart without an encoding trick, so a
// zero-byte send and the `Other` code stay distinguishable.
pub(super) fn net_outcome(v: &Rv) -> (bool, EventValue) {
    match v {
        Rv::Data(tag, fields) => (
            tag.as_str() == "Ok",
            fields.first().map_or(EventValue::Unit, event_value_of_rv),
        ),
        _ => (false, EventValue::Unit),
    }
}

// The protocol value for a runtime value, at an observation boundary. A byte
// buffer records its raw bytes (the hex form is a trace-frame detail, not the
// value's identity); values with no scalar form record as `Unit`.
pub(super) fn event_value_of_rv(v: &Rv) -> EventValue {
    match v {
        Rv::Int(n) => EventValue::Int(*n),
        Rv::Str(s) => EventValue::Str(s.clone()),
        Rv::Bool(b) => EventValue::Bool(*b),
        Rv::Buf(bytes) => EventValue::Bytes(bytes.to_vec()),
        _ => EventValue::Unit,
    }
}

// The protocol values for a capability's argument list.
pub(super) fn event_args(vals: &[Rv]) -> Vec<EventValue> {
    vals.iter().map(event_value_of_rv).collect()
}

// Reuse the canonical typed argument encoding. The result stays separate
// so replay can check the request before consuming its recorded answer.
pub(super) fn request_key(op: CapOp, args: &[EventValue]) -> String {
    CapEvent {
        op,
        args: args.to_vec(),
        result: EventValue::Unit,
    }
    .event_hash()
}

pub(super) fn bind_request(key: &str, result: &Obs) -> Obs {
    Obs::Capability(format!("{key}\n{}", trace::encode(slice::from_ref(result))))
}

impl Obs {
    pub(crate) fn bound_result(&self) -> Option<(&str, Self)> {
        let Self::Capability(payload) = self else {
            return None;
        };
        let (key, encoded) = payload.split_once('\n')?;
        let mut frames = trace::decode(encoded).ok()?;
        let result = frames.pop()?;
        if !frames.is_empty() || matches!(result, Self::Capability(_) | Self::Net(_)) {
            return None;
        }
        Some((key, result))
    }
}

pub(super) fn command_mismatch(index: usize) -> String {
    format!("replay: trace does not match program at event {index}: expected a different command")
}

pub(super) fn answer(index: usize, op: CapOp, key: &str, frame: &Obs) -> Result<Obs, String> {
    let mismatch = |got: &Obs| FrameError::Kind.explain(index, op.label(), got);
    let (recorded, result) = frame.bound_result().ok_or_else(|| mismatch(frame))?;
    if recorded != key {
        if matches!(op, OP_PROC_COLLECT | OP_PROC_COLLECT_PIPELINE | OP_FS_CALL) {
            return Err(command_mismatch(index));
        }
        return Err(format!("{} with a different request", mismatch(&result)));
    }
    Ok(result)
}

// Successful writes carry the committed file digest. Errors carry the
// language-level error text and do not assert that any file was committed.
pub(super) fn pack_write(
    op: CapOp,
    args: &[EventValue],
    result: Obs,
) -> Result<(Obs, Option<String>), String> {
    if !matches!(op, OP_FS_WRITE_FILE | OP_FS_WRITE_BYTES | OP_FS_APPEND_FILE) {
        return Ok((result, None));
    }
    let outcome = match result {
        Obs::Out => {
            let [EventValue::Str(path), content] = args else {
                return Err("invalid file write arguments".into());
            };
            Ok(if op == OP_FS_APPEND_FILE {
                sha256_hex(
                    &fs::read(path).map_err(|e| format!("observe committed file {path:?}: {e}"))?,
                )
            } else {
                content.content_digest()
            })
        }
        Obs::Str(error) => Err(error),
        _ => return Err("invalid file write result".into()),
    };
    let payload = serde_json::to_string(&outcome).map_err(|e| e.to_string())?;
    Ok((Obs::Str(payload), outcome.ok()))
}

pub(super) fn unpack_write(op: CapOp, result: Obs) -> Result<(Obs, Option<String>), String> {
    if !matches!(op, OP_FS_WRITE_FILE | OP_FS_WRITE_BYTES | OP_FS_APPEND_FILE) {
        return Ok((result, None));
    }
    let Obs::Str(payload) = result else {
        return Err("invalid file write frame".into());
    };
    let outcome: Result<String, String> =
        serde_json::from_str(&payload).map_err(|e| e.to_string())?;
    Ok(match outcome {
        Ok(digest) => (Obs::Out, Some(digest)),
        Err(error) => (Obs::Str(error), None),
    })
}
