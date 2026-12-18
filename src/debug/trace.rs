//! The `.replay` frame codec: the durable form of an execution's observation
//! trace.
//!
//! Each frame has a tag, character count, colon, and payload. Machine
//! replay requires a request digest for scalar observations so an unrelated
//! operation cannot consume a result of the same type. The scalar tags remain
//! decodable for inspection and for the separate Replay.pr handler protocol.
//!
//! ```text
//! C…:       request digest, newline, and a single scalar frame
//! I3:123    an Int observation (read_int, rand, args_count)
//! S5:hello  a String observation (read_line, read_file, getenv, arg)
//! B1:1      a Bool observation (file_exists)
//! O0:       an output boundary (print, println)
//! N…:       a network event with its request, result and event digest
//! ```
//!
//! The length prefix makes any payload round-trip, newlines and `:` included, so
//! `decode(encode(t)) == t` for every trace. Lengths are counted in characters,
//! matching `Replay.pr`'s `str_len`, so a multi-byte payload agrees across the
//! language boundary.

use crate::eval::Obs;

const TAG_INT: char = 'I';
const TAG_STR: char = 'S';
const TAG_BOOL: char = 'B';
const TAG_OUT: char = 'O';
const TAG_CAPABILITY: char = 'C';
const TAG_NET: char = 'N';
const DELIM: char = ':';

/// A malformed `.replay` frame, located by its character offset.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TraceError {
    #[error("replay trace: no '{DELIM}' after tag at {0}")]
    MissingDelimiter(usize),
    #[error("replay trace: bad length at {0}")]
    BadLength(usize),
    #[error("replay trace: payload at {0} runs past end")]
    PastEnd(usize),
    #[error("replay trace: bad int payload {0:?}")]
    BadInt(String),
    #[error("replay trace: unknown tag {0:?}")]
    UnknownTag(char),
}

// The tag character and payload string of one observation.
fn tag_payload(o: &Obs) -> (char, String) {
    match o {
        Obs::Int(n) => (TAG_INT, n.to_string()),
        Obs::Str(s) => (TAG_STR, s.clone()),
        Obs::Bool(b) => (TAG_BOOL, if *b { "1" } else { "0" }.to_string()),
        Obs::Capability(s) => (TAG_CAPABILITY, s.clone()),
        Obs::Net(s) => (TAG_NET, s.clone()),
        Obs::Out => (TAG_OUT, String::new()),
    }
}

/// The two write halves of one frame: its self-delimiting header (tag, payload
/// char length, delimiter) and the payload itself. A durable writer can persist
/// the halves in separate steps and still land bytes that [`decode`] reads back,
/// keeping frame framing the sole authority of this module even when a
/// crash-safe log wants to fail between a frame's header and its body.
pub(crate) fn frame_halves(o: &Obs) -> (String, String) {
    let (tag, payload) = tag_payload(o);
    // Character count, not byte count: `Replay.pr` measures payloads in chars.
    (format!("{tag}{}{DELIM}", payload.chars().count()), payload)
}

fn encode_one(o: &Obs) -> String {
    let (header, payload) = frame_halves(o);
    format!("{header}{payload}")
}

/// Encode a trace to its self-delimiting `.replay` string form.
#[must_use]
pub fn encode(frames: &[Obs]) -> String {
    frames.iter().map(encode_one).collect()
}

/// Decode a `.replay` string back into its observation frames.
///
/// This is the strict reader: any malformed or trailing garbage is a hard error,
/// the pointed diagnostic a corrupt trace deserves. Torn-tail recovery of a log
/// killed mid-append is the durable log's job (it truncates to the committed
/// extent named by its sidecar index before decoding), not the codec's.
///
/// # Errors
/// Fails on a malformed frame: a truncated header, a missing delimiter, a
/// non-numeric length, or a payload that runs past the end of the input.
pub fn decode(s: &str) -> Result<Vec<Obs>, TraceError> {
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    while i < chars.len() {
        let tag = chars[i];
        // The delimiter closes the decimal length that starts at i+1.
        let colon = chars[(i + 1)..]
            .iter()
            .position(|&c| c == DELIM)
            .map(|p| i + 1 + p)
            .ok_or(TraceError::MissingDelimiter(i))?;
        let len: usize = chars[(i + 1)..colon]
            .iter()
            .collect::<String>()
            .parse()
            .map_err(|_| TraceError::BadLength(i))?;
        let start = colon + 1;
        let end = start.checked_add(len).ok_or(TraceError::PastEnd(start))?;
        if end > chars.len() {
            return Err(TraceError::PastEnd(start));
        }
        let payload: String = chars[start..end].iter().collect();
        out.push(decode_one(tag, &payload)?);
        i = end;
    }
    Ok(out)
}

fn decode_one(tag: char, payload: &str) -> Result<Obs, TraceError> {
    match tag {
        TAG_INT => payload
            .parse()
            .map(Obs::Int)
            .map_err(|_| TraceError::BadInt(payload.to_string())),
        TAG_BOOL => Ok(Obs::Bool(payload == "1")),
        TAG_OUT => Ok(Obs::Out),
        TAG_CAPABILITY => Ok(Obs::Capability(payload.to_string())),
        TAG_NET => Ok(Obs::Net(payload.to_string())),
        TAG_STR => Ok(Obs::Str(payload.to_string())),
        other => Err(TraceError::UnknownTag(other)),
    }
}

#[cfg(test)]
mod tests {
    use super::{decode, encode};
    use crate::eval::Obs;

    #[test]
    fn round_trips_every_frame_kind() {
        let t = vec![
            Obs::Int(0),
            Obs::Int(-123),
            Obs::Str("hello".into()),
            // Delimiter and newline in the payload, the length-prefix's whole job.
            Obs::Str("a:b\nc".into()),
            Obs::Str(String::new()),
            Obs::Bool(true),
            Obs::Bool(false),
            Obs::Out,
        ];
        assert_eq!(decode(&encode(&t)).unwrap(), t);
    }

    #[test]
    fn matches_replay_pr_field_format() {
        // The exact bytes `Replay.pr`'s `enc_entry` would produce.
        assert_eq!(encode(&[Obs::Int(123)]), "I3:123");
        assert_eq!(encode(&[Obs::Str("hi".into())]), "S2:hi");
        assert_eq!(encode(&[Obs::Bool(true)]), "B1:1");
        assert_eq!(encode(&[Obs::Out]), "O0:");
    }

    #[test]
    fn rejects_malformed() {
        assert!(decode("I3").is_err());
        assert!(decode("X0:").is_err());
        assert!(decode("S9:hi").is_err());
    }
}
