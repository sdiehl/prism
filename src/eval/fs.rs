//! The interpreter's half of the filesystem boundary (`runtime/prism_fs.c` is
//! the native half). One call performs one operation on one or two paths and
//! answers a code, a line of why, and bytes. The requests and responses are the
//! byte layouts `lib/std/Filesystem.pr` encodes and decodes.
//!
//! The two halves have to answer the same request with the same response, so
//! every choice the host could make differently is made here explicitly rather
//! than left to `std::fs`: a refusal's line comes from a fixed table and never
//! from the host's own message, and each operation takes the same steps in the
//! same order as the native half.

// Without a filesystem host (wasm) every request is refused before it is read,
// so the decoded fields exist only for the unix host. The codec still compiles
// there so both targets share one wire layout.
#![cfg_attr(not(unix), expect(dead_code))]

use super::proc::{put_bytes, put_uv, Reader};

// The codes, in step with the `#define`s at the top of `runtime/prism_fs.c`
// and with `fs_host_error` in `lib/std/Filesystem.pr`.
const OK: i64 = 0;
const REFUSED: i64 = 1;
const MISSING: i64 = 71;
const NOT_DIRECTORY: i64 = 72;
const IS_DIRECTORY: i64 = 73;
const UNREADABLE: i64 = 74;

const VERSION: u64 = 1;
const INVALID: &str = "invalid argument";
const NO_HOST: &str = "the host refused";

/// The operations, in the order of their wire numbers.
#[derive(Clone, Copy)]
enum Op {
    Inspect,
    List,
    Read,
    Make,
    Remove,
    Move,
    Fresh,
}

impl Op {
    const fn of(n: u64) -> Option<Self> {
        Some(match n {
            0 => Self::Inspect,
            1 => Self::List,
            2 => Self::Read,
            3 => Self::Make,
            4 => Self::Remove,
            5 => Self::Move,
            6 => Self::Fresh,
            _ => return None,
        })
    }

    const fn paths(self) -> u64 {
        match self {
            Self::Move | Self::Fresh => 2,
            _ => 1,
        }
    }

    const fn name(self) -> &'static str {
        match self {
            Self::Inspect => "inspect",
            Self::List => "list_dir",
            Self::Read => "read_at",
            Self::Make => "make_dir",
            Self::Remove => "remove_all",
            Self::Move => "move_over",
            Self::Fresh => "fresh_dir",
        }
    }
}

struct Request {
    op: Op,
    paths: Vec<Vec<u8>>,
}

struct Answer {
    code: i64,
    why: &'static str,
    out: Vec<u8>,
}

impl Answer {
    const fn code(code: i64) -> Self {
        Self {
            code,
            why: "",
            out: Vec::new(),
        }
    }

    const fn refused(why: &'static str) -> Self {
        Self {
            code: REFUSED,
            why,
            out: Vec::new(),
        }
    }
}

// A path is bytes with no NUL, which no host can pass to a system call. It
// need not be UTF-8: the caller decides what a name it cannot read means.
fn decode(bytes: &[u8]) -> Option<Request> {
    let mut r = Reader { bytes, at: 0 };
    if r.uv()? != VERSION {
        return None;
    }
    let op = Op::of(r.uv()?)?;
    if r.uv()? != op.paths() {
        return None;
    }
    let paths = (0..op.paths())
        .map(|_| r.bytes().filter(|p| !p.contains(&0)))
        .collect::<Option<_>>()?;
    Some(Request { op, paths })
}

/// What a request does and to which path, for the provenance event; empty when
/// the request does not decode.
pub(super) fn subject_of(req: &[u8]) -> String {
    decode(req).map_or_else(String::new, |r| {
        format!("{} {}", r.op.name(), String::from_utf8_lossy(&r.paths[0]))
    })
}

/// Perform the operation `req` names and answer the encoded response. Never
/// fails: a request that does not decode is refused like any other.
pub(super) fn call(req: &[u8]) -> Vec<u8> {
    let a = decode(req).map_or_else(|| Answer::refused(INVALID), |r| host::run(&r));
    let out: &[u8] = if a.code == OK { &a.out } else { &[] };
    let mut buf = Vec::with_capacity(out.len() + a.why.len() + 8);
    put_uv(&mut buf, VERSION);
    put_uv(&mut buf, u64::try_from(a.code).unwrap_or(0));
    put_bytes(&mut buf, a.why.as_bytes());
    put_bytes(&mut buf, out);
    buf
}

#[cfg(unix)]
mod host {
    use std::ffi::OsStr;
    use std::fs::{self, DirBuilder, File, FileType};
    use std::io::{self, ErrorKind, Read as _};
    use std::os::unix::ffi::{OsStrExt as _, OsStringExt as _};
    use std::os::unix::fs::DirBuilderExt as _;
    use std::path::{Path, PathBuf};

    use super::{
        Answer, Op, Request, IS_DIRECTORY, MISSING, NOT_DIRECTORY, NO_HOST, OK, UNREADABLE,
    };

    const KIND_FILE: u8 = b'f';
    const KIND_DIRECTORY: u8 = b'd';
    const KIND_LINK: u8 = b'l';
    const KIND_SPECIAL: u8 = b'o';

    // A fresh directory is the caller's alone, and its name ends in this many
    // characters drawn from the alphabet below.
    const FRESH_MODE: u32 = 0o700;
    const FRESH_SUFFIX: usize = 8;
    const FRESH_ALPHABET: &[u8] = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789";
    const ENTROPY: &str = "/dev/urandom";

    // The line for each refusal, in step with `prism_fs_why` in
    // `runtime/prism_fs.c`.
    fn refuse(e: &io::Error) -> Answer {
        Answer::refused(match e.kind() {
            ErrorKind::PermissionDenied => "permission denied",
            ErrorKind::NotFound => "no such file or directory",
            ErrorKind::NotADirectory => "not a directory",
            ErrorKind::IsADirectory => "is a directory",
            ErrorKind::AlreadyExists => "file exists",
            ErrorKind::DirectoryNotEmpty => "directory not empty",
            ErrorKind::CrossesDevices => "not on the same filesystem",
            ErrorKind::ReadOnlyFilesystem => "read-only filesystem",
            ErrorKind::StorageFull => "no space left on device",
            ErrorKind::InvalidFilename => "name too long",
            ErrorKind::ResourceBusy => "resource busy",
            ErrorKind::InvalidInput => "invalid argument",
            ErrorKind::OutOfMemory => "out of memory",
            _ => NO_HOST,
        })
    }

    fn path(bytes: &[u8]) -> &Path {
        Path::new(OsStr::from_bytes(bytes))
    }

    fn kind(t: FileType) -> u8 {
        if t.is_symlink() {
            KIND_LINK
        } else if t.is_dir() {
            KIND_DIRECTORY
        } else if t.is_file() {
            KIND_FILE
        } else {
            KIND_SPECIAL
        }
    }

    // Is `p` a directory, following a link to one? Otherwise the code that
    // names what is there instead.
    fn directory(p: &Path) -> i64 {
        if p.metadata().is_ok_and(|m| m.is_dir()) {
            OK
        } else if p.symlink_metadata().is_ok() {
            NOT_DIRECTORY
        } else {
            MISSING
        }
    }

    // The kind byte, and for a regular file its size in decimal. Nothing there
    // is an empty answer, not a refusal.
    fn inspect(p: &Path) -> Answer {
        let mut a = Answer::code(OK);
        if let Ok(m) = p.symlink_metadata() {
            let k = kind(m.file_type());
            a.out.push(k);
            if k == KIND_FILE {
                a.out.extend(m.len().to_string().bytes());
            }
        }
        a
    }

    // One record per name: the kind byte, the name, a NUL. A name that vanishes
    // between the read and the look is left out.
    fn list(p: &Path) -> Answer {
        let code = directory(p);
        if code != OK {
            return Answer::code(code);
        }
        let entries = match fs::read_dir(p) {
            Ok(entries) => entries,
            Err(e) => return refuse(&e),
        };
        let mut a = Answer::code(OK);
        for entry in entries {
            let entry = match entry {
                Ok(entry) => entry,
                Err(e) => return refuse(&e),
            };
            let Ok(m) = entry.metadata() else { continue };
            a.out.push(kind(m.file_type()));
            a.out.extend(entry.file_name().into_vec());
            a.out.push(0);
        }
        a
    }

    fn read(p: &Path) -> Answer {
        let mut file = match File::open(p) {
            Ok(file) => file,
            Err(e) => {
                return match e.kind() {
                    ErrorKind::NotFound | ErrorKind::NotADirectory => Answer::code(MISSING),
                    ErrorKind::PermissionDenied => Answer::code(UNREADABLE),
                    _ => refuse(&e),
                }
            }
        };
        if file.metadata().is_ok_and(|m| m.is_dir()) {
            return Answer::code(IS_DIRECTORY);
        }
        let mut a = Answer::code(OK);
        match file.read_to_end(&mut a.out) {
            Ok(_) => a,
            Err(e) => refuse(&e),
        }
    }

    // The directory and every missing parent, one prefix at a time.
    fn make(bytes: &[u8]) -> Answer {
        let whole = path(bytes);
        if let Ok(m) = whole.metadata() {
            return Answer::code(if m.is_dir() { OK } else { NOT_DIRECTORY });
        }
        let ends = (1..=bytes.len()).filter(|&i| i == bytes.len() || bytes[i] == b'/');
        for end in ends {
            match fs::create_dir(path(&bytes[..end])) {
                Err(e) if e.kind() != ErrorKind::AlreadyExists => return refuse(&e),
                _ => {}
            }
        }
        Answer::code(if directory(whole) == OK {
            OK
        } else {
            NOT_DIRECTORY
        })
    }

    // Remove what `dir` holds that is not a directory, and push each directory
    // it holds. A name that cannot be looked at stops it, since the directory
    // could never be emptied.
    fn empty(pending: &mut Vec<PathBuf>, dir: &Path) -> io::Result<()> {
        let entries = match fs::read_dir(dir) {
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
            entries => entries?,
        };
        for entry in entries {
            let entry = entry?;
            let gone = |e: io::Error| match e.kind() {
                ErrorKind::NotFound => Ok(()),
                _ => Err(e),
            };
            match entry.metadata() {
                Ok(m) if m.is_dir() => pending.push(entry.path()),
                Ok(_) => fs::remove_file(entry.path()).or_else(gone)?,
                Err(e) => gone(e)?,
            }
        }
        Ok(())
    }

    // Remove `p` and everything under it without following a link. A directory
    // is emptied of its files, its directories are queued, and it is removed
    // once they are gone, so the depth of the tree is held on the heap.
    fn remove(p: &Path) -> Answer {
        let Ok(m) = p.symlink_metadata() else {
            return Answer::code(OK);
        };
        if !m.is_dir() {
            return match fs::remove_file(p) {
                Err(e) if e.kind() != ErrorKind::NotFound => refuse(&e),
                _ => Answer::code(OK),
            };
        }
        let mut pending = vec![p.to_path_buf()];
        while let Some(top) = pending.last().cloned() {
            let step = match fs::remove_dir(&top) {
                Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
                Err(e)
                    if matches!(
                        e.kind(),
                        ErrorKind::DirectoryNotEmpty | ErrorKind::AlreadyExists
                    ) =>
                {
                    match empty(&mut pending, &top) {
                        Ok(()) => continue,
                        Err(e) => Err(e),
                    }
                }
                done => done,
            };
            if let Err(e) = step {
                return refuse(&e);
            }
            pending.pop();
        }
        Answer::code(OK)
    }

    // One rename. A directory at `to` is refused, never moved into.
    fn rename(from: &Path, to: &Path) -> Answer {
        if from.symlink_metadata().is_err() {
            Answer::code(MISSING)
        } else if to.metadata().is_ok_and(|m| m.is_dir()) {
            Answer::code(IS_DIRECTORY)
        } else {
            fs::rename(from, to).map_or_else(|e| refuse(&e), |()| Answer::code(OK))
        }
    }

    fn suffix() -> io::Result<[u8; FRESH_SUFFIX]> {
        let mut raw = [0; FRESH_SUFFIX];
        File::open(ENTROPY)?.read_exact(&mut raw)?;
        Ok(raw.map(|b| FRESH_ALPHABET[usize::from(b) % FRESH_ALPHABET.len()]))
    }

    // A directory that did not exist before the call; the answer is its path.
    fn fresh(dir: &[u8], prefix: &[u8]) -> Answer {
        let code = directory(path(dir));
        if code != OK {
            return Answer::code(code);
        }
        loop {
            let made = match suffix() {
                Ok(s) => [dir, b"/", prefix, b".", &s].concat(),
                Err(e) => return refuse(&e),
            };
            match DirBuilder::new().mode(FRESH_MODE).create(path(&made)) {
                Ok(()) => {
                    let mut a = Answer::code(OK);
                    a.out = made;
                    return a;
                }
                Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
                Err(e) => return refuse(&e),
            }
        }
    }

    pub(super) fn run(r: &Request) -> Answer {
        let first = &r.paths[0];
        match r.op {
            Op::Inspect => inspect(path(first)),
            Op::List => list(path(first)),
            Op::Read => read(path(first)),
            Op::Make => make(first),
            Op::Remove => remove(path(first)),
            Op::Move => rename(path(first), path(&r.paths[1])),
            Op::Fresh => fresh(first, &r.paths[1]),
        }
    }
}

#[cfg(not(unix))]
mod host {
    use super::{Answer, Request, NO_HOST};

    pub(super) const fn run(_: &Request) -> Answer {
        Answer::refused(NO_HOST)
    }
}
