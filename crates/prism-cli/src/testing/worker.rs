//! Process isolation for `prism test`.
//!
//! The command re-invokes its own executable as a worker. The worker runs the
//! selected tests in order and writes one frame per event on stdout. The parent
//! holds each test to a wall-clock deadline, names the reason when the worker
//! dies, and starts a fresh worker for the tests that remain.

use std::env;
use std::ffi::OsString;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::PathBuf;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use prism_common::limits::DEFAULT_TEST_DEADLINE_SECS;
use serde::{Deserialize, Serialize};

use super::runner::{Outcome, OutcomeKind};
use super::{decode_failure, encode_failure};

/// The hidden flag that turns a `prism test` invocation into a worker. Its
/// value is the number of selected tests to skip.
pub(crate) const WORKER_FLAG: &str = "--worker";

/// How to start a worker: the executable and the arguments of this invocation.
#[derive(Clone, Debug)]
pub struct Isolation {
    /// The `prism` executable.
    pub exe: PathBuf,
    /// The arguments the command itself received.
    pub args: Vec<OsString>,
    /// How long one test may run.
    pub deadline: Duration,
}

impl Isolation {
    /// Isolation that re-invokes the running command, or `None` when the
    /// executable cannot be found.
    #[must_use]
    pub fn current(timeout: Option<u64>) -> Option<Self> {
        Some(Self {
            exe: env::current_exe().ok()?,
            args: env::args_os().skip(1).collect(),
            deadline: Duration::from_secs(timeout.unwrap_or(DEFAULT_TEST_DEADLINE_SECS)),
        })
    }
}

// What the standard library prints before it aborts a process that ran out of
// stack or heap.
const OUT_OF_ROOM: &[&str] = &["has overflowed its stack", "memory allocation of"];
const PANICKED: &str = "panicked at";

#[derive(Serialize, Deserialize)]
enum Frame {
    Start(usize),
    Done(usize, Wire),
}

#[derive(Serialize, Deserialize)]
struct Wire {
    kind: Option<OutcomeKind>,
    message: String,
    output: String,
    failure: Option<Vec<u8>>,
    skipped: Option<String>,
}

impl Wire {
    fn of(outcome: &Outcome) -> Self {
        Self {
            kind: outcome.kind,
            message: outcome.message.clone(),
            output: outcome.output.clone(),
            failure: outcome.failure.as_ref().map(encode_failure),
            skipped: outcome.skipped.clone(),
        }
    }

    fn outcome(self) -> Outcome {
        Outcome {
            kind: self.kind,
            message: self.message,
            output: self.output,
            failure: self.failure.and_then(|bytes| decode_failure(&bytes).ok()),
            skipped: self.skipped,
        }
    }
}

fn send(out: &mut dyn Write, frame: &Frame) -> io::Result<()> {
    serde_json::to_writer(&mut *out, frame)?;
    out.write_all(b"\n")?;
    out.flush()
}

/// The worker half: run tests `skip..count` in order, framing each on `out`.
///
/// # Errors
/// Propagates a write error from the sink.
pub(crate) fn serve(
    out: &mut dyn Write,
    skip: usize,
    count: usize,
    mut run: impl FnMut(usize) -> Outcome,
) -> io::Result<()> {
    for index in skip..count {
        send(out, &Frame::Start(index))?;
        send(out, &Frame::Done(index, Wire::of(&run(index))))?;
    }
    Ok(())
}

struct Worker {
    child: Child,
    frames: Receiver<Frame>,
    stderr: JoinHandle<String>,
}

impl Worker {
    fn spawn(isolation: &Isolation, skip: usize) -> io::Result<Self> {
        let mut child = Command::new(&isolation.exe)
            .args(&isolation.args)
            .arg(WORKER_FLAG)
            .arg(skip.to_string())
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let stdout = child.stdout.take().ok_or(io::ErrorKind::BrokenPipe)?;
        let mut stderr = child.stderr.take().ok_or(io::ErrorKind::BrokenPipe)?;
        let (tx, frames) = mpsc::channel();
        thread::spawn(move || {
            let lines = BufReader::new(stdout).lines().map_while(Result::ok);
            for frame in lines.filter_map(|line| serde_json::from_str(&line).ok()) {
                if tx.send(frame).is_err() {
                    break;
                }
            }
        });
        let stderr = thread::spawn(move || {
            let mut bytes = Vec::new();
            let _ = stderr.read_to_end(&mut bytes);
            String::from_utf8_lossy(&bytes).into_owned()
        });
        Ok(Self {
            child,
            frames,
            stderr,
        })
    }

    // Reap the worker and return how it ended with everything it wrote to stderr.
    fn finish(mut self, kill: bool) -> (Option<ExitStatus>, String) {
        if kill {
            let _ = self.child.kill();
        }
        let status = self.child.wait().ok();
        (status, self.stderr.join().unwrap_or_default())
    }
}

#[cfg(unix)]
fn signal_of(status: ExitStatus) -> Option<i32> {
    std::os::unix::process::ExitStatusExt::signal(&status)
}

#[cfg(not(unix))]
const fn signal_of(_: ExitStatus) -> Option<i32> {
    None
}

// Name why a worker died before it reported the test it was running.
fn died(status: Option<ExitStatus>, stderr: &str) -> Outcome {
    let last = stderr.lines().rev().find(|l| !l.trim().is_empty());
    let detail = last.map_or_else(String::new, |l| format!(": {}", l.trim()));
    let signal = status.and_then(signal_of);
    let (kind, message) = if OUT_OF_ROOM.iter().any(|mark| stderr.contains(mark)) {
        (
            OutcomeKind::Overflow,
            format!("test worker ran out of room{detail}"),
        )
    } else if stderr.contains(PANICKED) {
        (OutcomeKind::Panic, format!("test worker panicked{detail}"))
    } else if let Some(signal) = signal {
        (
            OutcomeKind::Signal,
            format!("test worker was killed by signal {signal}"),
        )
    } else {
        let ended = status.map_or_else(|| "an unknown status".to_owned(), |s| s.to_string());
        (
            OutcomeKind::Infrastructure,
            format!("test worker stopped with {ended} before reporting{detail}"),
        )
    };
    Outcome::fail(kind, message, String::new())
}

/// The parent half: one outcome per selected test, asked for in order.
pub(crate) struct Pool<'a> {
    isolation: &'a Isolation,
    worker: Option<Worker>,
}

impl<'a> Pool<'a> {
    pub(crate) const fn new(isolation: &'a Isolation) -> Self {
        Self {
            isolation,
            worker: None,
        }
    }

    /// The outcome of selected test `index`. A test that outlives its deadline
    /// or takes the worker down fails alone, and the next call starts afresh.
    pub(crate) fn outcome(&mut self, index: usize) -> Outcome {
        let worker = match self.worker.take() {
            Some(worker) => worker,
            None => match Worker::spawn(self.isolation, index) {
                Ok(worker) => worker,
                Err(e) => {
                    return Outcome::fail(
                        OutcomeKind::Infrastructure,
                        format!("cannot start a test worker: {e}"),
                        String::new(),
                    )
                }
            },
        };
        let started = matches!(worker.frames.recv(), Ok(Frame::Start(i)) if i == index);
        if !started {
            let (status, stderr) = worker.finish(true);
            return died(status, &stderr);
        }
        match worker.frames.recv_timeout(self.isolation.deadline) {
            Ok(Frame::Done(i, wire)) if i == index => {
                self.worker = Some(worker);
                wire.outcome()
            }
            Err(RecvTimeoutError::Timeout) => {
                worker.finish(true);
                Outcome::fail(
                    OutcomeKind::Timeout,
                    format!(
                        "test exceeded its deadline of {}s",
                        self.isolation.deadline.as_secs()
                    ),
                    String::new(),
                )
            }
            Ok(_) => {
                let (status, stderr) = worker.finish(true);
                died(status, &stderr)
            }
            Err(RecvTimeoutError::Disconnected) => {
                let (status, stderr) = worker.finish(false);
                died(status, &stderr)
            }
        }
    }

    /// Wait for the worker after the last test and pass on what it wrote to
    /// stderr.
    pub(crate) fn close(self) {
        if let Some(worker) = self.worker {
            let (_, stderr) = worker.finish(false);
            let _ = io::stderr().write_all(stderr.as_bytes());
        }
    }
}
