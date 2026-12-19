//! Constrain the calling thread so stack regressions cannot hide behind a
//! platform default. Keep the historical depth fixed as policy limits change.
use std::thread;

const KIB: usize = 1024;
const STACK_BYTES: usize = 256 * KIB;
const BASELINE_DEPTH: usize = 2048;
pub(super) const DEPTH: usize = 10 * BASELINE_DEPTH;

pub(super) fn run(f: impl FnOnce() + Send + 'static) {
    thread::Builder::new()
        .stack_size(STACK_BYTES)
        .spawn(f)
        .expect("create bounded-stack worker")
        .join()
        .expect("bounded-stack walk");
}
