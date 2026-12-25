//! Measures the operations the allocation certificate admits with no witness.
//!
//! The admit lists are hand-written, so this runs each entry in a loop at two
//! iteration counts and compares the runtime's allocation totals. Setup cost is
//! the same at both counts and cancels; any difference is a per-use allocation
//! the certificate wrongly promised away.

use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use prism::core::{CoreOp, ALLOCATION_FREE_IO, ALLOCATION_FREE_PRIMITIVES};

use crate::support::{
    cleanup_bin, counter_report, temp_bin, ALLOCATED_BYTES_SUFFIX, ALLOCATED_SUFFIX, ALLOC_STATS,
};

const FIXTURE: &str = include_str!("../fixtures/programs/certificates/allocation_free.pr");
/// The loop with an empty body: the driver's own cost per iteration.
const EMPTY: &str = "empty";
/// A primitive the certificate refuses, measured to show the counters move.
const REFUSED: CoreOp = CoreOp::Addf;
const FEW: u32 = 16;
const MANY: u32 = 4096;
/// The integer operand. The float operands derive from it and the count at
/// run time, so no comparison folds away at compile time.
const OPERAND: u32 = 7;

/// Cells and cell bytes the runtime allocated over one run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Totals {
    cells: i64,
    bytes: i64,
}

fn totals(bin: &Path, name: &str, count: u32) -> Result<Totals, String> {
    let mut child = Command::new(bin)
        .env(ALLOC_STATS, "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{name}: spawn failed: {e}"))?;
    let input = format!("{name}\n{count}\n{OPERAND}\n");
    child
        .stdin
        .take()
        .ok_or_else(|| format!("{name}: no stdin pipe"))?
        .write_all(input.as_bytes())
        .map_err(|e| format!("{name}: write failed: {e}"))?;
    let out = child
        .wait_with_output()
        .map_err(|e| format!("{name}: wait failed: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{name}: no loop in the fixture measures this operation"
        ));
    }
    let stderr = String::from_utf8_lossy(&out.stderr);
    let read = |suffix: &str| {
        counter_report(&stderr, suffix)
            .ok_or_else(|| format!("{name}: no `{suffix}` report in stderr: {stderr:?}"))
    };
    Ok(Totals {
        cells: read(ALLOCATED_SUFFIX)?,
        bytes: read(ALLOCATED_BYTES_SUFFIX)?,
    })
}

/// Whether the totals differ between the two counts.
fn grows(bin: &Path, name: &str) -> Result<bool, String> {
    Ok(totals(bin, name, FEW)? != totals(bin, name, MANY)?)
}

fn faults(bin: &Path, level: &str) -> Vec<String> {
    let mut faults = Vec::new();
    let mut expect = |name: &str, grows_expected: bool, meaning: &str| match grows(bin, name) {
        Ok(found) if found == grows_expected => {}
        Ok(_) => faults.push(format!("{level}: {name}: {meaning}")),
        Err(e) => faults.push(format!("{level}: {e}")),
    };
    expect(
        EMPTY,
        false,
        "the driver allocates per iteration, so nothing here is measured",
    );
    expect(
        REFUSED.hash_tag(),
        true,
        "a refused primitive left the totals unchanged",
    );
    let admitted = ALLOCATION_FREE_PRIMITIVES
        .iter()
        .map(|op| op.hash_tag())
        .chain(ALLOCATION_FREE_IO.iter().map(|op| op.kind()));
    for name in admitted {
        expect(
            name,
            false,
            "admitted as allocation-free, but allocates on every use",
        );
    }
    faults
}

#[test]
fn admitted_operations_allocate_nothing_per_use() {
    crate::support::require_cc();
    let roots = prism::default_roots(Path::new("."));
    let mut faults_found = Vec::new();
    for (level, opt) in crate::LEVELS {
        let bin = temp_bin("allocation_free", level);
        match prism::build_on(FIXTURE, &roots, &bin, &crate::configured(opt, true)) {
            Ok(()) => faults_found.extend(faults(&bin, level)),
            Err(e) => faults_found.push(format!("{level}: build failed: {e}")),
        }
        cleanup_bin(&bin);
    }
    assert!(faults_found.is_empty(), "{}", faults_found.join("\n"));
}
