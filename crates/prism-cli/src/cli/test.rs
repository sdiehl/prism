//! `prism test`: discover, select, and run `test fn` declarations.
//!
//! Thin CLI shell over `crate::testing` (discovery, manifest, harness,
//! runner, events).

use std::path::Path;

use super::CmdResult;
pub use crate::testing::Isolation;

/// The `prism test` invocation options, mirrored from the CLI surface.
///
/// The booleans are independent CLI flags, not a state machine, so the flat set
/// is deliberate (the `Decl`/`DynFlags` precedent).
#[allow(clippy::struct_excessive_bools)]
#[derive(Clone, Debug, Default)]
pub struct TestOptions {
    /// Base seed for generated properties.
    pub seed: Option<u64>,
    /// Zero-based index in the seeded property stream.
    pub case: Option<u32>,
    /// Expected path through the ordered shrink tree.
    pub shrink_path: Option<String>,
    /// Interpreter transition budget per test.
    pub max_steps: Option<usize>,
    /// Substring filter over logical test IDs.
    pub filter: Option<String>,
    /// Match the filter as a complete logical ID.
    pub exact: bool,
    /// Discover and print matching tests without running.
    pub list: bool,
    /// Compile the selected targets without executing.
    pub no_run: bool,
    /// Emit `prism-test-events-v1` newline-delimited JSON.
    pub json: bool,
    /// Show captured output for successful tests too.
    pub show_output: bool,
    /// Make an empty selection a command failure.
    pub fail_if_no_tests: bool,
    /// Run only the tests carrying at least one of these tags.
    pub tags: Vec<String>,
    /// Also write a `JUnit` XML report to this path.
    pub junit: Option<std::path::PathBuf>,
    /// Run the tests in a worker process. `None` runs them in this one.
    pub isolation: Option<Isolation>,
    /// Serve as a worker, skipping this many selected tests.
    pub worker: Option<usize>,
}

/// Run the `prism test` command.
///
/// # Errors
/// Compilation, discovery, or harness failures, and a nonzero summary when any
/// selected test fails.
pub fn test_cmd(file: Option<&Path>, options: &TestOptions, cfg: &crate::Config) -> CmdResult {
    crate::testing::test_cmd(file, options, cfg)
}
