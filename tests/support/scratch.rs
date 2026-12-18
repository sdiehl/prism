//! Scratch directories and invocations of the compiler binary under test,
//! shared by every test target that drives the command line or a store.

// Each test target compiles this module independently and not every target
// uses every helper.
#![allow(dead_code, unreachable_pub)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

use prism::Config;

/// A fresh directory under the system temporary directory, removed on drop.
/// The name carries the process id, a clock reading and a counter, so tests
/// running in parallel threads or processes never share one.
#[derive(Debug)]
pub struct TempDir {
    path: PathBuf,
}

impl TempDir {
    pub fn new(scope: &str, tag: &str) -> Self {
        static COUNTER: AtomicUsize = AtomicUsize::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let path = env::temp_dir().join(format!(
            "prism-{scope}-{tag}-{}-{nanos}-{n}",
            std::process::id()
        ));
        fs::create_dir_all(&path).unwrap();
        Self { path }
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn join(&self, path: impl AsRef<Path>) -> PathBuf {
        self.path.join(path)
    }

    pub fn store_root(&self) -> PathBuf {
        self.path.join("store")
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// The compiler binary under test.
pub const PRISM: &str = env!("CARGO_BIN_EXE_prism");

/// A command that runs the compiler binary under test.
pub fn prism() -> Command {
    Command::new(PRISM)
}

/// A process's standard output as text.
pub fn stdout_of(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

/// A process's standard error as text.
pub fn stderr_of(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// Fail with the process's standard error unless it exited successfully.
#[track_caller]
pub fn assert_success(output: &Output) {
    assert!(
        output.status.success(),
        "stderr:\n{}\nstdout:\n{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
}

/// Return the output of a command that must succeed.
#[track_caller]
pub fn success_stdout(output: &Output) -> String {
    assert_success(output);
    stdout_of(output)
}

/// Format `src`, asserting that formatting the result again changes nothing.
pub fn idempotent_format(src: &str) -> String {
    let once = prism::format(src).expect("case must parse");
    let twice = prism::format(&once).expect("formatted output must parse");
    assert_eq!(once, twice, "formatter is not idempotent on this case");
    once
}

/// Every Prism source directly inside `dir`.
pub fn fixture_paths(dir: &str) -> Vec<PathBuf> {
    fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "pr"))
        .collect()
}

/// A fixture's file stem as a readable case name.
pub fn case_name(path: &Path) -> String {
    path.file_stem()
        .unwrap()
        .to_string_lossy()
        .replace('_', " ")
}

/// Replace a golden file atomically, so an interrupted run never leaves half of one.
pub fn write_golden(path: &Path, bytes: &str) {
    let tmp = path.with_extension("tmp");
    fs::write(&tmp, bytes).unwrap_or_else(|e| panic!("write {}: {e}", tmp.display()));
    fs::rename(&tmp, path).unwrap_or_else(|e| panic!("rename to {}: {e}", path.display()));
}

/// A quiet configuration that commits to the store at `root`.
pub fn store_cfg(root: PathBuf) -> Config {
    let mut cfg = Config::default();
    cfg.update_flags(|flags| flags.store = true);
    cfg.update_flags(|flags| flags.store_path = Some(root));
    cfg.update_flags(|flags| flags.quiet = true);
    cfg
}

/// The ambient configuration, quiet and with the compiler cache off.
pub fn quiet_cfg() -> Config {
    let mut cfg = Config::from_env();
    cfg.update_flags(|flags| flags.quiet = true);
    cfg.update_flags(|flags| flags.compiler_cache = false);
    cfg
}

/// Copy the directory tree at `src` to `dst`.
pub fn copy_dir(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let target = dst.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), &target).unwrap();
        }
    }
}
