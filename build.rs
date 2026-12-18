use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

// Homebrew LLVM requests z3 and zstd. Bind zstd statically and drop unused
// dylibs so shipped binaries run without the build machine's Homebrew prefix.
// Prism invokes the solver as a subprocess and never calls its library.
const ZSTD_ARCHIVE_CANDIDATES: &[&str] = &[
    "/opt/homebrew/opt/zstd/lib/libzstd.a",
    "/usr/local/opt/zstd/lib/libzstd.a",
];
const ZSTD_ARCHIVE: &str = "libzstd.a";

/// The static zstd archive to bind against, taken from the well-known Homebrew
/// prefixes and otherwise from whatever prefix `brew` reports.
fn zstd_archive() -> Option<PathBuf> {
    if let Some(hit) = ZSTD_ARCHIVE_CANDIDATES
        .iter()
        .map(Path::new)
        .find(|p| p.exists())
    {
        return Some(hit.to_path_buf());
    }
    let out = Command::new("brew")
        .args(["--prefix", "zstd"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let prefix = String::from_utf8(out.stdout).ok()?;
    let path = Path::new(prefix.trim()).join("lib").join(ZSTD_ARCHIVE);
    path.exists().then_some(path)
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    // See ZSTD_ARCHIVE_CANDIDATES above. ld64 only; ELF linkers already default
    // to --as-needed and the Linux packages declare their LLVM dependency.
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("macos") {
        if let Some(archive) = zstd_archive() {
            println!(
                "cargo:rustc-link-arg-bins=-Wl,-force_load,{}",
                archive.display()
            );
        }
        println!("cargo:rustc-link-arg-bins=-Wl,-dead_strip_dylibs");
    }
}
