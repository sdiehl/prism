use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

// Homebrew's LLVM is built with the Z3 solver and zstd compression enabled, so
// `llvm-config --system-libs` hands the linker `-lz3 -lzstd` and the resulting
// binary carries a hard LC_LOAD_DYLIB on both, under the build machine's
// Homebrew prefix. Every user without that exact prefix (no brew, or Intel's
// /usr/local instead of Apple Silicon's /opt/homebrew) then gets a dyld abort
// before main, on `prism --version` as much as on a compile. Nothing in prism
// calls Z3 (the `verify` path spawns a solver as a subprocess and speaks
// SMT-LIB over a pipe; it never links one), and the zstd use is LLVM's own
// compression helper, so both dependencies can be discharged at link time:
// force-load the static zstd archive so those symbols resolve locally, then let
// the linker drop every dylib no symbol is bound to. Z3 goes because it was
// always dead weight, zstd because the archive now satisfies it, and the macOS
// artifact stops depending on the runner's Homebrew tree.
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

// The prepared prelude (`src/driver/prepared.rs`) embeds a table of digests the
// front end computes over the standard library. Whether that table is still
// what this binary would compute is a function of the front end's own sources,
// so the build stamps a fingerprint of them into the binary: every Rust source
// and grammar file under the crates that parse, resolve, check, elaborate, and
// hash a program, plus the lock file that pins their dependencies, framed as
// (path, bytes) pairs in path order under a schema tag. Runtime C, the backend
// crates, tests, packages, and the table file itself (no source extension) are
// outside the set: none of them can move a pre-optimizer Core digest, and
// listing them would only make the table stale on edits that cannot change it.
const FRONT_SOURCE_DIRS: &[&str] = &[
    "src",
    "crates/prism-common/src",
    "crates/prism-syntax/src",
    "crates/prism-core/src",
];
const FRONT_SOURCE_FILES: &[&str] = &["Cargo.lock"];
const FRONT_SOURCE_EXTENSIONS: &[&str] = &["rs", "lalrpop"];
const FRONT_FINGERPRINT_SCHEMA: &[u8] = b"prism-front-fingerprint-v1";

/// Every front-end source file, as package-relative paths with `/` separators
/// in sorted order, so the fold below is the same on every host.
fn front_sources(root: &Path) -> Vec<String> {
    fn walk(dir: &Path, root: &Path, out: &mut Vec<String>) {
        let entries = fs::read_dir(dir).expect("read front-end source directory");
        for entry in entries {
            let path = entry.expect("read front-end source entry").path();
            if path.is_dir() {
                walk(&path, root, out);
                continue;
            }
            let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
            if !FRONT_SOURCE_EXTENSIONS.contains(&ext) {
                continue;
            }
            if let Ok(rel) = path.strip_prefix(root) {
                out.push(rel.to_string_lossy().replace('\\', "/"));
            }
        }
    }
    let mut out = Vec::new();
    for dir in FRONT_SOURCE_DIRS {
        println!("cargo:rerun-if-changed={dir}");
        walk(&root.join(dir), root, &mut out);
    }
    out.extend(FRONT_SOURCE_FILES.iter().map(|f| (*f).to_string()));
    out.sort();
    out.dedup();
    out
}

// Length-prefixed framing, so adjacent fields cannot be re-split.
fn field(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

/// The front-end source fingerprint, registering each hashed file as a rerun
/// trigger so the stamp follows the sources and nothing else.
fn front_fingerprint(root: &Path) -> String {
    let mut hasher = blake3::Hasher::new();
    field(&mut hasher, FRONT_FINGERPRINT_SCHEMA);
    for rel in front_sources(root) {
        let path = root.join(&rel);
        println!("cargo:rerun-if-changed={}", path.display());
        field(&mut hasher, rel.as_bytes());
        field(
            &mut hasher,
            &fs::read(&path).expect("read front-end source"),
        );
    }
    hasher.finalize().to_hex().to_string()
}

fn main() {
    // Beyond env vars and system library paths this script reads exactly the
    // front-end sources listed above, each registered on its own. Any other
    // change in the package (a snapshot accept, a test, the prepared table) does
    // not rerun it, and so does not relink every test binary.
    println!("cargo:rerun-if-changed=build.rs");

    let root = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("cargo manifest directory"));
    println!(
        "cargo:rustc-env=PRISM_FRONT_FINGERPRINT={}",
        front_fingerprint(&root)
    );

    // The target triple for the banner and artifact identity; TARGET is set by
    // cargo for build scripts. The C-toolchain identity lives with the native
    // backend's build script (`crates/prism-native/build.rs`).
    println!(
        "cargo:rustc-env=PRISM_TARGET={}",
        env::var("TARGET").unwrap_or_default()
    );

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
