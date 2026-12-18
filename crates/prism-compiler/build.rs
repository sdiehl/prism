use std::{env, fs, path::Path};

// Only sources contributing to pre-optimizer Core can invalidate the prepared prelude.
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
        println!("cargo:rerun-if-changed={}", root.join(dir).display());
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
    println!("cargo:rerun-if-changed=build.rs");

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    println!(
        "cargo:rustc-env=PRISM_FRONT_FINGERPRINT={}",
        front_fingerprint(&root)
    );

    println!(
        "cargo:rustc-env=PRISM_TARGET={}",
        env::var("TARGET").unwrap_or_default()
    );
}
