// The filesystem capability has one handler over the host and one over a tree
// in memory, and a program must not be able to tell them apart except by what
// only a disk has. The fixture runs one script under both and says whether the
// two reports agree, and it is itself run through the interpreter and through
// a native binary, which must print the same bytes.
//
// It lives under `examples/fixtures/` for the reason the process fixtures do: a
// program that touches the host's disk and spawns its tools does not belong in
// a sweep diffed on every backend and tier combination. The expected output is
// written out here because what is pinned is a contract: which answer each
// operation earns, in which order a directory is listed, and what a failed
// producer leaves behind.

use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};

use crate::support::{
    build_quiet, check_native_parity, cleanup_bin, interpreted, require_cc, source, temp_bin,
};

const HOST: &str = r#"make ok ()
make-again ok ()
write ok ()
write ok ()
write-dash ok ()
write-spaced ok ()
write-newline ok ()
write-star ok ()
write-hidden ok ()
write-accent ok ()
write-deep ok ()
write-no-parent err missing nope
write-under-file err not-directory src/a.pr
write-over-dir err is-directory src
list ok ["Filesystem.File *", "Filesystem.File -rf", "Filesystem.File .hidden", "Filesystem.File a.pr", "Filesystem.File b.pr", "Filesystem.Directory deep", "Filesystem.File naïve.pr", "Filesystem.File new\nline", "Filesystem.File two words"]
list-missing err missing nope
list-file err not-directory src/a.pr
inspect-file Some(Filesystem.Info { kind = Filesystem.File, size = 3 })
inspect-dir Some(Filesystem.Info { kind = Filesystem.Directory, size = 0 })
inspect-none None
read ok "ay"
read-missing err missing src/zz
read-dir err is-directory src
walk ok ["src/*", "src/-rf", "src/.hidden", "src/a.pr", "src/b.pr", "src/deep/er/x.pr", "src/naïve.pr", "src/new\nline", "src/two words"]
discover ok ["src/a.pr", "src/b.pr", "src/naïve.pr"]
move ok ()
read-moved ok "ay"
move-missing err missing src/a.pr
move-onto-dir err is-directory src/deep
move-dir ok ()
walk ok ["moved/er/x.pr", "src/*", "src/-rf", "src/.hidden", "src/b.pr", "src/naïve.pr", "src/new\nline", "src/two words"]
fresh made true left false
fresh-nested err refused .
fresh-missing err missing nope
remove ok ()
remove-again ok ()
replace ok ()
read-replaced ok "replaced"
replace-no-parent err missing nope
list ok ["Filesystem.File *", "Filesystem.File -rf", "Filesystem.File .hidden", "Filesystem.File b.pr", "Filesystem.File naïve.pr", "Filesystem.File new\nline", "Filesystem.File two words"]
in memory agrees true
linked true
inspect-link Some(Filesystem.Info { kind = Filesystem.Link, size = 0 })
inspect-dangling Some(Filesystem.Info { kind = Filesystem.Link, size = 0 })
list ok ["Filesystem.Link alias", "Filesystem.Link dangling", "Filesystem.Directory kept", "Filesystem.Directory real"]
walk ok ["kept/precious", "real/f.pr"]
remove-real ok ()
kept ok "p"
not replaced: /bin/sh: exited with code 1: ld: symbol not found
previous ok "previous build"
left ok ["Filesystem.File app"]
"#;

/// Builds replacing one output at once.
const WRITERS: [&str; 6] = ["a", "b", "c", "d", "e", "f"];
/// Each writer's payload is one letter doubled this many times: 64 KiB, large
/// enough that a write in place would be seen half done.
const DOUBLINGS: u32 = 16;
/// Replacements each writer makes.
const ROUNDS: u32 = 12;

fn fixture(name: &str) -> PathBuf {
    Path::new("examples/fixtures/fs").join(name)
}

#[test]
fn the_host_and_the_in_memory_tree_agree() {
    require_cc();
    let case = fixture("host.pr");
    let got = interpreted(&source(&case));
    assert_eq!(got, HOST, "interpreted output changed");
    if let Err(e) = check_native_parity(&case, "fs", build_quiet) {
        panic!("{e}");
    }
}

/// A whole output is one letter repeated to the full payload length. Anything
/// else is a file caught between two builds.
fn whole(bytes: &[u8]) -> bool {
    bytes.len() == 1 << DOUBLINGS && bytes.iter().all(|b| *b == bytes[0])
}

fn still_running(writers: &mut [Child]) -> bool {
    writers.iter_mut().any(|w| matches!(w.try_wait(), Ok(None)))
}

/// Several builds of the same output run at once while a reader watches it.
/// Every read sees one build's complete output, every replacement succeeds, and
/// when the last build exits nothing is left beside the output.
#[test]
fn concurrent_replacements_never_tear_the_output() {
    require_cc();
    let bin = temp_bin("fs", "replace");
    build_quiet(&source(&fixture("replace.pr")), &bin).expect("build");
    let dir = std::env::temp_dir().join(format!("prism-fs-{}-replace", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("scratch directory");
    let target = dir.join("app");
    std::fs::write(&target, vec![b'z'; 1 << DOUBLINGS]).expect("previous output");

    let mut writers: Vec<Child> = WRITERS
        .iter()
        .map(|tag| {
            Command::new(&bin)
                .arg(&target)
                .arg(tag)
                .arg(DOUBLINGS.to_string())
                .arg(ROUNDS.to_string())
                .stdout(Stdio::piped())
                .spawn()
                .expect("spawn writer")
        })
        .collect();
    let mut torn = 0_usize;
    while still_running(&mut writers) {
        if !whole(&std::fs::read(&target).expect("the output is always there")) {
            torn += 1;
        }
    }
    let reports: Vec<String> = writers
        .into_iter()
        .map(|w| {
            let out = w.wait_with_output().expect("writer exits");
            String::from_utf8_lossy(&out.stdout).into_owned()
        })
        .collect();
    let last = std::fs::read(&target).expect("final output");
    let left: Vec<_> = std::fs::read_dir(&dir)
        .expect("scratch directory")
        .map(|e| e.expect("entry").file_name())
        .collect();
    let _ = std::fs::remove_dir_all(&dir);
    cleanup_bin(&bin);

    assert_eq!(torn, 0, "a reader saw part of an output");
    assert_eq!(reports, vec!["refused 0\n"; WRITERS.len()]);
    assert!(whole(&last) && last[0] != b'z', "no build's output won");
    assert_eq!(left, ["app"], "staging was left behind");
}
