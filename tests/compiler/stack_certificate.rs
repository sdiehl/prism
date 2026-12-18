use std::{fmt::Write, fs, path::PathBuf};

use prism::DumpPhase;
use rstest::rstest;

use crate::scratch::{case_name, fixture_paths};

#[rstest]
fn stack_certificate_accepts_expected_programs(
    #[files("tests/cases/stack_certificate/accept/*.pr")] path: PathBuf,
) {
    let src = fs::read_to_string(&path).unwrap();
    let got = prism::dump(DumpPhase::Core, &src);
    assert!(
        got.is_ok(),
        "bounded-stack certificate unexpectedly rejected `{}`:\n{got:?}",
        path.display()
    );
}

#[rstest]
fn stack_certificate_rejects_expected_programs(
    #[files("tests/cases/stack_certificate/reject/*.pr")] path: PathBuf,
) {
    let src = fs::read_to_string(&path).unwrap();
    let got = prism::dump(DumpPhase::Core, &src);
    assert!(
        got.is_err(),
        "bounded-stack certificate unexpectedly accepted `{}`",
        path.display()
    );
}

#[test]
fn stack_certificate_diagnostics_are_snapshotted() {
    let mut paths = fixture_paths("tests/cases/stack_certificate/reject");
    paths.sort();

    let mut out = String::new();
    for path in paths {
        let src = fs::read_to_string(&path).unwrap();
        out.push_str("=== ");
        out.push_str(&case_name(&path));
        out.push_str(" ===\n");
        writeln!(
            out,
            "{}",
            prism::dump(DumpPhase::Core, &src)
                .expect_err("case must fail the bounded-stack certificate")
        )
        .unwrap();
    }
    insta::with_settings!({
        snapshot_path => "../snapshots",
        prepend_module_to_snapshot => false,
    }, {
        insta::assert_snapshot!("stack_certificate__bounded_stack_diagnostics", out);
    });
}
