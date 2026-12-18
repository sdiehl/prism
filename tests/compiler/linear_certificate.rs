use prism::DumpPhase;
use std::fmt::Write;
use std::fs;
use std::path::PathBuf;

use rstest::rstest;

use crate::scratch::{case_name, fixture_paths};

#[rstest]
fn linear_certificate_accepts_expected_programs(
    #[files("tests/cases/linear_certificate/accept/*.pr")] path: PathBuf,
) {
    let src = fs::read_to_string(&path).unwrap();
    let got = prism::dump(DumpPhase::Core, &src);
    assert!(
        got.is_ok(),
        "linearity certificate unexpectedly rejected `{}`:\n{got:?}",
        path.display()
    );
}

#[rstest]
fn linear_certificate_rejects_expected_programs(
    #[files("tests/cases/linear_certificate/reject/*.pr")] path: PathBuf,
) {
    let src = fs::read_to_string(&path).unwrap();
    let got = prism::dump(DumpPhase::Core, &src);
    assert!(
        got.is_err(),
        "linearity certificate unexpectedly accepted `{}`",
        path.display()
    );
}

#[test]
fn linear_certificate_diagnostics_are_snapshotted() {
    let mut paths = fixture_paths("tests/cases/linear_certificate/reject");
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
                .expect_err("case must fail the linearity certificate")
        )
        .unwrap();
    }
    insta::with_settings!({
        snapshot_path => "../snapshots",
        prepend_module_to_snapshot => false,
    }, {
        insta::assert_snapshot!("linear_certificate__linear_diagnostics", out);
    });
}
