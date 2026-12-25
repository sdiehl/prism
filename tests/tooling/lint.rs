//! End-to-end `prism lint` output and formatting-invariance tests.
//!
//! The rule that motivates the fixture is the codepoint-scan guard (`L0109`):
//! a recursion that indexes by codepoint re-walks the UTF-8 encoding on every
//! call, so the scan is quadratic in its input. `char_at`/`str_len` are the
//! codepoint family; `byte_at`/`byte_len` are the constant-time answer.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self};

use indoc::indoc;

use crate::support::prism;

const FIXTURE: &str = "tests/fixtures/lint/codepoint_scan.pr";
const FIXTURE_DIR: &str = "tests/fixtures/lint";
const SCAN_CODE: &str = "L0109";
const CODE_KEY: &str = "code";
const MESSAGE_KEY: &str = "message";
const FINDINGS_KEY: &str = "findings";

// Non-canonical sources ensure formatting moves finding offsets.
const MESSY_SCAN: &str = indoc! {r#"
        fn sum_codes(s:String,i:Int):Int=if i==str_len(s) then 0 else char_at(s,i)+sum_codes(s,i+1)
        fn main()=println(sum_codes("HI",0))
    "#};
const MESSY_MAGIC: &str = r"fn area(r:Int):Int=r*r*3
fn main()=println(area(4))
";
const CORPUS: &[(&str, &str)] = &[("scan.pr", MESSY_SCAN), ("magic.pr", MESSY_MAGIC)];

fn temp_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("prism_lint_{name}_{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

// Compare stable rule/message pairs, independent of offsets and walk order.
fn projected_findings(stdout: &str) -> Vec<(String, String)> {
    let report: serde_json::Value =
        serde_json::from_str(stdout).unwrap_or_else(|e| panic!("lint json: {e}\n{stdout}"));
    let mut out: Vec<(String, String)> = report[FINDINGS_KEY]
        .as_array()
        .expect("findings array")
        .iter()
        .map(|f| {
            (
                f[CODE_KEY].as_str().expect("code").to_owned(),
                f[MESSAGE_KEY].as_str().expect("message").to_owned(),
            )
        })
        .collect();
    out.sort();
    out
}

fn lint_json(target: &Path) -> String {
    // Lint exits non-zero when it reports findings; the JSON is on stdout
    // regardless, so the status is expected, not asserted.
    let out = prism()
        .arg("lint")
        .arg("--json")
        .arg(target)
        .output()
        .unwrap();
    String::from_utf8(out.stdout).expect("lint stdout is utf-8")
}

fn fmt_is_canonical(target: &Path) -> bool {
    prism()
        .arg("fmt")
        .arg("--check")
        .arg(target)
        .output()
        .unwrap()
        .status
        .success()
}

/// Pin the machine output for the codepoint-scan fixture.
#[test]
fn codepoint_scan_fixture_machine_output() {
    let stdout = lint_json(Path::new(FIXTURE));
    insta::assert_snapshot!(stdout);
}

/// Reformatting may move offsets but must not change rules or messages.
#[test]
fn lint_findings_are_fmt_invariant() {
    let dir = temp_dir("fmt_invariant");
    for (name, src) in CORPUS {
        fs::write(dir.join(name), src).unwrap();
    }

    assert!(
        !fmt_is_canonical(&dir),
        "the corpus must start non-canonical for the check to have teeth"
    );
    let before = lint_json(&dir);
    assert!(
        !projected_findings(&before).is_empty(),
        "the corpus must produce findings to compare:\n{before}"
    );

    let fmt = prism().arg("fmt").arg(&dir).output().unwrap();
    assert!(fmt.status.success(), "fmt failed: {fmt:?}");
    assert!(
        fmt_is_canonical(&dir),
        "fmt must leave the corpus canonical"
    );

    let after = lint_json(&dir);
    assert_ne!(
        before, after,
        "reformatting must move the byte offsets the report carries"
    );
    assert_eq!(
        projected_findings(&before),
        projected_findings(&after),
        "reformatting must not change which rules fire or what they report"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// The compiled rule package is an accelerator: over the same targets it must
/// print the report the reference interpreter prints, byte for byte.
#[test]
fn native_rules_agree_with_the_interpreter() {
    let dir = temp_dir("executors");
    for (name, src) in CORPUS {
        fs::write(dir.join(name), src).unwrap();
    }
    for fixture in fs::read_dir(FIXTURE_DIR).unwrap() {
        let fixture = fixture.unwrap().path();
        fs::copy(&fixture, dir.join(fixture.file_name().unwrap())).unwrap();
    }
    let run = |executor: &str, format: &[&str]| {
        let out = prism()
            .arg("lint")
            .arg(executor)
            .args(format)
            .arg(&dir)
            .output()
            .unwrap();
        (
            out.status.code(),
            String::from_utf8(out.stdout).expect("lint stdout is utf-8"),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    for format in [&[][..], &["--json"][..]] {
        let (status, interpreted, _) = run("--interpret", format);
        let (native_status, native, stderr) = run("--native", format);
        assert!(
            interpreted.contains(SCAN_CODE),
            "the corpus must produce findings to compare:\n{interpreted}"
        );
        assert_eq!(native, interpreted, "{stderr}");
        assert_eq!(native_status, status, "{stderr}");
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn only_recommend_derivations_that_check() {
    let report = lint_json(Path::new("tests/fixtures/lint/derive.pr"));
    let findings = projected_findings(&report);
    assert_eq!(findings.len(), 2, "{report}");
    assert!(findings
        .iter()
        .any(|(_, msg)| msg.contains("Simple` does not derive Eq, Show")));
    assert!(findings
        .iter()
        .any(|(_, msg)| msg.contains("Partial` does not derive Show")));
}

#[test]
fn package_lint_levels_follow_each_file_and_respect_local_allows() {
    let dir = temp_dir("levels");
    let nested = dir.join("nested");
    let src = nested.join("src");
    fs::create_dir_all(&src).unwrap();
    fs::copy(FIXTURE, dir.join("scan.pr")).unwrap();
    fs::copy(FIXTURE, src.join("scan.pr")).unwrap();
    fs::copy("tests/fixtures/lint/allowed.pr", src.join("allowed.pr")).unwrap();
    fs::write(dir.join("prism.toml"), "[lints.prism]\nL0109 = 'allow'\n").unwrap();
    let manifest = nested.join("prism.toml");
    fs::write(
        &manifest,
        "[lints.prism]\nL0109 = 'warn'\nL0202 = 'allow'\nL0203 = 'deny'\n",
    )
    .unwrap();
    let run = || prism().args(["lint", "--json"]).arg(&dir).output().unwrap();
    let out = run();
    assert!(out.status.success(), "{out:?}");
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["suppressed"], 3);
    assert_eq!(report["findings"].as_array().unwrap().len(), 1);
    assert_eq!(report["findings"][0]["level"], "warn");
    assert_eq!(report["findings"][0]["code"], "L0109");
    fs::write(
        &manifest,
        "[lints.prism]\nL0109 = 'deny'\nL0202 = 'allow'\n",
    )
    .unwrap();
    assert!(!run().status.success());
    for (setting, bad) in [("L9999 = 'allow'", "L9999"), ("L0109 = 'quiet'", "quiet")] {
        fs::write(&manifest, format!("[lints.prism]\n{setting}\n")).unwrap();
        let out = run();
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(bad),
            "{out:?}"
        );
    }
    fs::remove_dir_all(dir).unwrap();
}
