//! Prelude name capture: `--warn-prelude-capture`, on by default.
//!
//! Top-level names share one flat namespace, and the prelude opens a set of
//! library names into it unqualified. A user definition of one of those names
//! wins it for the whole file, silently redirecting every unqualified use. The
//! diagnostic names the library symbol that was displaced; `strict` turns the
//! capture into a compile error with its declaration-family E-code.

use std::path::Path;

use prism::{check_validated_on_in, default_roots, with_prelude, Config, Error, WarnDupes};

// Type-check `src` under a capture severity, returning its warning messages
// (or the error a strict run fails with).
fn check(src: &str, mode: WarnDupes) -> Result<Vec<String>, Error> {
    let mut cfg = Config::default();
    cfg.update_flags(|flags| flags.warn_prelude_capture = mode);
    let checked = check_validated_on_in(&with_prelude(src), &default_roots(Path::new(".")), &cfg)?;
    Ok(checked
        .reports
        .warnings
        .iter()
        .map(|w| w.msg.clone())
        .collect())
}

// `count` is opened unqualified by the prelude's `import Data.List (..)`, so a
// top-level definition of it takes the name from the library function.
const CAPTURE: &str = include_str!("../fixtures/programs/unformatted/prelude_capture/capture.pr");

// No prelude-opened name is touched: `tally` is the author's alone.
const NO_CAPTURE: &str =
    include_str!("../fixtures/programs/unformatted/prelude_capture/no_capture.pr");

#[test]
fn capture_names_the_definition_and_the_library_symbol() {
    let msgs = check(CAPTURE, WarnDupes::Warn).expect("program type checks");
    assert!(
        msgs.iter()
            .any(|m| m.contains("`count`") && m.contains("Data.List.count")),
        "expected a capture warning naming both origins, got {msgs:?}"
    );
}

#[test]
fn capture_is_flagged_by_default() {
    let checked = check_validated_on_in(
        &with_prelude(CAPTURE),
        &default_roots(Path::new(".")),
        &Config::default(),
    )
    .expect("program type checks");
    assert!(
        checked
            .reports
            .warnings
            .iter()
            .any(|w| w.msg.contains("Data.List.count")),
        "prelude capture must be flagged by default, got {:?}",
        checked.reports.warnings
    );
}

#[test]
fn a_name_of_your_own_is_not_a_capture() {
    let msgs = check(NO_CAPTURE, WarnDupes::Warn).expect("program type checks");
    assert!(
        !msgs.iter().any(|m| m.contains("the prelude opens")),
        "an unclaimed name must not warn, got {msgs:?}"
    );
}

#[test]
fn off_mode_reports_nothing() {
    let msgs = check(CAPTURE, WarnDupes::Off).expect("program type checks");
    assert!(
        !msgs.iter().any(|m| m.contains("the prelude opens")),
        "off mode must not flag a capture, got {msgs:?}"
    );
}

#[test]
fn strict_mode_fails_with_declaration_code() {
    let err = check(CAPTURE, WarnDupes::Strict).expect_err("strict mode fails the compile");
    assert_eq!(err.code().to_string(), "E6073");
}

#[test]
fn strict_mode_accepts_a_program_that_captures_nothing() {
    check(NO_CAPTURE, WarnDupes::Strict).expect("no capture, so strict mode has nothing to reject");
}

#[test]
fn locals_win_over_opened_names_and_only_shadow_warnings_can_be_silenced() {
    let src = with_prelude(include_str!("../fixtures/programs/decl_order/local_map.pr"));
    let roots = default_roots(Path::new("."));
    let mut cfg = Config::default();
    for enabled in [true, false] {
        cfg.update_flags(|flags| flags.warn_shadowing = enabled);
        let checked = check_validated_on_in(&src, &roots, &cfg).expect("local map is an Int");
        let warnings = &checked.reports.warnings;
        let shadows = warnings
            .iter()
            .filter(|w| w.msg.contains("Data.List.map"))
            .count();
        assert_eq!(shadows, if enabled { 2 } else { 0 }, "{warnings:?}");
        assert!(warnings.iter().any(|w| w.msg.contains("unused binding")));
    }
}
