use std::process::Command;

use prism::driver::build_typed_core;

use crate::support::{require_cc, TempDir};

const UNIT: &str = include_str!("../fixtures/interchange/unit.json");

#[test]
fn verified_document_links_without_source() {
    require_cc();
    let work = TempDir::new("core-input", "unit");
    let out = work.join("unit");
    build_typed_core(UNIT.as_bytes(), &out).unwrap();
    let result = Command::new(out).output().unwrap();
    assert!(result.status.success());
    assert!(result.stdout.is_empty());
}

#[test]
fn invalid_document_never_reaches_the_linker() {
    let work = TempDir::new("core-input", "reject");
    let out = work.join("program");
    for (candidate, reason) in [
        (UNIT.replace("main", "helper"), "missing Typed Core main"),
        (UNIT.replacen("Unit", "Int", 1), "verification failed"),
        (
            UNIT.replace("typed-core/1", "typed-core/0"),
            "unsupported typed Core schema",
        ),
    ] {
        let error = build_typed_core(candidate.as_bytes(), &out).unwrap_err();
        assert!(error.to_string().contains(reason), "{error}");
        assert!(!out.exists());
    }
}
