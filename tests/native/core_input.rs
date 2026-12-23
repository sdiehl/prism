use std::process::Command;

use prism::driver::build_typed_core;
use prism::{dump, with_prelude, DumpPhase};
use serde_json::{json, Value};

use crate::support::{corpus, require_cc, TempDir};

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

#[test]
fn lowered_capture_is_a_deterministic_post_ownership_document() {
    let src = with_prelude(include_str!(
        "../fixtures/programs/unformatted/determinism/compose.pr"
    ));
    let phase = "lowered-json".parse::<DumpPhase>().unwrap();
    let first = dump(phase, &src).unwrap();
    let doc: Value = serde_json::from_str(&first).unwrap();
    assert_eq!(doc["format"], "prism-lowered-v1");
    assert_eq!(doc["abi"]["word"], size_of::<u64>());
    assert_eq!(
        doc["abi"]["runtime"]["prism_rc_dec"]["params"],
        json!(["Word"])
    );
    assert!(doc["abi"]["static_cell"].is_u64());
    assert!(doc["abi"]["string_tag"].is_u64());
    assert_eq!(doc["math"]["Sin"], "prism_m_sin");
    assert_eq!(doc["builtins"]["Concat"]["symbol"], "prism_str_concat");
    assert_eq!(doc["builtins"]["DriveEnter"]["retag"], true);
    assert!(doc["core"]["fns"]
        .as_array()
        .unwrap()
        .iter()
        .any(|f| f["name"] == "main"));
    assert!(doc["facts"]["ref_updates"].is_object());
    assert_eq!(first, dump(phase, &src).unwrap());
}

#[test]
fn post_effect_capture_precedes_ownership() {
    let src = with_prelude(include_str!(
        "../fixtures/programs/unformatted/determinism/compose.pr"
    ));
    let phase = "post-effect-json".parse::<DumpPhase>().unwrap();
    let first = dump(phase, &src).unwrap();
    let doc: Value = serde_json::from_str(&first).unwrap();
    assert_eq!(doc["format"], "prism-post-effect-v1");
    assert_eq!(doc["facts"].as_object().unwrap().len(), 1);
    assert!(doc["facts"]["pure"].is_array());
    let body = doc["core"].to_string();
    for op in ["Dup", "Drop", "Reuse", "WithReuse"] {
        assert!(!body.contains(&format!("\"{op}\":")));
    }
    assert_eq!(first, dump(phase, &src).unwrap());
}

#[test]
#[ignore = "export runnable files for external backend parity"]
fn runnable_backend_manifest() {
    let paths = corpus();
    println!("backend-count {}", paths.len());
    for path in paths {
        println!("backend-source {}", path.display());
    }
}
