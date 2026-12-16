//! End-to-end checks of the configuration profile and its two identities.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use prism::cli::test::TestOptions;
use prism::testing::{run_results, TestStatus};
use prism::Config;
use serde_json::{json, Value};

use crate::support::TempDir;

const SERVICE: &str = "tests/fixtures/config/service.pr";
const LAYERS: &str = "tests/fixtures/config/layers.pr";
const LIMITS: &str = "tests/fixtures/config/limits.pr";

fn invoke(action: &str, selector: &str, options: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_prism"))
        .args(["config", action, selector, "--json"])
        .args(options)
        .output()
        .unwrap()
}

fn record(bytes: &[u8]) -> Value {
    let v: Value = serde_json::from_slice(bytes)
        .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(bytes)));
    assert_eq!(v["schema"], "prism-config-status-v1");
    v
}

fn eval(selector: &str, options: &[&str]) -> (Vec<u8>, Value) {
    let output = invoke("eval", selector, options);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let status = record(&output.stderr);
    assert_eq!(status["kind"], "ConfigEval");
    (output.stdout, status)
}

fn rejected(selector: &str, options: &[&str], code: &str) -> Value {
    let output = invoke("eval", selector, options);
    assert!(!output.status.success(), "{selector}");
    assert!(output.stdout.is_empty());
    let status = record(&output.stderr);
    assert_eq!(status["code"], code, "{status}");
    assert!(status.get("value").is_none() && status.get("kind").is_none());
    status
}

#[test]
fn config_identity_is_independent_of_projection_and_unused_budget() {
    let check = invoke("check", SERVICE, &[]);
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
    let profile = record(&check.stdout);
    assert!(profile.get("value").is_none());
    let (frame, wire) = eval(SERVICE, &[]);
    assert_eq!(profile["recipe"], wire["recipe"]);
    assert_eq!(wire["value"], blake3::hash(&frame).to_hex().as_str());
    let shape = profile["output_shape"].as_str().unwrap();
    assert!(frame
        .windows(shape.len())
        .any(|part| part == shape.as_bytes()));
    let (text, projection) = eval(SERVICE, &["--format", "json", "--max-steps", "100"]);
    assert_eq!(
        serde_json::from_slice::<Value>(&text).unwrap(),
        json!({"port":8080,"replicas":3})
    );
    for key in ["recipe", "value", "steps_consumed", "output_shape"] {
        assert_eq!(wire[key], projection[key]);
    }
    let (same, other) = eval(&format!("{SERVICE}:local_default"), &[]);
    assert_eq!(frame, same);
    assert_eq!(wire["value"], other["value"]);
    assert_ne!(wire["recipe"], other["recipe"]);
}

#[test]
fn config_budget_is_exact_and_check_never_evaluates() {
    let diverges = format!("{SERVICE}:forever");
    let check = invoke("check", &diverges, &[]);
    assert!(check.status.success());
    let recipe = record(&check.stdout)["recipe"].clone();
    let error = "ConfigBudgetExceeded";
    let a = rejected(&diverges, &["--max-steps", "100"], error);
    assert_eq!(a, rejected(&diverges, &["--max-steps", "100"], error));
    assert_eq!(a["recipe"], recipe);
    assert_eq!(a["steps_consumed"], 100);
    assert_eq!(a["stack"].as_array().unwrap().last().unwrap(), "forever");
    let entry = format!("{SERVICE}:fleet");
    let (frame, ok) = eval(&entry, &[]);
    let n = ok["steps_consumed"].as_u64().unwrap();
    assert_eq!(eval(&entry, &["--max-steps", &n.to_string()]).0, frame);
    let short = rejected(&entry, &["--max-steps", &(n - 1).to_string()], error);
    assert_eq!(short["steps_consumed"], n - 1);
    assert_eq!(short["recipe"], ok["recipe"]);
}

#[test]
fn config_rejects_bad_entries_before_execution_and_keeps_wire_independent() {
    for entry in ["noisy", "scale", "absent"] {
        rejected(&format!("{SERVICE}:{entry}"), &[], "ConfigProfileError");
    }
    rejected(&format!("{SERVICE}:broken"), &[], "ConfigEvaluationError");
    let (frame, _) = eval(LIMITS, &[]);
    assert!(!frame.is_empty());
    rejected(LIMITS, &["--format", "json"], "ConfigEncodingError");
    let dir = TempDir::new("config", "invalid");
    let path = dir.join("bad.pr");
    for src in [
        "fn config() = 1",
        "fn config() = \\x -> x",
        "fn config() = []",
        "import Wire (..)\ntype C = C(Int) deriving (Serialize)\nfn config() = C(1)",
        "import Wire (..)\ntype C = C(Int) deriving (Stable)\nfn config() = C(1)",
    ] {
        fs::write(&path, format!("{src}\n")).unwrap();
        rejected(path.to_str().unwrap(), &[], "ConfigProfileError");
    }
}

#[test]
fn config_project_identity_follows_semantics_and_checks_lock() {
    let dir = TempDir::new("config", "project");
    fs::create_dir(dir.join("src")).unwrap();
    fs::copy(
        "tests/projects/prism_test_basic/prism.toml",
        dir.join("prism.toml"),
    )
    .unwrap();
    let entry = dir.join("src/main.pr");
    let helper = dir.join("src/Defaults.pr");
    let path = entry.to_str().unwrap();
    fs::write(&entry,"import Wire (..)\nimport Defaults\ntype C = C(Int) deriving (Serialize, Stable)\nfn config() = C(Defaults.port())\n").unwrap();
    fs::write(&helper, "pub fn port() = 42\n").unwrap();
    let (frame, one) = eval(path, &[]);
    fs::write(&helper, "-- same value\npub fn port() =   42\n").unwrap();
    let (same, two) = eval(dir.path().to_str().unwrap(), &[]);
    assert_eq!(same, frame);
    assert_eq!(one["recipe"], two["recipe"]);
    fs::write(&helper, "pub fn port() = 21 + 21\n").unwrap();
    let (equal, three) = eval(path, &[]);
    assert_eq!(equal, frame);
    assert_ne!(one["recipe"], three["recipe"]);
    fs::write(dir.join("prism.lock"), "malformed").unwrap();
    rejected(path, &[], "ConfigInputError");
}

#[test]
fn config_totality_is_advisory_and_shape_is_part_of_the_frame() {
    let dir = TempDir::new("config", "identity");
    let path = dir.join("service.pr");
    let file = path.to_str().unwrap();
    let source = "import Wire (..)\ntype C = C { a: Int } deriving (Serialize, Stable)\nfn config() = C { a = 1 }\n";
    fs::write(&path, source).unwrap();
    let (original, one) = eval(file, &[]);
    fs::write(&path, source.replace("fn config", "total fn config")).unwrap();
    let (again, two) = eval(file, &["--no-compiler-cache"]);
    assert_eq!(original, again);
    assert_eq!(one["recipe"], two["recipe"]);
    assert_eq!(one["totality_badge"], "no claim");
    assert_eq!(two["totality_badge"], "checked (acyclic)");
    fs::write(&path, source.replace("{ a", "{ b")).unwrap();
    let (_, three) = eval(file, &[]);
    assert_ne!(one["output_shape"], three["output_shape"]);
    assert_ne!(one["value"], three["value"]);
}

#[test]
fn config_rejects_a_forwarded_open_row() {
    let dir = TempDir::new("config", "open");
    let path = dir.join("open.pr");
    fs::write(&path, "fn forward(f : () -> Int ! {| e}) : () -> Int ! {| e} =\n  let _ = f()\n  f\nfn config() = forward(\\() -> 42)\n").unwrap();
    let failure = rejected(path.to_str().unwrap(), &[], "ConfigProfileError");
    assert!(failure["message"]
        .as_str()
        .unwrap()
        .contains("closed empty effect row"));
}

#[test]
fn config_layer_laws_and_finalization() {
    for path in [LAYERS, "examples/lineage_tiles/settings.pr"] {
        let results = run_results(
            Some(Path::new(path)),
            &TestOptions::default(),
            &Config::default(),
        )
        .expect("run layer tests");
        assert!(!results.is_empty(), "no tests in {path}");
        for result in results {
            assert_eq!(result.status, TestStatus::Passed, "{result:?}");
        }
    }
}

#[test]
fn config_layer_order_changes_recipe_but_preserves_frame() {
    let (frame, forward) = eval(LAYERS, &[]);
    let (other, backward) = eval(&format!("{LAYERS}:reversed"), &[]);
    assert_eq!(frame, other);
    assert_eq!(forward["value"], backward["value"]);
    assert_ne!(forward["recipe"], backward["recipe"]);
}
