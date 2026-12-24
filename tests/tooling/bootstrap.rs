use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use prism::driver::{
    bootstrap_inputs, module_inputs, prepared_oracle_core, worker_inputs, worker_surface,
};
use prism::eval::run_io_with_args;
use prism::{default_roots, with_prelude, Config, DumpPhase, OptLevel};
use serde_json::Value;

use crate::support::{assert_success, prism, TempDir};

/// Includes nested quantifiers in a parameter, ascription and constructor.
const PURE_FIXTURE: &str = "tests/fixtures/bootstrap/t1.pr";
const PURE_SUPPORTED: u64 = PURE_TOTAL;
const PURE_TOTAL: u64 = 94;

/// The effect-row fixture and its pinned coverage: operation schemes or label
/// arguments the shadow cannot represent remain explicit, named refusals.
const ROW_FIXTURE: &str = "tests/fixtures/bootstrap/t2.pr";
const ROW_SUPPORTED: u64 = 162;
const ROW_TOTAL: u64 = 163;

const BARE_ROW_LABEL_FIXTURE: &str = "tests/fixtures/bootstrap/t2_bare_row_label.pr";

/// The handler fixture and its pinned coverage. Exhaustive anonymous and named
/// handlers are checked, and partial handlers are checked through operation-use
/// evidence: a walk over the handled body records which operations it is known
/// to perform, and a partial handler discharges an effect exactly when every
/// known use is covered by a clause.
const HANDLER_FIXTURE: &str = "tests/fixtures/bootstrap/t3.pr";
const HANDLER_SUPPORTED: u64 = 299;
const HANDLER_TOTAL: u64 = 299;

/// A byte copy of the pure fixture, in a directory that also defines the two
/// modules the shadow itself imports.
const HOSTILE_FIXTURE: &str = "tests/fixtures/bootstrap/hostile/t1.pr";

/// The report field that legitimately differs between the two copies.
const SOURCE_FIELD: &str = "source";

const LIST: &str = "lib/std/Data/List.pr";
const MAP: &str = "lib/std/Data/Map.pr";

#[test]
fn bootstrap_covers_list_and_map() {
    let list = check(LIST);
    assert_parity(&list, 708, 708);
    assert_eq!(
        scheme(&list, "map"),
        "forall $0 $1 $2. (($0) -> $1 ! {$2}, List($0)) -> List($1) ! {$2}"
    );
    let map = check(MAP);
    assert_parity(&map, 544, 544);
    assert_eq!(
        scheme(&map, "map_insert"),
        "forall $0 $1 $2. ($0, $1, Map($0, $1, $2)) -> Map($0, $1, $2)"
    );
    assert_eq!(
        scheme(&map, "map_empty"),
        "forall $0 $1 $2. Map($0, $1, $2)"
    );
}

// A Rust rejection has no checked tree. Give Prism only the surface document
// and require the refusal to identify the declaration that violated its signature.
#[test]
fn signature_rejections() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let roots = default_roots(&root.join("packages/tc/src"));
    let probe = with_prelude(include_str!("../fixtures/bootstrap/row_probe.pr"));
    let core =
        prepared_oracle_core(&probe, &roots, &Config::default().with_opt(OptLevel::O0)).unwrap();
    for (file, expected) in [
        ("bootstrap/monomorphic", "type mismatch in bad"),
        ("bootstrap/escape", "escaping type in bad"),
        ("bootstrap/unconstrained", "type mismatch in bad"),
        ("signature_rows/narrow", "row mismatch in narrow"),
        ("signature_rows/distinct", "row mismatch in both"),
        ("signature_rows/forward_bad", "row mismatch in wrong"),
        ("signature_rows/mask_bad", "row mismatch in forward"),
        ("signature_rows/holes", "accepted"),
    ] {
        let path = root.join(format!("tests/fixtures/programs/{file}.pr"));
        let source = with_prelude(&fs::read_to_string(path).unwrap());
        let rust = prism::check(&source);
        assert_eq!(rust.is_ok(), expected == "accepted", "{file}");
        if let Err(error) = rust {
            let message = error.to_string();
            if expected.starts_with("row mismatch") {
                assert!(
                    message.contains("row") || message.contains("not declared in annotation"),
                    "{file}: {error}"
                );
            } else {
                assert!(message.contains("type mismatch"), "{file}: {error}");
            }
        }
        let surface = prism::dump(DumpPhase::SurfaceSyntax, &source).unwrap();
        let mut output = Vec::new();
        run_io_with_args(&core, &mut output, &mut &b""[..], vec![surface], None).unwrap();
        assert_eq!(
            String::from_utf8(output).unwrap().trim(),
            expected,
            "{file}"
        );
    }
}

fn assert_compact_packet(pretty: &str, compact: &str) {
    assert!(compact.len() < pretty.len());
    assert!(!compact.contains('\n'));
    assert_eq!(
        serde_json::from_str::<Value>(pretty).unwrap(),
        serde_json::from_str::<Value>(compact).unwrap()
    );
}

#[test]
fn bootstrap_packets_match_independent_dumps() {
    let cfg = Config::default();
    let roots = default_roots(Path::new("."));
    for path in [
        PURE_FIXTURE,
        ROW_FIXTURE,
        HANDLER_FIXTURE,
        "lib/std/Data/List.pr",
    ] {
        let src = with_prelude(&fs::read_to_string(path).unwrap());
        let (_, packet) = bootstrap_inputs(&src, &roots, &cfg, None).unwrap();
        let (_, worker) = worker_inputs(&src, &roots, &cfg, None).unwrap();
        let surface = prism::dump_on(DumpPhase::SurfaceSyntax, &src, &roots, &cfg).unwrap();
        assert_compact_packet(&surface, &worker_surface(&src).unwrap());
        for (phase, actual, compact) in [
            (DumpPhase::TcInput, packet.declarations, worker.declarations),
            (DumpPhase::ResolvedSyntax, packet.resolved, worker.resolved),
        ] {
            assert_compact_packet(&actual, &compact);
            assert_eq!(
                actual,
                prism::dump_on(phase, &src, &roots, &cfg).unwrap(),
                "{path}"
            );
        }
    }
    for owner in ["Arena", "Json"] {
        let src = fs::read_to_string(format!("lib/std/{owner}.pr")).unwrap();
        let client = with_prelude(&format!("import {owner}\n"));
        let (_, packet) = bootstrap_inputs(&client, &roots, &cfg, Some((owner, &src))).unwrap();
        let expected = module_inputs(&client, &roots, &cfg, owner, &src).unwrap();
        assert_eq!(packet.declarations, expected.declarations);
        assert_eq!(packet.resolved, expected.resolved);
        let (_, worker) = worker_inputs(&client, &roots, &cfg, Some((owner, &src))).unwrap();
        assert_compact_packet(&expected.declarations, &worker.declarations);
        assert_compact_packet(&expected.resolved, &worker.resolved);
    }
}

#[test]
fn library_targets_include_private_helpers_and_qualified_types() {
    let output = prism()
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env_remove("PRISM_TOOL_PACKAGES_ROOT")
        .args([
            "bootstrap",
            "check",
            "--json",
            "--library-root",
            "lib/std",
            "lib/std/Arena.pr",
            "lib/std/Json.pr",
        ])
        .output()
        .expect("run library comparison");
    assert_success(&output);
    let reports: [Value; 2] = serde_json::from_slice(&output.stdout).expect("library reports");
    for (report, minimum) in reports.iter().zip([1, 52]) {
        let total = report["coverage"]["total_nodes"].as_u64().unwrap();
        assert_parity(report, total, total);
        assert!(report["facts"].as_array().unwrap().len() >= minimum);
    }
    assert!(scheme(&reports[0], "with_arena").contains("Arena.Alloc"));
    assert!(scheme(&reports[1], "encode_member").contains("Json.Json"));
}

fn check(fixture: &str) -> Value {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let output = prism()
        .current_dir(root)
        .env_remove("PRISM_TOOL_PACKAGES_ROOT")
        .args(["bootstrap", "check", fixture, "--json"])
        .output()
        .expect("run bootstrap check");
    assert!(
        output.status.success(),
        "bootstrap check failed on {fixture}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).expect("bootstrap JSON")
}

// Minimum declaration, node, reference and evidence counts. These inputs
// must also remain fully covered when the library gains new declarations.
const CLASSES: &str = "tests/fixtures/bootstrap/classes.pr";
fn coverage() -> Vec<(&'static str, usize, u64, usize, usize)> {
    include_str!("../fixtures/bootstrap/coverage.tsv")
        .lines()
        .map(|line| {
            let fields: Vec<_> = line.split('\t').collect();
            let [source, decls, nodes, uses, dictionaries] = fields.as_slice() else {
                panic!("invalid coverage row {line}");
            };
            (
                *source,
                decls.parse().unwrap(),
                nodes.parse().unwrap(),
                uses.parse().unwrap(),
                dictionaries.parse().unwrap(),
            )
        })
        .collect()
}

const DECLINES: &str = include_str!("../fixtures/bootstrap/declines.tsv");

/// Compare the complete batch so a removed module, stale exemption, duplicate
/// or change of refusal category also fails. Ignore source order and offsets.
fn declines(batch: &[Value]) -> String {
    let mut rows = Vec::new();
    for report in batch {
        let source = report[SOURCE_FIELD].as_str().unwrap();
        for row in report["unsupported"].as_array().unwrap() {
            let name = row["function"].as_str().unwrap();
            let kind = row["kind"].as_str().unwrap();
            rows.push((source, name, kind));
        }
    }
    rows.sort_unstable();
    let mut text = String::new();
    for (source, name, kind) in rows {
        writeln!(text, "{source}\t{name}\t{kind}").unwrap();
    }
    text
}

// Compare syntax-directed rule applications in tree order. Rust also emits
// checking wrappers around those same nodes, which Prism does not materialize.
fn assert_rules(report: &Value) {
    let source = report["source"].as_str().unwrap();
    let dir = TempDir::new("bootstrap", "rules");
    let trace = dir.path().join("rules.jsonl");
    let output = prism()
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("PRISM_DUMP_TC_TRACE", &trace)
        .args(["dump", "resolved-syntax", source])
        .output()
        .unwrap();
    assert_success(&output);
    let tree: Value = serde_json::from_slice(&output.stdout).unwrap();
    let mut rules = BTreeMap::new();
    for line in fs::read_to_string(trace).unwrap().lines() {
        let entry: Value = serde_json::from_str(line).unwrap();
        let rule = entry["rule"].as_str().unwrap();
        if !matches!(rule, "Sub" | "Forall" | "RowForall") {
            rules.insert(entry["node"].as_u64().unwrap(), rule.to_owned());
        }
    }
    for fact in report["facts"].as_array().unwrap() {
        let name = fact["name"].as_str().unwrap();
        let decl = tree["functions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|d| d["name"] == name)
            .unwrap();
        let mut pending = vec![&decl["body"]];
        let mut actual = fact["rules"].as_array().unwrap().iter();
        while let Some(node) = pending.pop() {
            let id = node["id"].as_u64().unwrap();
            let rule = rules
                .get(&id)
                .unwrap_or_else(|| panic!("{source} {name} missing rule at {id}"));
            assert_eq!(
                actual.next().and_then(Value::as_str),
                Some(rule.as_str()),
                "{source} {name} at {id}"
            );
            if let Some(children) = node["children"].as_array() {
                // The numeric rule checks the signed literal in one step.
                if rule == "Neg"
                    && matches!(children.as_slice(), [n] if n["kind"] == "int" || n["kind"] == "float")
                {
                    continue;
                }
                pending.extend(children.iter().rev());
            }
        }
        assert_eq!(actual.next(), None, "{source} {name} extra rule");
    }
}

#[test]
fn native_checker_reproduces_interpreted_batch() {
    let coverage = coverage();
    assert_eq!(coverage[0].0, CLASSES);
    let reports = |native: bool| {
        let mut cmd = prism();
        cmd.current_dir(env!("CARGO_MANIFEST_DIR"))
            .env_remove("PRISM_TOOL_PACKAGES_ROOT")
            .args(["bootstrap", "check", "--json"]);
        if native {
            cmd.arg("--native");
        }
        let output = cmd
            .args(coverage.iter().map(|row| row.0))
            .args([PURE_FIXTURE, ROW_FIXTURE, HANDLER_FIXTURE, HOSTILE_FIXTURE])
            .output()
            .expect("run bootstrap batch");
        assert_success(&output);
        output.stdout
    };
    let native = reports(true);
    let interpreted = reports(false);
    if native != interpreted {
        let at = native
            .iter()
            .zip(&interpreted)
            .take_while(|(a, b)| a == b)
            .count();
        panic!("native and interpreted reports differ at byte {at}");
    }
    let mut batch: Vec<Value> = serde_json::from_slice(&native).expect("batch JSON");
    // Both modes must also isolate the checker from hostile project modules.
    let mut hostile = batch.pop().expect("hostile copy");
    assert_eq!(hostile[SOURCE_FIELD], HOSTILE_FIXTURE);
    hostile[SOURCE_FIELD] = Value::from(PURE_FIXTURE);
    assert_eq!(hostile, batch[coverage.len()]);
    for report in &batch {
        assert_rules(report);
    }
    assert_eq!(
        declines(&batch),
        DECLINES,
        "unexpected or stale shadow declines"
    );
    for (i, &(source, decls, nodes, uses, dictionaries)) in coverage.iter().enumerate() {
        let report = &batch[i];
        assert_eq!(report["source"], source);
        let total = report["coverage"]["total_nodes"].as_u64().unwrap();
        assert!(total >= nodes, "{source} lost resolved nodes");
        assert_parity(report, total, total);
        let facts = report["facts"].as_array().unwrap();
        assert!(facts.len() >= decls, "{source} lost declarations");
        let refs: Vec<_> = facts
            .iter()
            .flat_map(|f| f["uses"].as_array().unwrap())
            .collect();
        assert!(refs.len() >= uses, "{source} lost binding checks");
        let evidence = refs
            .iter()
            .flat_map(|r| r["dictionaries"].as_array().unwrap())
            .count();
        assert!(evidence >= dictionaries, "{source} lost dispatch sites");
    }
    let fact = |name: &str| {
        batch[0]["facts"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["name"] == name)
            .unwrap()
    };
    assert_eq!(
        fact("concrete")["uses"][0]["dictionaries"][0],
        "Global(measureOption, [Global(measureInt, [])])"
    );
    assert_eq!(
        fact("superclass")["uses"][0]["dictionaries"][0],
        "Super(Param(0), Precise, 0)"
    );
    assert_eq!(fact("combined")["constraints"][1], "Measure($1)");
    assert_eq!(fact("combined")["uses"][0]["dictionaries"][0], "Param(1)");
    assert_eq!(fact("sum_measures")["uses"][0]["target"], "Data.List.foldl");
    assert_eq!(fact("separate")["uses"][0]["target"], "Left.keep");
    assert_eq!(fact("separate")["uses"][2]["target"], "Right.keep");
    let shadow = fact("shadow")["uses"].as_array().unwrap();
    assert_eq!(
        shadow
            .iter()
            .map(|r| r["target"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["measure", "#0", "#1", "#2", "#1"]
    );
}

/// The report's shape, its parity verdict, and the contract it speaks, checked
/// the same way for every fixture.
fn assert_parity(report: &Value, supported: u64, total: u64) {
    assert_eq!(report["schema"], "prism-bootstrap-check-v2");
    assert_eq!(
        report["scheme_contract"],
        prism::SCHEME_CANON_CONTRACT.as_str()
    );
    assert_eq!(report["authority"], "rust");
    assert_eq!(report["shadow"], "prism-t1");
    assert_eq!(report["status"], "parity");
    assert!(report["first_divergence"].is_null());
    assert_eq!(
        report["coverage"]["supported_nodes"].as_u64(),
        Some(supported)
    );
    assert_eq!(report["coverage"]["total_nodes"].as_u64(), Some(total));
    let rows = report["unsupported"].as_array().expect("unsupported");
    if rows.is_empty() {
        assert_eq!(supported, total);
    } else {
        assert!(supported < total);
    }
    let facts = report["facts"].as_array().expect("facts");
    assert!(facts
        .iter()
        .all(|fact| fact["agrees"].as_bool() == Some(true)));
    for fact in facts {
        assert_eq!(fact["rust"], fact["prism"]);
    }
}

#[test]
fn bootstrap_check_reports_parity_and_coverage() {
    let report = check(PURE_FIXTURE);
    assert_parity(&report, PURE_SUPPORTED, PURE_TOTAL);
    // A written type variable is one of the declaration's quantifiers, so the
    // canonical spelling places it by position rather than by the name it was
    // written with.
    assert_eq!(scheme(&report, "ident"), "forall $0. ($0) -> $0");
    assert_eq!(
        scheme(&report, "swap"),
        "forall $0 $1. (($0, $1)) -> ($1, $0)"
    );
    assert_eq!(
        scheme(&report, "use_fn"),
        "forall $0 $1. (($0) -> $1, $0) -> $1"
    );
    // The written variable occurs first even though the solver generalizes it last.
    assert_eq!(
        scheme(&report, "mixed_pair"),
        "forall $0 $1. ($0, $1) -> ($0, $1)"
    );
    // `z` is encountered before `a`, despite sorting after it.
    assert_eq!(
        scheme(&report, "written_order"),
        "forall $0 $1. ($0, $1) -> ($0, $1)"
    );
    // The alias cannot escape the parameter's monomorphic class, while an
    // independently owned local identity remains polymorphic.
    assert_eq!(scheme(&report, "leaked"), "(Bool) -> Int");
    assert_eq!(scheme(&report, "kept_poly"), "(Int) -> (Int, Bool)");
    assert_eq!(scheme(&report, "duplicate"), "forall $0. ($0) -> ($0, $0)");
}

/// Effect rows are checked, not skipped: the shadow infers what a declaration
/// performs and agrees with the authority on the spelling.
#[test]
fn bootstrap_check_agrees_on_effect_rows() {
    let report = check(ROW_FIXTURE);
    assert_parity(&report, ROW_SUPPORTED, ROW_TOTAL);
    // The row is what is under test, so pin the spellings that carry one: an
    // annotation narrowed to what the body performs, a row inferred without an
    // annotation, and a body that performs nothing staying pure.
    assert_eq!(scheme(&report, "wider"), "() -> Int ! {Tick}");
    assert_eq!(scheme(&report, "inferred"), "(Int) -> Int ! {Tick}");
    assert_eq!(scheme(&report, "still_pure"), "(Int) -> Int");
    assert_eq!(scheme(&report, "both"), "(Int) -> Unit ! {Say, Tick}");
    // An effect applied to a type argument, which is where a row stops being a
    // set of names: the argument is written here, inferred and quantified in
    // `borrowed`, and positional in `use_pair`, where `Pair(Int, Bool)` is what
    // makes `left` the one that answers with an `Int`.
    assert_eq!(scheme(&report, "later"), "() -> Int ! {Cell(Int)}");
    assert_eq!(
        scheme(&report, "callback_cell"),
        "forall $0. (() -> Unit ! {$0}) -> Unit ! {Cell(() -> Unit ! {$0})}"
    );
    assert_eq!(
        scheme(&report, "borrowed"),
        "forall $0. () -> $0 ! {Cell($0)}"
    );
    assert_eq!(
        scheme(&report, "marked"),
        "forall $0. () -> Unit ! {Mark($0)}"
    );
    assert_eq!(scheme(&report, "unmarked"), "() -> Unit");
    assert_eq!(
        scheme(&report, "nat_label"),
        "() -> Unit ! {Mark(Sized(3))}"
    );
    assert_eq!(
        scheme(&report, "use_pair"),
        "() -> (Bool, Int) ! {Pair(Int, Bool)}"
    );
    assert_eq!(
        scheme(&report, "borrowed_pair"),
        "forall $0 $1. () -> ($0, $1) ! {Pair($1, $0)}"
    );
    assert_eq!(
        scheme(&report, "ticked_cell"),
        "() -> Int ! {Cell(Int), Tick}"
    );
    assert_eq!(scheme(&report, "make_runner"), "() -> Runner({})");
    assert_eq!(scheme(&report, "make_task"), "() -> Task({})");
    assert_eq!(
        scheme(&report, "task_id"),
        "forall $0. (Task({$0})) -> Task({$0})"
    );
    assert_eq!(scheme(&report, "launch_tick"), "() -> Unit ! {Launch}");
    assert_eq!(scheme(&report, "nested_open"), "() -> Unit");
    assert_eq!(scheme(&report, "annotated_open"), "() -> Unit");
    assert_eq!(scheme(&report, "strays"), "() -> Int ! {Loose(Int)}");
    assert_eq!(scheme(&report, "run_pure"), "() -> Int ! {Run}");
    assert_eq!(scheme(&report, "holds"), "() -> Unit ! {Loose(Int)}");
    // Written row variables are branded after inference. One spelling shares
    // within a declaration, different spellings and declarations stay fresh,
    // and widening can add body effects before that brand becomes rigid.
    assert_eq!(
        scheme(&report, "relay"),
        "forall $0 $1 $2. (($0) -> $1 ! {Tick, $2}, $0) -> $1 ! {Tick, $2}"
    );
    assert_eq!(
        scheme(&report, "relay2"),
        "forall $0 $1 $2. ($0, ($0) -> $1 ! {$2}) -> $1 ! {$2}"
    );
    assert_eq!(
        scheme(&report, "two_rows"),
        "forall $0 $1. ((Int) -> Int ! {$0}, (Bool) -> Bool ! {$1}) -> \
         ((Int) -> Int ! {$0}, (Bool) -> Bool ! {$1})"
    );
    let same_row = "forall $0. ((Int) -> Int ! {$0}, Int) -> Int ! {$0}";
    assert_eq!(scheme(&report, "same_row_one"), same_row);
    assert_eq!(scheme(&report, "same_row_two"), same_row);
    assert_eq!(
        scheme(&report, "widened"),
        "forall $0. ((Int) -> Int ! {Say, Tick, $0}, Int) -> Int ! {Say, Tick, $0}"
    );
    // The unused callback tail is hidden only from display. Passing an
    // effectful callback still instantiates the structural row binder.
    assert_eq!(scheme(&report, "no_call"), "(() -> Unit) -> Unit ! {Tick}");
    assert_eq!(scheme(&report, "no_call_effectful"), "() -> Unit ! {Tick}");
    assert_eq!(
        scheme(&report, "shifted"),
        "forall $0 $1 $2. (() -> Unit, ($0) -> $1 ! {$2}, $0) -> $1 ! {$2}"
    );
}

/// A lowercase row name in label position is not an implicit open tail. The
/// compiler must reject it before the bootstrap shadow is asked for evidence.
#[test]
fn bootstrap_open_row_requires_tail_syntax() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let output = prism()
        .current_dir(root)
        .env_remove("PRISM_TOOL_PACKAGES_ROOT")
        .args(["check", BARE_ROW_LABEL_FIXTURE])
        .output()
        .expect("check bare row label fixture");
    assert!(
        !output.status.success(),
        "bare row label unexpectedly checked"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("[E5001]") && stderr.contains("unknown effect `e`"),
        "unexpected diagnostic for bare row label:\n{stderr}"
    );
}

/// Handlers are checked, not skipped: installing one subtracts the effects its
/// clauses cover from the row, and only what survives is still performed.
#[test]
fn bootstrap_check_agrees_on_handlers() {
    let report = check(HANDLER_FIXTURE);
    assert_parity(&report, HANDLER_SUPPORTED, HANDLER_TOTAL);
    // Discharge is what is under test, so pin the spellings that turn on it: a
    // handled effect leaving the row entirely, an unhandled one staying in it,
    // and a clause's own effects landing where the handler is installed.
    assert_eq!(scheme(&report, "discharged"), "() -> Int");
    assert_eq!(scheme(&report, "nested"), "() -> Int");
    assert_eq!(scheme(&report, "leftover"), "() -> Unit ! {Say}");
    assert_eq!(scheme(&report, "clause_performs"), "() -> Int ! {Say}");
    assert_eq!(scheme(&report, "named_instance"), "() -> Int");
    assert_eq!(scheme(&report, "applied_handler"), "forall $0. ($0) -> $0");
    assert_eq!(
        scheme(&report, "function_valued_handler"),
        "(() -> Int ! {Cell(Int)}) -> Int"
    );
    assert_eq!(scheme(&report, "nested_applied_scope"), "() -> String");
    assert_eq!(scheme(&report, "named_consistent"), "() -> Int");
    assert_eq!(
        scheme(&report, "named_ambient"),
        "() -> (Int, String) ! {Cell(String)}"
    );
    // Partial discharge turns on operation-use evidence, so pin all three
    // sides of the rule: a use its clauses do not cover retains the effect, a
    // covered use discharges it, and a use hidden behind a declared row is
    // opaque and retains it.
    assert_eq!(scheme(&report, "partial_cover"), "() -> Int ! {Store}");
    assert_eq!(scheme(&report, "partial_covered"), "() -> Int");
    assert_eq!(scheme(&report, "partial_opaque"), "() -> Int ! {Store}");
    assert_eq!(scheme(&report, "named_operation_shadow"), "() -> Int");
    assert_eq!(
        scheme(&report, "anonymous_outer_operation_shadow"),
        "() -> Unit"
    );
    assert_eq!(scheme(&report, "named_outer_operation_shadow"), "() -> Int");
    assert_eq!(scheme(&report, "named_explicit_instance"), "() -> Int");
}

/// The compiler, not the checked project, chooses the shadow that judges it.
///
/// Module resolution is first-hit and a source directory root precedes the
/// embedded standard library, so a target that defines `Tc` or `Syntax.Codec`
/// would supply the shadow's own checker and decoder if the shadow resolved
/// against the target's search path. The same program checked with those
/// modules present and absent must produce the same report.
#[test]
fn bootstrap_shadow_ignores_target_modules_named_like_its_own() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    assert_eq!(
        fs::read(root.join(PURE_FIXTURE)).expect("pure fixture"),
        fs::read(root.join(HOSTILE_FIXTURE)).expect("hostile fixture"),
        "the hostile copy must stay a byte copy of {PURE_FIXTURE}, or the two \
         reports differ for an uninteresting reason"
    );

    let mut hostile = check(HOSTILE_FIXTURE);
    assert_parity(&hostile, PURE_SUPPORTED, PURE_TOTAL);

    // Everything but the file it was run on is identical, so no field of the
    // verdict can drift with a module the target happened to define.
    let mut pure = check(PURE_FIXTURE);
    for report in [&mut pure, &mut hostile] {
        report
            .as_object_mut()
            .expect("report object")
            .remove(SOURCE_FIELD);
    }
    assert_eq!(pure, hostile);
}

/// The authority's spelling for one declaration of a report.
fn scheme(report: &Value, name: &str) -> String {
    report["facts"]
        .as_array()
        .expect("facts")
        .iter()
        .find(|fact| fact["name"] == name)
        .and_then(|fact| fact["rust"].as_str())
        .unwrap_or_else(|| panic!("no fact for {name}"))
        .to_owned()
}

#[test]
fn checked_fixtures_build_verified_core() {
    const ADJACENT: &str = "tests/fixtures/language/soundness/adjacent_partials.pr";
    fn visit(path: &Path) {
        for entry in fs::read_dir(path).unwrap() {
            let file = entry.unwrap().path();
            if file.is_dir() {
                visit(&file);
            } else if file.extension().is_some_and(|ext| ext == "pr") {
                let src = prism::with_prelude(&fs::read_to_string(&file).unwrap());
                let checked = prism::check(&src);
                if checked.is_ok()
                    || matches!(
                        file.to_str(),
                        Some(PURE_FIXTURE | ROW_FIXTURE | HANDLER_FIXTURE | ADJACENT)
                    )
                {
                    checked.unwrap_or_else(|err| panic!("{}: {err}", file.display()));
                    prism::dump(prism::DumpPhase::Core, &src)
                        .unwrap_or_else(|err| panic!("{}: {err}", file.display()));
                }
            }
        }
    }
    visit(Path::new("tests/fixtures/bootstrap"));
    visit(Path::new("tests/fixtures/language"));
}
