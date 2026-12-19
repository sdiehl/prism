//! The checker's rule trace: with a trace file configured, every rule the
//! checker applies appends one line naming the node, the rule, the direction it
//! ran in and the type it settled on. A line is written when its rule completes,
//! so the premises of a rule come before it and the file reads as a derivation
//! in postorder.

use std::fs;

use indoc::indoc;
use prism::{check_on_in, Config};
use serde_json::Value;

use crate::support::TempDir;

const PROGRAM: &str = indoc! {r"
    fn twice(f, x) = f(f(x))

    fn main() =
      let y = twice(\(n) -> n + 1, 2)
      if y > 3 then y else 0
"};

// `twice` first: its two nested calls, each synthesized and then held to the
// type its context wants. Then `main`: the bound call (callee, literal and
// lambda arguments, the lambda last because its domain comes from the others),
// the condition, and both branches.
const TWICE: &str = "Var Var Var Sub Call Sub Call Sub";
const MAIN: &str = "Var Int Sub Var Int Sub Bin Sub Lam Call \
    Var Int Sub Bin Sub Var Sub Int Sub If Let";

#[test]
fn trace_lists_each_rule_as_it_completes() {
    let dir = TempDir::new("frontend", "tc-trace");
    let path = dir.join("trace.jsonl");
    let mut cfg = Config::default();
    cfg.update_flags(|flags| flags.dump_tc_trace = Some(path.clone().into_os_string()));
    check_on_in(PROGRAM, &[], &cfg).expect("the program checks");

    let trace = fs::read_to_string(&path).expect("the trace file is written");
    let steps: Vec<Value> = trace
        .lines()
        .map(|line| serde_json::from_str(line).expect("each line is one JSON object"))
        .collect();
    let rules: Vec<&str> = steps
        .iter()
        .filter_map(|step| step["rule"].as_str())
        .collect();
    assert_eq!(rules.join(" "), format!("{TWICE} {MAIN}"));
    // The lambda argument is checked against the domain `twice` was applied
    // at, and the last rule to complete is the body of `main`.
    let lam = rules
        .iter()
        .position(|rule| *rule == "Lam")
        .map(|at| &steps[at]);
    let lam = lam.expect("one lambda");
    assert_eq!(lam["mode"], "check");
    let lam_ty = lam["type"].as_str().expect("a printed type");
    assert!(lam_ty.starts_with("(Int) -> Int"), "{lam_ty}");
    assert_eq!(
        steps.last().map(|step| &step["type"]),
        Some(&Value::from("Int"))
    );
}
