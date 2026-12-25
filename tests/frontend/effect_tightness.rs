//! The non-tight effect row warning: a closed annotation naming an effect the
//! body never performs. It stays quiet on the two rows a printing function
//! carries, names the module of an imported declaration, and is what
//! `--deny-warnings` turns into a failure.

use std::collections::BTreeMap;
use std::path::Path;

use prism::{check_validated_on_in, default_roots, with_prelude, Config, Error, Root};

const ROOT: &str = include_str!("../fixtures/programs/module_origin/root.pr");

// `twice` declares an effect its body never performs.
const LOOSE_UTIL: &str = "pub fn twice(x : Int) : Int ! {IO} = x + x\n";

const UNPERFORMED: &str = "never performed";

fn roots(util: &str) -> Vec<Root> {
    let mut roots = vec![Root::source_bundle(
        "modules".to_string(),
        BTreeMap::from([("Util".to_string(), util.to_string())]),
    )];
    roots.extend(default_roots(Path::new(".")));
    roots
}

// Each warning's message and the length of the span it points at.
fn check(src: &str, roots: &[Root], cfg: &Config) -> Result<Vec<(String, usize)>, Error> {
    let checked = check_validated_on_in(&with_prelude(src), roots, cfg)?;
    Ok(checked
        .reports
        .warnings
        .iter()
        .map(|w| (w.msg.clone(), w.span.len()))
        .collect())
}

fn unperformed(src: &str) -> Vec<String> {
    check(src, &default_roots(Path::new(".")), &Config::default())
        .expect("program type checks")
        .into_iter()
        .map(|(msg, _)| msg)
        .filter(|m| m.contains(UNPERFORMED))
        .collect()
}

// Printing performs `IO`, or `Output` under a replay driver, so a function meant
// for both programs declares the pair and performs one half in each.
#[test]
fn a_print_row_declares_both_routes() {
    let printing = unperformed("fn noisy() : Unit ! {IO, Output} = println(\"x\")\n");
    assert!(printing.is_empty(), "{printing:?}");
    let silent = unperformed("fn quiet() : Int ! {IO, Output} = 1\n");
    assert_eq!(silent.len(), 2, "neither route is performed: {silent:?}");
}

// A span indexes one file. The warning for an imported declaration carries no
// span to misread against the entry source, and names its module in words.
#[test]
fn an_imported_declaration_is_named_by_module() {
    let warnings = check(ROOT, &roots(LOOSE_UTIL), &Config::default()).expect("program checks");
    let loose: Vec<&(String, usize)> = warnings
        .iter()
        .filter(|(msg, _)| msg.contains(UNPERFORMED))
        .collect();
    let [(msg, span_len)] = loose.as_slice() else {
        panic!("one declaration is loose: {warnings:?}");
    };
    assert!(msg.contains("`twice` of module `Util`"), "{msg}");
    assert_eq!(*span_len, 0, "{msg}");
}

#[test]
fn deny_warnings_fails_a_program_that_warns() {
    let mut cfg = Config::default();
    cfg.update_flags(|flags| flags.deny_warnings = true);
    let err = check(ROOT, &roots(LOOSE_UTIL), &cfg).expect_err("the warning is denied");
    assert!(err.to_string().contains("denied 1 warning"), "{err}");
    let tight = "pub fn twice(x : Int) : Int = x + x\n";
    let clean = check(ROOT, &roots(tight), &cfg).expect("a clean program still checks");
    assert!(clean.is_empty(), "{clean:?}");
}
