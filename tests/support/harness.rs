//! Inputs shared by the compiler integration tests.

#![allow(unreachable_pub)]

use prism::core::typed::{Elaborated, TypedCore, VerifyEnv};
use prism::core::OpGrades;
use prism::types::CtorInfo;
use prism::{default_roots, interpret_io_on_with_args, with_prelude, Config, DumpPhase};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

// A loop fixture needs the prelude: `while`/`for` desugar to calls to the
// prelude's `repeat_while`/`forever` drivers, so a prelude-free loop does
// not even typecheck.
pub fn typed_from_program(
    src: &str,
) -> (
    TypedCore<Elaborated>,
    VerifyEnv,
    BTreeMap<String, CtorInfo>,
    OpGrades,
) {
    typed_from_source(&prism::driver::with_prelude(src))
}

pub fn typed_from_source(
    src: &str,
) -> (
    TypedCore<Elaborated>,
    VerifyEnv,
    BTreeMap<String, CtorInfo>,
    OpGrades,
) {
    let parsed = prism_syntax::parse::parse(src)
        .expect("fixture parses")
        .program;
    // The embedded stdlib alone: a fixture imports only prelude modules,
    // never a file beside the compiler.
    let roots = [prism::resolve::Root::Embedded(prism::stdlib::STDLIB)];
    let resolved = prism::resolve::resolve_modules_in(parsed, &roots).expect("fixture resolves");
    let program = prism::syntax::desugar::desugar(resolved).expect("fixture desugars");
    let checked = prism::types::check(&program).expect("fixture typechecks");
    let grades = checked.op_grades();
    let ctors = checked.defs.ctors.clone();
    let elaboration = prism::core::elaborate_typed(&program, &checked).expect("fixture elaborates");
    let (_compat, typed, env) = elaboration.into_parts();
    (typed, env, ctors, grades)
}

pub fn fixture_dir(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(path)
}

pub fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

pub const SYNTAX_DIR: &str = "tests/fixtures/syntax";

pub fn syntax_verdict(stem: &str, harness: &str, phase: DumpPhase) -> String {
    let dir = fixture_dir(SYNTAX_DIR);
    let artifact = dir.join(format!("{stem}.{phase}.json"));
    run_harness(&dir.join(harness), &artifact).trim().to_owned()
}

pub fn run_harness(source: &Path, artifact: &Path) -> String {
    let full = with_prelude(&read(source));
    let mut sink = Vec::new();
    interpret_io_on_with_args(
        &full,
        &default_roots(Path::new(env!("CARGO_MANIFEST_DIR"))),
        &mut sink,
        &mut &b""[..],
        &Config::from_env(),
        vec![artifact.display().to_string()],
    )
    .unwrap_or_else(|e| panic!("{} on {}: {e}", source.display(), artifact.display()));
    String::from_utf8(sink).expect("utf8 harness output")
}
