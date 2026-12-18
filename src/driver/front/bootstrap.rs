//! Rebuild the syntax worker through the normal frontend using verified
//! native layout streams. The isolated session never publishes a disk entry.
use std::fs;
use std::path::Path;

use serde::Deserialize;

use super::{
    finish_front, front_key_for, load_front_inputs, prepare_loaded_front, FrontRequest,
    RAW_FRONT_QUERY_SCHEMA,
};
use crate::driver::{build_on, dump_on, with_prelude, CompilerSession, Config, DumpPhase};
use crate::lex::{LexSpanned, Token};
use crate::parse::parse_verified;
use crate::resolve::Root;
use crate::stdlib::STDLIB;
use crate::syntax::reflect::splice;

const DIRECTORY: &str = "../../target/bootstrap-mixed";
const ENTRY: &str = "../../benches/syntax_worker.pr";
const MODULES: &[&str] = &["Syntax.Lex", "Syntax.Layout", "Syntax.Parse"];

#[derive(Deserialize)]
struct Stream {
    parse: Vec<Row>,
}

#[derive(Deserialize)]
struct Row {
    span: [usize; 2],
    kind: String,
    value: Option<String>,
}

fn read_stream(dir: &Path, module: &str, source: &str) -> Vec<LexSpanned> {
    let data = fs::read_to_string(dir.join(format!("{module}.json"))).unwrap();
    let expected = dump_on(DumpPhase::SyntaxTokens, source, &[], &Config::default()).unwrap();
    assert!(
        data == expected,
        "{module} source or syntax artifact changed"
    );
    let stream: Stream = serde_json::from_str(&data).unwrap();
    stream
        .parse
        .into_iter()
        .map(|row| {
            let [lo, hi] = row.span;
            let token =
                Token::from_wire(&row.kind, row.value.as_deref()).expect("invalid wire token");
            (lo, token, hi)
        })
        .collect()
}

#[test]
#[ignore = "just bootstrap-build prepares the native worker artifacts"]
fn rebuild_syntax_worker() {
    let dir = Path::new(DIRECTORY);
    let src = with_prelude(&fs::read_to_string(ENTRY).unwrap());
    let roots = [Root::Embedded(STDLIB)];
    let mut cfg = Config::default();
    cfg.update_flags(|flags| {
        flags.quiet = true;
        flags.compiler_cache = false;
    });
    let mut loaded = load_front_inputs(&src, &roots, cfg.flags().query_threads).unwrap();
    for name in MODULES {
        let module = loaded
            .modules
            .iter_mut()
            .find(|m| m.path.join(".") == *name)
            .unwrap();
        let tokens = read_stream(dir, name, &module.source);
        let mut parsed = parse_verified(&module.source, tokens).unwrap();
        splice(&module.source, &parsed.trivia, &mut parsed.program).unwrap();
        module.prog = parsed.program;
    }
    let reference = dump_on(DumpPhase::Llvm, &src, &roots, &cfg).unwrap();
    let session = CompilerSession::new();
    let mixed = cfg.with_session(session.clone());
    let opts = FrontRequest::Full.policy();
    let key = front_key_for(RAW_FRONT_QUERY_SCHEMA, &loaded.raw_digest, &mixed, opts);
    let prepared = prepare_loaded_front(&src, &mixed, opts, loaded.root, loaded.modules).unwrap();
    let checked = finish_front(&src, &mixed, opts, prepared).unwrap();
    session.insert_aliases([key], &checked);
    let llvm = dump_on(DumpPhase::Llvm, &src, &roots, &mixed).unwrap();
    assert!(session.stats().hits > 0 && session.stats().misses == 0);
    assert!(llvm == reference, "mixed frontend changed LLVM");
    fs::write(dir.join("worker.ll"), llvm).unwrap();
    let before = session.stats();
    build_on(&src, &roots, &dir.join("rebuilt"), &mixed).unwrap();
    assert!(session.stats().hits > before.hits && session.stats().misses == 0);
}
