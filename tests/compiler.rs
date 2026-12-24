use std::fs;
use std::path::Path;

fn fixture_stems(dir: &Path, suffix: &str, excluded_prefix: &str) -> Vec<String> {
    let mut stems: Vec<String> = fs::read_dir(dir)
        .expect("fixture dir")
        .filter_map(Result::ok)
        .filter_map(|entry| {
            let name = entry.file_name().into_string().ok()?;
            let stem = name.strip_suffix(suffix)?;
            if stem.starts_with(excluded_prefix) {
                None
            } else {
                Some(stem.to_string())
            }
        })
        .collect();
    stems.sort_unstable();
    stems
}

#[path = "support/harness.rs"]
mod fixtures;
#[path = "support/scratch.rs"]
mod scratch;
#[path = "support/seam.rs"]
mod seam;

#[path = "compiler/alloc_certificate.rs"]
mod alloc_certificate;
#[path = "compiler/arena.rs"]
mod arena;
#[path = "compiler/base_surface.rs"]
mod base_surface;
#[path = "compiler/callable_certificate.rs"]
mod callable_certificate;
#[path = "compiler/convention_split.rs"]
mod convention_split;
#[path = "compiler/core_identity.rs"]
mod core_identity;
#[path = "compiler/cursor.rs"]
mod cursor;
#[path = "compiler/deep_nesting.rs"]
mod deep_nesting;
#[path = "compiler/effect_lower.rs"]
mod effect_lower;
#[path = "compiler/expect.rs"]
mod expect;
#[path = "compiler/fixpoint.rs"]
mod fixpoint;
#[path = "compiler/frontend_fixtures.rs"]
mod frontend_fixtures;
#[path = "compiler/hir_fixture.rs"]
mod hir_fixture;
#[path = "compiler/identity.rs"]
mod identity;
#[path = "compiler/incr.rs"]
mod incr;
#[path = "compiler/linear_certificate.rs"]
mod linear_certificate;
#[path = "compiler/module_graph.rs"]
mod module_graph;
#[path = "compiler/module_interface.rs"]
mod module_interface;
#[path = "compiler/module_queries.rs"]
mod module_queries;
#[path = "compiler/opt.rs"]
mod opt;
#[path = "compiler/optimizer_facts.rs"]
mod optimizer_facts;
#[path = "compiler/parser_compaction_corpus.rs"]
mod parser_compaction_corpus;
#[path = "compiler/parser_parity.rs"]
mod parser_parity;
#[path = "compiler/report_render.rs"]
mod report_render;
#[path = "compiler/resolved_syntax.rs"]
mod resolved_syntax;
#[path = "compiler/session_cache.rs"]
mod session_cache;
#[path = "compiler/source_identity.rs"]
mod source_identity;
#[path = "compiler/stack_certificate.rs"]
mod stack_certificate;
#[path = "compiler/stack_gate.rs"]
mod stack_gate;
#[path = "compiler/stdlib.rs"]
mod stdlib;
#[path = "compiler/store_codec.rs"]
mod store_codec;
#[path = "compiler/store_oracle.rs"]
mod store_oracle;
#[path = "compiler/syntax_compat.rs"]
mod syntax_compat;
#[path = "compiler/syntax_diag.rs"]
mod syntax_diag;
#[path = "compiler/syntax_fixtures.rs"]
mod syntax_fixtures;
#[path = "compiler/syntax_format.rs"]
mod syntax_format;
#[path = "compiler/syntax_layout.rs"]
mod syntax_layout;
#[path = "compiler/syntax_lex.rs"]
mod syntax_lex;
#[path = "compiler/syntax_roundtrip.rs"]
mod syntax_roundtrip;
#[path = "compiler/tc_input_codec.rs"]
mod tc_input_codec;
#[path = "compiler/tc_rejection.rs"]
mod tc_rejection;
#[path = "compiler/typespans.rs"]
mod typespans;

#[test]
fn malformed_declarations_and_literals_are_source_errors() {
    for (name, code) in [
        ("default_lambda", "E7100"),
        ("duplicate", "E6000"),
        ("i64_lower", "E1005"),
        ("instance_capture", "E1022"),
    ] {
        let src = fs::read_to_string(format!(
            "tests/fixtures/programs/unformatted/regressions/{name}.pr"
        ))
        .unwrap();
        let Err(err) = prism::check(&prism::with_prelude(&src)) else {
            panic!("accepted {name}")
        };
        assert_eq!(err.code().to_string(), code, "{name}: {err}");
    }
}
