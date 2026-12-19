//! The elaborator interchange must preserve both witnesses and stored identities.
use std::collections::BTreeMap;
use std::path::Path;

use prism::core::typed::VerifyEnv;
use prism::core::{
    elaborate_typed, fbip::borrow_sigs, fip_annots, hash_program, typed::interchange,
};
use prism::driver::{frontend, hash_meta};
use prism::syntax::desugar::desugar;
use prism::Config;
use prism_syntax::parse::parse;

use crate::support;

#[test]
fn typed_interchange_parity_corpus() {
    let paths = support::sharded_corpus();
    assert!(support::corpus_is_sharded() || !paths.is_empty());
    let roots = prism::default_roots(Path::new(env!("CARGO_MANIFEST_DIR")));
    let (errors, passed) = support::parallel_each(&paths, |path| {
        let src = support::source(path);
        let context = |error: &str| format!("{}: {error}", path.display());
        let (program, checked, _) =
            frontend(&src, &roots, &Config::default()).map_err(|e| context(&e.to_string()))?;
        let meta = hash_meta(&checked, &borrow_sigs(&program), &fip_annots(&program));
        // Compare the compatibility tree from the same pre-optimization boundary.
        let (original, typed, env) = elaborate_typed(&program, &checked).unwrap().into_parts();
        let bytes = interchange::encode(&typed, &program).map_err(context)?;
        let decoded = interchange::decode(&bytes, &env).map_err(context)?;
        let ranges: BTreeMap<_, _> = program
            .fns
            .iter()
            .map(|f| (f.name.as_str(), f.span))
            .collect();
        let expected = typed
            .functions()
            .iter()
            .map(|f| ranges.get(f.name().as_str()).copied());
        if !expected.eq(decoded.spans) {
            return Err(context("declaration ranges changed"));
        }
        if decoded.core != typed {
            return Err(context("typed witnesses changed"));
        }
        if interchange::encode(&decoded.core, &program).map_err(context)? != bytes {
            return Err(context("document changed"));
        }
        if hash_program(&original.into_core(), &meta) != hash_program(&decoded.core.erase(), &meta)
        {
            return Err(context("definition hashes changed"));
        }
        Ok(())
    });
    assert!(errors.is_empty(), "{}", errors.join("\n"));
    assert_eq!(passed.len(), paths.len());
    eprintln!("{} typed Core documents verified", passed.len());
}

const MAX_DIAGNOSTIC_BYTES: usize = 100;
const LONG_TAG_BYTES: usize = 100_000;
const UNIT: &str = include_str!("../fixtures/interchange/unit.json");

#[test]
fn typed_interchange_contract() {
    let env = VerifyEnv::new();
    let decoded = interchange::decode(UNIT.as_bytes(), &env).unwrap();
    let program = desugar(
        parse(include_str!("../fixtures/programs/shared/unit_main.pr"))
            .unwrap()
            .program,
    )
    .unwrap();
    assert_eq!(decoded.spans, [Some(program.fns[0].span)]);
    assert_eq!(
        interchange::encode(&decoded.core, &program).unwrap(),
        UNIT.trim().as_bytes()
    );
}

#[test]
fn typed_interchange_rejects_bad_documents() {
    let env = VerifyEnv::new();
    for bad in [
        UNIT.replace("/1", "/2"),
        UNIT.replace("[0,14]", "[14,0]"),
        UNIT.replace("\"span\":[0,14],", ""),
        UNIT.replace("\"Return\"", "[[[]]]"),
        UNIT.replace("Return", "RefNew"),
        UNIT.replace("Return", &"x".repeat(LONG_TAG_BYTES)),
        UNIT.replace("main\",0", "main\",18446744073709551615"),
        UNIT.replace("0]}", "0,0]}"),
        UNIT.replace("0]}", "]}"),
        UNIT.replace("tokens", "unknown"),
        UNIT.replace("0]}", "1]}"),
    ] {
        assert!(
            interchange::decode(bad.as_bytes(), &env).unwrap_err().len() < MAX_DIAGNOSTIC_BYTES
        );
    }
    // Syntactically valid, but a Unit literal cannot witness Int.
    let wrong = UNIT.replace("\"Unit\",\"Unit\"", "\"Int\",\"Unit\"");
    assert_eq!(
        interchange::decode(wrong.as_bytes(), &env).unwrap_err(),
        "typed Core verification failed"
    );
}
