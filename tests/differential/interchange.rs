//! The elaborator interchange must preserve both witnesses and stored identities.
use std::collections::BTreeMap;
use std::path::Path;

use prism::core::typed::VerifyEnv;
use prism::core::{
    elaborate_typed, fbip::borrow_sigs, fip_keywords, hash_program, typed::interchange,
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
        let meta = hash_meta(&checked, &borrow_sigs(&program), &fip_keywords(&program));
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

fn with_declarations(tokens: &str) -> String {
    UNIT.replace("/1", "/2").replace(
        "\"functions\"",
        &format!("\"declarations\":{tokens},\"functions\""),
    )
}

#[test]
fn typed_interchange_module_checks_recursive_layouts() {
    let tokens = r#"[1,"Chain",1,"a",2,"End",0,"Link",2,"Var","a","Con","Chain",1,"Var","a"]"#;
    let module = with_declarations(tokens);
    let verified = interchange::decode_module(module.as_bytes()).unwrap();
    assert_eq!(verified.constructors["End"].tag, 0);
    assert_eq!(verified.constructors["Link"].tag, 1);
    assert_eq!(verified.constructors["Link"].args.len(), 2);
    assert!(interchange::decode(module.as_bytes(), &VerifyEnv::new()).is_err());
    let product = with_declarations(r#"[1,"Row",0,1,"Row",1,"Tuple",3,"Str","Bool","Float"]"#);
    assert!(interchange::decode_module(product.as_bytes()).is_ok());
    for invalid in [
        product.replace("\"Str\"", "\"Var\",\"free\""),
        module.replace("/2", "/1"),
        module.replace("Link", "End"),
        module.replace("Link", "Null"),
        module.replace("\"Var\",\"a\"", "\"Var\",\"b\""),
        module.replace("\"Con\",\"Chain\"", "\"Con\",\"Absent\""),
        with_declarations(r#"[1,"Bad",0,1,"Make",1,"Con","Bad",1,"Int"]"#),
        with_declarations(r#"[1,"Dup",2,"a","a",1,"Make",0]"#),
        with_declarations(r#"[1,"Box",0,1,"Box",1,"Fun",1,"Int","Empty","Var","a"]"#),
        with_declarations("[0,0]"),
        with_declarations("[[]]"),
    ] {
        assert!(
            interchange::decode_module(invalid.as_bytes()).is_err(),
            "{invalid}"
        );
    }
}

#[test]
fn typed_interchange_checks_callback_fields_and_primitive_containers() {
    let tokens = r#"[1,"Plan",0,1,"Make",2,"Con","Array",1,"Con","Buf",0,"Fun",0,"Extend","Read",1,"Int","Empty","Unit",1,"read","Read",1,"a",0,0,"Var","a"]"#;
    let module = with_declarations(tokens).replace("/2", "/3");
    assert!(interchange::decode_module(module.as_bytes()).is_ok());
    // The ambient IO label needs no declaration, and fixed-width scalars are
    // field types like any other.
    for good in [
        module.replace(r#""Extend","Read",1,"Int""#, r#""Extend","IO",0"#),
        module.replace(r#""Con","Buf",0"#, r#""Tuple",3,"I64","U64","Char""#),
    ] {
        assert!(
            interchange::decode_module(good.as_bytes()).is_ok(),
            "{good}"
        );
    }
    for bad in [
        module.replace(r#""Array",1,"Con","Buf",0"#, r#""Array",0"#),
        module.replace(r#""Buf",0"#, r#""Buf",1,"Int""#),
        module.replace(r#""Extend","Read""#, r#""Extend","Missing""#),
        module.replace(r#""Read",1,"Int""#, r#""Read",0"#),
        module.replace(r#""Int","Empty""#, r#""Var","free","Empty""#),
        module.replace(r#""Empty""#, r#""Var","open""#),
    ] {
        assert!(interchange::decode_module(bad.as_bytes()).is_err(), "{bad}");
    }
}

#[test]
fn typed_interchange_checks_operation_schemes() {
    let tokens =
        r#"[0,2,"get","Cell",1,"s",0,0,"Var","s","put","Cell",1,"s",0,1,"Var","s","Unit"]"#;
    let module = with_declarations(tokens).replace("/2", "/3");
    let checked = interchange::decode_module(module.as_bytes()).unwrap();
    assert_eq!(checked.env.operations().len(), 2);
    for bad in [
        module.replace("/3", "/2"),
        module.replace("get", "put"),
        module.replace("Cell", "IO"),
        module.replace(r#""Var","s""#, r#""Var","t""#),
        module.replace(r#""put","Cell",1,"s",0"#, r#""put","Cell",0,1,"s""#),
        module.replace(r#""get","Cell",1,"s",0"#, r#""get","Cell",1,"s",1,"s""#),
    ] {
        assert!(interchange::decode_module(bad.as_bytes()).is_err(), "{bad}");
    }
}
