//! The prepared prelude oracle. The standard-library fingerprint table
//! committed into the binary must be current for this tree, and a native build
//! that answers the fingerprint from it must be byte-identical, with identical
//! definition hashes, to a build that elaborates the standard library itself.

use std::fs;

use prism::{build_on_report, prepared_stdlib_hash, stdlib_hash, with_prelude, Config};

use crate::support::{assert_same_binary, require_cc, TempDir};

/// A slice of the corpus beside the smallest native program: a handler
/// program, effect polymorphism, and a wire law suite, so the comparison
/// crosses every tier the standard-library fingerprint feeds.
const CORPUS_SLICE: &[&str] = &[
    "examples/accum.pr",
    "examples/eff_poly.pr",
    "tests/cases/run/wire_laws.pr",
];

const HELLO: &str = include_str!("../fixtures/programs/shared/print_hello.pr");

const STALE_TABLE: &str =
    "the committed prepared prelude is stale for this tree; run `just prelude`";

/// The route a cold process takes: the prepared table with the compiler cache
/// on over an empty store.
fn prepared_route(tmp: &TempDir) -> Config {
    let mut cfg = Config::default();
    cfg.update_flags(|flags| flags.quiet = true);
    cfg.update_flags(|flags| flags.prepared_prelude = true);
    cfg.update_flags(|flags| flags.compiler_cache = true);
    cfg.update_flags(|flags| flags.store_path = Some(tmp.store_root()));
    cfg
}

/// The oracle: no table and no cache, every fact elaborated in this process.
fn from_scratch_route() -> Config {
    let mut cfg = Config::default();
    cfg.update_flags(|flags| flags.quiet = true);
    cfg.update_flags(|flags| flags.prepared_prelude = false);
    cfg.update_flags(|flags| flags.compiler_cache = false);
    cfg
}

#[test]
fn the_committed_table_is_current_and_names_the_elaborated_fingerprint() {
    let prepared = prepared_stdlib_hash().expect(STALE_TABLE);
    let computed = stdlib_hash().unwrap();
    assert_eq!(prepared.scheme, computed.scheme);
    assert_eq!(prepared.version, computed.version);
    assert_eq!(prepared.root, computed.root);
    assert_eq!(prepared.defs, computed.defs);
    assert_eq!(prepared.shapes, computed.shapes);
    assert_eq!(prepared.classes, computed.classes);
    assert_eq!(prepared.instances, computed.instances);
}

#[test]
fn a_build_answered_from_the_table_matches_the_from_scratch_build() {
    require_cc();
    assert!(prepared_stdlib_hash().is_some(), "{STALE_TABLE}");
    let tmp = TempDir::new("prepared-prelude", "byte-identity");
    let roots = [prism::Root::Embedded(prism::stdlib::STDLIB)];
    let prepared_cfg = prepared_route(&tmp);
    let scratch_cfg = from_scratch_route();

    let mut programs = vec![("hello".to_string(), with_prelude(HELLO))];
    for path in CORPUS_SLICE {
        let name = path.replace('/', "-");
        programs.push((name, with_prelude(&fs::read_to_string(path).unwrap())));
    }
    // The link embeds the output path, so both routes build to one destination
    // and the bytes are read back between them.
    for (name, source) in programs {
        let bin = tmp.join(&name);
        let scratch = build_on_report(&source, &roots, &bin, &scratch_cfg).unwrap();
        let scratch_bytes = fs::read(&bin).unwrap();
        let prepared = build_on_report(&source, &roots, &bin, &prepared_cfg).unwrap();
        let prepared_bytes = fs::read(&bin).unwrap();
        assert!(
            prepared.definition_hashes.is_some() && scratch.definition_hashes.is_some(),
            "{name}: both routes ran the front end"
        );
        assert_eq!(
            prepared.definition_hashes, scratch.definition_hashes,
            "{name}: definition hashes differ between the prepared and from-scratch routes"
        );
        assert_same_binary(
            &format!("{name}: prepared table vs from-scratch standard library"),
            &scratch_bytes,
            &prepared_bytes,
        );
    }
}
