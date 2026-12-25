//! The human-facing `report` surface: run the whole pipeline over a source and
//! render every phase (tokens, ast, types, core, fbip, llvm, run) as one text
//! block, plus the shape-digest gate primitive. Split out of the driver so
//! `mod.rs` holds the compile/check entry points and this module holds their
//! rendered pipeline face. Every external path (`prism::report`,
//! `prism::report_on`, `prism::shape_digests_of`) resolves through the re-export
//! in `mod.rs`, so the split is invisible to callers.

use std::{collections::BTreeMap, fmt::Write as _, path::Path};

use crate::core::typed::source_ownership;
use crate::core::{elaborate_typed, pp_core_pretty, typed_verification_error, Digest};
use crate::error::Error;
use crate::eval::{run, Rv};
use crate::lex::lex;
use crate::parse::{parse, ParseResult};
use crate::resolve::{default_roots, Root};
use crate::types::Checked;

#[cfg(feature = "native")]
use crate::core::fbip::borrow_sigs;
#[cfg(feature = "native")]
use crate::core::typed::effect_lower::FinishedLowering;
#[cfg(feature = "native")]
use crate::core::{fip_keywords, hash_program};
#[cfg(feature = "native")]
use prism_native::emit_llvm_with_native_kont_table;

use super::front::{run_front, FrontRequest};
#[cfg(feature = "native")]
use super::identity::{native_kont_table_of, NativeKontIdentityRows};
use super::query::section;
#[cfg(feature = "native")]
use super::query::strip_target;
use super::verify::{fip_check, replayable_check};
#[cfg(feature = "native")]
use super::{finish_lowered, hash_meta, lower_opt};
// The rendered `fbip (rc)` section is not native-gated, so its borrow masks are
// needed on every target.
use super::{frontend, rc_borrow_sigs, Config};

pub(super) fn types_section(checked: &Checked) -> String {
    let mut s = String::new();
    for d in &checked.defs.decls {
        writeln!(s, "{} : {}", d.name, checked.show_sig(d)).unwrap();
    }
    s
}

#[must_use]
pub fn report(src: &str) -> String {
    report_at(src, Path::new("."))
}

#[must_use]
pub fn report_at(src: &str, base: &Path) -> String {
    report_on(src, &default_roots(base), &Config::from_env())
}

/// Like [`report_at`], but against an explicit module search path.
// `cfg` drives the native-only Core/codegen phases; on wasm those are compiled
// out, so it is unused there.
#[cfg_attr(not(feature = "native"), allow(unused_variables))]
#[must_use]
pub fn report_on(src: &str, roots: &[Root], cfg: &Config) -> String {
    // Render a phase failure with the same span-aware ariadne report the CLI
    // shows for `run`/`build`/`check`, so `report` does not degrade to a bare
    // message.
    let render = |e: Error| e.render_plain(src, "<source>");
    let mut out = String::new();
    let tokens = match lex(src) {
        Ok((t, _)) => t,
        Err(e) => return render(e.into()),
    };
    let toks: Vec<String> = tokens.iter().map(|(_, t, _)| format!("{t:?}")).collect();
    section(&mut out, "tokens", &toks.join(" "));

    let ParseResult { program, .. } = match parse(src) {
        Ok(r) => r,
        Err(e) => {
            section(&mut out, "parse", &render(e.into()));
            return out;
        }
    };
    section(&mut out, "ast", &format!("{program:#?}"));

    // Route resolve, test stripping, the logical-contract check, desugar, and
    // typecheck through the one canonical front runner rather than a parallel
    // hand-rolled prefix, so this rendered pipeline cannot drift from a real
    // check. Elaboration and the fip / replayable validators continue below,
    // keeping their own per-phase sections (a checked program whose elaboration
    // later fails still shows its `types` section before the `core (cbpv)` error).
    let (program, checked) = match run_front(src, roots, cfg, FrontRequest::Report) {
        Ok(front) => front.into_program_checked(),
        Err(e) => {
            section(&mut out, "types", &render(e));
            return out;
        }
    };
    section(&mut out, "types", types_section(&checked).trim_end());

    let elaboration = match elaborate_typed(&program, &checked) {
        Ok(elaboration) => elaboration,
        Err(e) => {
            section(&mut out, "core (cbpv)", &render(e));
            return out;
        }
    };
    let (core, typed, verify_env) = elaboration.into_parts();
    section(&mut out, "core (cbpv)", pp_core_pretty(&core).trim_end());

    if let Err(e) = fip_check(&program, &checked, &core, &typed, &verify_env) {
        section(&mut out, "fip", &render(e));
        return out;
    }

    if let Err(e) = replayable_check(&program, &checked) {
        section(&mut out, "replayable", &render(e));
        return out;
    }

    let sigs = match rc_borrow_sigs(&program, &checked, &core, cfg) {
        Ok(sigs) => sigs,
        Err(e) => {
            section(&mut out, "fbip (rc)", &render(e));
            return out;
        }
    };
    #[cfg(feature = "native")]
    let for_lowering = typed.clone();
    match source_ownership(typed, &sigs, &verify_env) {
        Ok(fbip) => section(&mut out, "fbip (rc)", pp_core_pretty(&fbip).trim_end()),
        Err(errors) => {
            let error = typed_verification_error(errors);
            section(&mut out, "fbip (rc)", &render(error));
            return out;
        }
    }

    #[cfg(feature = "native")]
    match lower_opt(
        for_lowering,
        &verify_env,
        &checked.defs.ctors,
        &checked.op_grades(),
        cfg,
    )
    .and_then(|lowered| {
        finish_lowered(lowered, &sigs, cfg).map(FinishedLowering::into_core_and_constructors)
    }) {
        Ok((lowered, ctors)) => {
            // Identity reads the declared masks; the augmented `sigs` above are
            // a reference-count decision and never part of the program's hash.
            let hashes = hash_program(
                &core,
                &hash_meta(&checked, &borrow_sigs(&program), &fip_keywords(&program)),
            );
            match native_kont_table_of(&hashes, roots, cfg, NativeKontIdentityRows::Portable)
                .and_then(|native_kont_table| {
                    emit_llvm_with_native_kont_table(
                        &lowered,
                        &ctors,
                        &native_kont_table,
                        cfg.flags().native_kont_frames,
                    )
                    .map_err(Error::CodegenBackend)
                }) {
                Ok(ir) => section(&mut out, "llvm", strip_target(&ir).trim_end()),
                Err(e) => section(&mut out, "llvm", &format!("(skipped: {e})")),
            }
        }
        Err(e) => section(&mut out, "llvm", &format!("(skipped: {e})")),
    }

    let identity = super::execution::identity_of(src, roots, cfg);
    match run(&core, Some(&identity)) {
        Ok(r) => {
            let outs: Vec<String> = r.out.iter().map(Rv::show).collect();
            section(
                &mut out,
                "run",
                &format!("output: [{}]\nresult: {}", outs.join(", "), r.value.show()),
            );
        }
        Err(e) => section(&mut out, "run", &format!("error: {e}")),
    }
    out
}

/// The structural shape digest of every datatype and effect a source defines
/// (prelude included), keyed by name, full-length.
///
/// This is the format-identity gate primitive: commit the digests a persisted
/// type produces and a later edit that changes the wire layout (a new
/// constructor, a reordered field, a changed component type) moves the digest and
/// fails the committed golden, while a cosmetic edit leaves it untouched. A caller
/// snapshots or asserts on the entries for the types it persists.
///
/// # Errors
/// Fails if `src` does not parse, resolve, or type-check.
pub fn shape_digests_of(src: &str) -> Result<BTreeMap<String, Digest>, Error> {
    let (program, _, _) = frontend(src, &default_roots(Path::new(".")), &Config::from_env())?;
    Ok(crate::core::shape_digests(&program.types, &program.effects))
}
