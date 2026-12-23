//! Capture the checked input to a word-ABI emitter. This is a one-way
//! export, never an authority for reconstructing a validated Rust artifact.
use std::collections::{BTreeMap, BTreeSet};

use prism_core::core::builtins::{AbiArg, AbiResult, Builtin, FloatOp};
use prism_core::core::{Core, LoweredCore};
use prism_core::types::CtorInfo;
use serde::Serialize;
use serde_json::{json, Value};

use super::{abi, rt};

const FORMAT: &str = "prism-lowered-v1";

#[derive(Serialize)]
struct Capture<'a> {
    format: &'static str,
    abi: Value,
    builtins: BTreeMap<Builtin, Convention>,
    math: BTreeMap<FloatOp, &'static str>,
    constructors: BTreeMap<&'a str, (usize, usize)>,
    facts: Value,
    core: &'a Core,
}

#[derive(Serialize)]
struct Convention {
    symbol: String,
    inputs: Vec<&'static str>,
    retag: bool,
    consumes: bool,
}

// The ordinary copy path borrows all operands, except at arena exit.
// Do not export emitter-local proofs of uniqueness as calling conventions.
fn convention(op: Builtin) -> Convention {
    let spec = op.abi();
    Convention {
        symbol: op.sym(),
        inputs: (0..op.runtime_arity())
            .map(|i| match spec.arg(i) {
                AbiArg::Immediate => "immediate",
                AbiArg::Raw => "word",
                AbiArg::BoxedFloat => "float",
            })
            .collect(),
        retag: spec.result() == AbiResult::RetagImmediate,
        consumes: op == Builtin::ArenaExit,
    }
}

/// Export the validated program and layout witnesses.
///
/// The portable ABI materializes products and retains ordinary RC walks.
/// Optimization facts are advisory.
///
/// # Errors
/// Returns a serialization error if a Core term cannot be encoded.
pub fn lowered_json(
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
) -> serde_json::Result<String> {
    capture(
        core,
        ctors,
        FORMAT,
        json!({
            "ref_updates": core.ref_updates(),
            "aggregates": core.aggregate_signatures(),
            "ranges": core.entry_ranges(),
            "arena": core.arena_facts(),
        }),
    )
}

/// Export the validated result of effect lowering before ownership insertion.
/// Only source purity is supplied. The consumer computes its own conventions.
///
/// # Errors
/// Returns a serialization error if a Core term cannot be encoded.
pub fn post_effect_json(
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
    pure: &BTreeSet<&str>,
) -> serde_json::Result<String> {
    capture(core, ctors, "prism-post-effect-v1", json!({"pure": pure}))
}

fn capture(
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
    format: &'static str,
    facts: Value,
) -> serde_json::Result<String> {
    let constructors = ctors
        .iter()
        .map(|(name, info)| (name.as_str(), (info.tag, info.args.len())))
        .collect();
    serde_json::to_string(&Capture {
        format,
        abi: json!({
            "word": abi::WORD_BYTES, "header": abi::HDR_BYTES,
            "tag": abi::TAG_OFF, "arity": abi::ARITY_OFF,
            "static_cell": abi::STATIC_CELL, "string_tag": abi::STR_TAG,
            "runtime": &*rt::SIGNATURES,
        }),
        math: FloatOp::ALL
            .iter()
            .copied()
            .filter_map(|op| op.runtime_sym().map(|name| (op, name)))
            .collect(),
        builtins: Builtin::ALL
            .iter()
            .copied()
            .filter(|op| !op.native_deferred())
            .map(|op| (op, convention(op)))
            .collect(),
        constructors,
        facts,
        core,
    })
}
