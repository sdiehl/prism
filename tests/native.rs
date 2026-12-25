//! The native oracles: interpreter parity, effect conventions, fusion,
//! the performance gates, sort selection, the compiler cache, and float and
//! symbol conformance. One target so the corpus links the compiler once.

use prism::error::Error;
use prism::DumpPhase;
use prism::{dump_on, Config, OptLevel, Root};

/// The dump phase rendering the effect plan used by typed lowering.
const EFFECT_PLAN: DumpPhase = DumpPhase::EffectPlan;

fn effect_plan(full: &str, roots: &[Root], cfg: &Config) -> Result<String, Error> {
    dump_on(EFFECT_PLAN, full, roots, cfg)
}

const LEVELS: [(&str, OptLevel); 3] = [
    ("O0", OptLevel::O0),
    ("O1", OptLevel::O1),
    ("O2", OptLevel::O2),
];

fn configured(opt: OptLevel, erasures: bool) -> Config {
    let mut cfg = Config::from_env();
    cfg.update_flags(|flags| flags.opt_level = opt);
    cfg.update_flags(|flags| flags.erasures = erasures);
    cfg.update_flags(|flags| flags.compiler_cache = false);
    cfg.update_flags(|flags| flags.quiet = true);
    cfg
}

mod support;

// Register these shared harness checks once, in the suite that consumes both.
#[test]
fn counter_reports_are_registered() {
    support::counter_reports_are_registered();
}

#[test]
fn interpreter_memo_round_trips() {
    support::interpreter_memo_round_trips();
}

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
#[path = "native/aggregate_abi.rs"]
mod aggregate_abi;
#[path = "native/allocation_free.rs"]
mod allocation_free;

#[path = "native/compiler_cache.rs"]
mod compiler_cache;
#[path = "native/core_input.rs"]
mod core_input;
#[path = "native/effect_convention.rs"]
mod effect_convention;
#[path = "native/finally_parity.rs"]
mod finally_parity;
#[path = "native/float_fmt.rs"]
mod float_fmt;
#[path = "native/float_math_conformance.rs"]
mod float_math_conformance;
#[path = "native/fs_parity.rs"]
mod fs_parity;
#[path = "native/fuse_parity.rs"]
mod fuse_parity;
#[path = "native/gate_cache_identity.rs"]
mod gate_cache_identity;
#[path = "native/net_parity.rs"]
mod net_parity;
#[path = "native/optimizer_baseline.rs"]
mod optimizer_baseline;
#[path = "native/parity.rs"]
mod parity;
#[path = "native/partial_handler_fuzz.rs"]
mod partial_handler_fuzz;
#[path = "native/perf_gate.rs"]
mod perf_gate;
#[path = "native/prepared_prelude.rs"]
mod prepared_prelude;
#[path = "native/proc_parity.rs"]
mod proc_parity;
#[path = "native/recursion_schemes.rs"]
mod recursion_schemes;
#[path = "native/sort_kind.rs"]
mod sort_kind;
#[path = "native/state_placement.rs"]
mod state_placement;
#[path = "native/symbol_namespace.rs"]
mod symbol_namespace;
#[path = "native/tier_cross.rs"]
pub mod tier_cross;
#[path = "native/tier_handler_parity.rs"]
mod tier_handler_parity;
#[path = "native/tier_parity.rs"]
mod tier_parity;
#[path = "native/typed_fuzz.rs"]
mod typed_fuzz;
