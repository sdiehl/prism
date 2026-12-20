use std::collections::BTreeSet;

use crate::core::opt::{dump_core, next_dump_run, validate};
use crate::core::typed::specialize::ho_specialize as ho_specialize_typed;
use crate::core::typed::specialize::specialize as specialize_typed;
use crate::core::typed::{
    cse_checked, erase_newtypes as erase_newtypes_typed, exact_size as exact_size_typed,
    fuse as fuse_typed, inline as inline_typed, simplify as simplify_typed, uniquify,
    VerifiedStage,
};
use crate::core::{
    lint_core, typed_verification_error, Core, CorePass, PassStage, PassStats, TypedCore,
    TypedCorePhase, VerifyEnv,
};
use crate::error::Error;
use crate::flags::{CheckedPass, DynFlags, PassFuel, Proposal};
use crate::sym::Sym;

use super::config::OptimizerDiagnostics;
use super::Config;

// The front result may have come from a session cache. Recover its
// deterministic charge without spending or reporting the same passes twice.
pub(super) fn lowering_flags(cfg: &Config) -> DynFlags {
    let mut flags = cfg.flags().clone();
    flags.quiet = true;
    if let Some(left) = &mut flags.pass_fuel.0 {
        let pre = cfg
            .optimization_plan()
            .passes(PassStage::PreLowering, cfg.optimizer_options());
        *left = left.saturating_sub(pre.len());
    }
    flags
}

// Run one stage of the optimization pipeline over typed Core: verify the input,
// run each pass in order, and verify after every pass. The whole stage runs
// in-process with no durable cache: the pass work itself is tens of
// milliseconds on the full stdlib closure, so any per-definition cache has to
// beat that bar before it earns its lookups and writes back.
pub(super) fn run_typed_opt_queries<P: TypedCorePhase>(
    typed: TypedCore<P>,
    env: &VerifyEnv,
    newtype_ctors: &BTreeSet<Sym>,
    stage: PassStage,
    cfg: &Config,
    mut fuel: PassFuel,
) -> Result<(TypedCore<P>, usize), Error> {
    let passes = cfg
        .optimization_plan()
        .passes(stage, cfg.optimizer_options());
    let admitted = passes
        .iter()
        .take_while(|pass| fuel.spend(pass.name()))
        .count();
    let passes = &passes[..admitted];
    let diagnostics = cfg.optimizer_diagnostics();
    run_typed_stage_plain(typed, env, newtype_ctors, stage, passes, &diagnostics)
}

// Whole-program passes in order, with the diagnostic switches served from the
// erased view exactly as the erased pipeline served them (same dump labels and
// ordinals, same lint panic, same tick report).
fn run_typed_stage_plain<P: TypedCorePhase>(
    typed: TypedCore<P>,
    env: &VerifyEnv,
    newtype_ctors: &BTreeSet<Sym>,
    stage: PassStage,
    passes: &[CorePass],
    diagnostics: &OptimizerDiagnostics,
) -> Result<(TypedCore<P>, usize), Error> {
    let mut current = VerifiedStage::check(uniquify(typed.into_unchecked()), env)
        .map_err(typed_verification_error)?;
    let lint = |core: &Core, after: &str| {
        if diagnostics.core_lint {
            if let Err(errs) = lint_core(core, stage) {
                panic!(
                    "PRISM_CORE_LINT: ill-formed Core after {after}:\n{}",
                    errs.join("\n")
                );
            }
        }
    };
    let dump_sink = diagnostics.dump_core.clone();
    let dump_run = next_dump_run();
    let mut ord = 0;
    let mut stats = PassStats::default();
    let mut refusals = 0;
    let verify = diagnostics.verify_opt && stage == PassStage::Late;
    let inspect = dump_sink.is_some() || diagnostics.core_lint || verify;
    let mut previous = None;
    if inspect {
        let erased = current.core().clone().erase();
        if let Some(sink) = &dump_sink {
            dump_core(sink, dump_run, ord, "input", &erased);
            ord += 1;
        }
        lint(&erased, "<input>");
        if verify {
            previous = Some(erased);
        }
    }
    for &pass in passes {
        reject_off_stage(pass, stage)?;
        let (next, ticks) =
            run_typed_pass(pass, current, newtype_ctors, diagnostics, &mut refusals)?;
        stats.record(pass.name(), ticks);
        if inspect {
            let erased = next.core().clone().erase();
            lint(&erased, pass.name());
            if let Some(before) = &previous {
                validate::verify(pass, passes, before, &erased)
                    .map_err(Error::InternalInvariant)?;
            }
            if let Some(sink) = &dump_sink {
                dump_core(sink, dump_run, ord, pass.name(), &erased);
                ord += 1;
            }
            if verify {
                previous = Some(erased);
            }
        }
        current = next;
    }
    if diagnostics.opt_stats {
        eprint!("{}", stats.report());
    }
    Ok((current.into_core(), refusals))
}

// A pass outside its stage is a driver routing bug, never a user error.
fn reject_off_stage(pass: CorePass, stage: PassStage) -> Result<(), Error> {
    if pass.stage() == stage {
        Ok(())
    } else {
        Err(Error::InternalInvariant(format!(
            "typed optimizer stage runner rejected {}",
            pass.name()
        )))
    }
}

fn run_typed_pass<'a, P: TypedCorePhase>(
    pass: CorePass,
    stage: VerifiedStage<'a, P>,
    newtype_ctors: &BTreeSet<Sym>,
    diagnostics: &OptimizerDiagnostics,
    refusals: &mut usize,
) -> Result<(VerifiedStage<'a, P>, u64), Error> {
    let env = stage.env();
    let (next, ticks) = match pass {
        // A fusion can introduce mutually dependent helpers. Discard the
        // entire proposal together if its independent check fails.
        CorePass::Fuse if diagnostics.fusion != Proposal::Strict => {
            if diagnostics.fusion == Proposal::Disable {
                return Ok((stage, 0));
            }
            let (draft, stats) = fuse_typed(stage.core().clone());
            let force = diagnostics.fusion == Proposal::Refuse && stats.ticks() != 0;
            let Ok(next) = VerifiedStage::check(draft.for_check(CheckedPass::Fusion, force), env)
            else {
                *refusals += 1;
                return Ok((stage, 0));
            };
            return Ok((next, stats.ticks()));
        }
        CorePass::Fuse => {
            let (next, stats) = fuse_typed(stage.into_core());
            (next, stats.ticks())
        }
        CorePass::Specialize => {
            let (next, stats) = specialize_typed(stage.into_core()).map_err(Error::from)?;
            (next, stats.ticks())
        }
        CorePass::HoSpecialize => {
            let (next, stats) = ho_specialize_typed(stage.into_core(), diagnostics.opt_stats)
                .map_err(Error::from)?;
            (next, stats.ticks())
        }
        CorePass::ExactSize => {
            let (next, stats) = exact_size_typed(stage.into_core());
            (next, stats.ticks())
        }
        CorePass::Inline => {
            let (next, stats) = inline_typed(stage.into_core());
            (next, stats.ticks())
        }
        CorePass::EraseNewtypes => {
            let (next, stats) =
                erase_newtypes_typed(stage.into_core().into_unchecked(), newtype_ctors, env);
            (next, stats.ticks())
        }
        CorePass::Simplify => {
            let (next, stats) =
                simplify_typed(stage.into_core().into_unchecked()).map_err(Error::from)?;
            (next, stats.ticks())
        }
        CorePass::Cse => {
            let (edits, stats) = cse_checked(stage);
            return Ok((
                edits.verify().map_err(typed_verification_error)?,
                stats.ticks(),
            ));
        }
    };
    Ok((
        VerifiedStage::check(next, env).map_err(typed_verification_error)?,
        ticks,
    ))
}

// The single predicate for "may this build read or write the durable store".
// The module interface cache and the native backend caches consult it, so the
// wasm carve-out and the flag logic live in exactly one place.
//
// The store is a filesystem cache; wasm32 (the browser playground) has no
// persistent filesystem and each compile is ephemeral, so opening it would fail
// `create_dir_all` with an unsupported-platform error. The cache is
// observationally invisible, so skipping it there changes nothing.
pub(super) const fn cache_enabled(cfg: &Config) -> bool {
    cfg.flags().pass_fuel.0.is_none()
        && cfg.flags().compiler_cache
        && !cfg.flags().store
        && cfg!(not(target_arch = "wasm32"))
}
