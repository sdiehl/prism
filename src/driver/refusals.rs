//! Checked ownership proposals. A retry only adds functions to the conservative
//! set, so each pass terminates after at most one refusal per function.
use std::collections::BTreeSet;

use serde::Serialize;

use crate::core::fbip::Sigs;
use crate::core::typed::{
    insert_rc_except, reuse_except, select_guards, CoreViolation, TypedCoreFn, UncheckedTypedCore,
};
use crate::core::{
    balanced, reachable_from, typed_verification_error, verify_typed_core, TypedCore,
    TypedCorePhase, TypedEffectLowered, TypedReuseLowered, VerifyEnv,
};
use crate::error::Error;
use crate::flags::{CheckedPass, Proposal};
use crate::sym::Sym;

use super::{finish_lowered_typed, Config, OptLevel};

#[derive(Default, Debug, Serialize)]
pub(super) struct Refusals {
    pub fusion: usize,
    pub state: usize,
    pub ownership: usize,
    pub reuse: usize,
    pub ref_update: usize,
    pub ranges: usize,
    pub arena_exit: usize,
}

impl Refusals {
    pub(super) const fn any(&self) -> bool {
        self.fusion != 0
            || self.state != 0
            || self.ownership != 0
            || self.reuse != 0
            || self.ref_update != 0
            || self.ranges != 0
            || self.arena_exit != 0
    }

    pub(super) fn finish(
        &mut self,
        core: TypedCore<TypedEffectLowered>,
        env: &VerifyEnv,
        sigs: &Sigs,
        cfg: &Config,
    ) -> Result<TypedCore<TypedReuseLowered>, Error> {
        let core = if cfg.opt() == OptLevel::O2 {
            if let Some(candidate) = select_guards(&core, cfg.flags().proposal(CheckedPass::Ranges))
            {
                let verified =
                    verify_typed_core(candidate, env).map_err(typed_verification_error)?;
                let entry = cfg.execution_entry();
                if verified.functions().iter().any(|f| f.name() == entry) {
                    let keep = reachable_from(&verified.clone().erase(), entry);
                    verified.retain_reachable(&keep)
                } else {
                    verified
                }
            } else {
                core
            }
        } else {
            core
        };
        let ownership = cfg.flags().proposal(CheckedPass::Ownership);
        let reuse = cfg.flags().proposal(CheckedPass::Reuse);
        if ownership == Proposal::Strict && reuse == Proposal::Strict {
            return finish_lowered_typed(core, env, sigs);
        }
        let mut skip = BTreeSet::new();
        let owned = checked(
            &core,
            env,
            sigs,
            (CheckedPass::Ownership, ownership),
            &mut skip,
            |input, skip| insert_rc_except(input, sigs, skip),
        )?;
        // The fallback for ownership must not immediately spend the shell
        // that the conservative insertion released.
        self.ownership = if ownership == Proposal::Disable {
            0
        } else {
            skip.len()
        };
        let before = skip.len();
        let output = checked(
            &owned,
            env,
            sigs,
            (CheckedPass::Reuse, reuse),
            &mut skip,
            reuse_except,
        )?;
        if reuse != Proposal::Disable {
            self.reuse = skip.len() - before;
        }
        Ok(output)
    }
}

fn checked<P, Q: TypedCorePhase>(
    input: &TypedCore<P>,
    env: &VerifyEnv,
    sigs: &Sigs,
    (pass, mode): (CheckedPass, Proposal),
    skip: &mut BTreeSet<Sym>,
    propose: impl Fn(TypedCore<P>, &BTreeSet<Sym>) -> UncheckedTypedCore<Q>,
) -> Result<TypedCore<Q>, Error> {
    if mode == Proposal::Disable {
        skip.extend(input.functions().iter().map(TypedCoreFn::name));
    }
    let mut force = mode == Proposal::Refuse;
    loop {
        let candidate = propose(input.clone(), skip).for_check(pass, force);
        force = false;
        let (name, error) = match verify_typed_core(candidate, env) {
            Err(errors) => (
                errors.first().map(CoreViolation::function),
                typed_verification_error(errors),
            ),
            Ok(core) => match balanced(&core.clone().erase(), sigs) {
                Ok(()) => return Ok(core),
                Err(error) => (
                    error.function,
                    Error::CodegenBackend(format!("ICE: rc imbalance: {error}")),
                ),
            },
        };
        // A global fault or a rejected conservative implementation is fatal.
        if mode == Proposal::Strict || !name.is_some_and(|name| skip.insert(name)) {
            return Err(error);
        }
    }
}
