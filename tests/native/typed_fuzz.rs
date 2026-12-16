//! Differential-determinism gate over the typed program generator.
//!
//! Every generated program is well-typed by construction (see `support::fuzzgen`),
//! so a build failure here is a generator bug and a trace divergence is a compiler
//! bug. Each program is compiled and run at every optimization level and its
//! observation trace diffed against the interpreter oracle; a divergence is greedily
//! shrunk to a minimal reproducer ready to promote into the permanent corpus.
//!
//! Backend and optimizer parity checks consume the same generator through the
//! same shrink loop, so every comparison uses one program distribution.

use std::cell::Cell;
use std::fs;
use std::path::Path;

use prism::{default_roots, Config, Error, Root};

use crate::support::fuzzgen::effects::{self, Failure};
use crate::support::fuzzgen::{generate, generate_arena, shrink, Program};
use crate::support::{check_native_parity, require_cc, TempDir};

const GENERATED_CASES: usize = 12;
const SEED: u64 = 0x7479_7065_645f_667a;
const ARENA_CASES: usize = 8;
const ARENA_SEED: u64 = 0x6172_656e_615f_667a;
// The two families run concurrently as separate `#[test]` threads of one test
// binary, and the parity harness derives its build directory from the tag, so
// each family needs its own or the two racing builds share one directory.
const FAMILY: &str = "typed-fuzz";
const ARENA_FAMILY: &str = "typed-fuzz-arena";

// The failure reason if `program` diverges on any tier, `None` if all agree.
fn divergence(family: &str, program: &Program, path: &Path) -> Option<String> {
    fs::write(path, program.render()).unwrap();
    let roots = default_roots(Path::new("."));
    for (label, opt) in crate::LEVELS {
        let config = crate::configured(opt, true);
        let tag = format!("{family}-{label}");
        if let Err(reason) = check_native_parity(path, &tag, |full, binary| {
            prism::build_on(full, &roots, binary, &config)
        }) {
            return Some(reason);
        }
    }
    None
}

#[test]
fn generated_programs_agree_across_all_tiers() {
    require_cc();
    let scratch = TempDir::new(FAMILY, "cases");
    let path = scratch.join("candidate.pr");
    for (index, program) in generate(SEED, GENERATED_CASES).into_iter().enumerate() {
        if let Some(failure) = divergence(FAMILY, &program, &path) {
            let (minimal, failure) = shrink(program, failure, |p| divergence(FAMILY, p, &path));
            panic!(
                "generated case {index} diverged after shrinking:\n{failure}\n\nminimal reproducer:\n{}",
                minimal.render()
            );
        }
    }
}

// The arena family: constructors built under `with_arena`, with the escaping,
// contained, and shared-helper shapes varied by the generator. The parity
// helper runs each build under `PRISM_CHECK_LEAKS`, so a region that failed to
// reclaim, a promotion that dropped a cell, or an exclusion that broke
// non-arena identity all surface here as a shrunk reproducer.
#[test]
fn generated_arena_programs_agree_across_all_tiers() {
    require_cc();
    let scratch = TempDir::new(ARENA_FAMILY, "cases");
    let path = scratch.join("candidate.pr");
    for (index, program) in generate_arena(ARENA_SEED, ARENA_CASES)
        .into_iter()
        .enumerate()
    {
        if let Some(failure) = divergence(ARENA_FAMILY, &program, &path) {
            let (minimal, failure) =
                shrink(program, failure, |p| divergence(ARENA_FAMILY, p, &path));
            panic!(
                "generated arena case {index} diverged after shrinking:\n{failure}\n\nminimal \
                 reproducer:\n{}",
                minimal.render()
            );
        }
    }
}

const EFFECT_FAMILY: &str = "typed-fuzz-effects";
const CASES_PER_SCENARIO: usize = 2;

fn check_effect_backend(
    backend: &str,
    build: impl Fn(&str, &[Root], &Path, &Config) -> Result<(), Error>,
) {
    require_cc();
    let scratch = TempDir::new(EFFECT_FAMILY, backend);
    let path = scratch.join("candidate.pr");
    let roots = default_roots(Path::new("."));
    let count = CASES_PER_SCENARIO * effects::SCENARIOS.len();
    for (index, case) in effects::cases(count).enumerate() {
        for (label, opt) in crate::LEVELS {
            let config = crate::configured(opt, true);
            let tag = format!("{EFFECT_FAMILY}-{backend}-{label}");
            effects::check(index, &case, &tag, |candidate| {
                fs::write(&path, candidate.render()).unwrap();
                let kind = Cell::new(Failure::Build);
                check_native_parity(&path, &tag, |full, binary| {
                    build(full, &roots, binary, &config)?;
                    kind.set(Failure::Trace);
                    Ok(())
                })
                .map_err(|reason| (kind.get(), reason))
            });
        }
    }
}

#[test]
fn generated_effects_llvm_matches_interpreter() {
    check_effect_backend("llvm", prism::build_on);
}

#[cfg(feature = "mlir")]
#[test]
fn generated_effects_mlir_matches_interpreter() {
    check_effect_backend("mlir", prism::build_mlir_on);
}
