//! Explain the effect facts collected for each reachable definition.

use std::collections::BTreeSet;
use std::fmt::Write;

use prism_common::sym::Sym;

use crate::core::{Core, EffectStrategy};

use super::super::TypedCoreFn;
use super::plan::EffectPlan;

const PROGRAM: &str = "program";

/// The first applicable explanation in display order for a definition.
#[derive(Clone, Copy)]
enum Cause {
    /// [`EffectPlan::escaping`].
    Escapes,
    /// [`EffectPlan::opaque_captures`].
    OpaqueCapture,
    /// [`EffectPlan::tracked_captures`].
    TrackedCapture,
    /// [`EffectPlan::genuine`], rendered with the operations themselves.
    Performs,
    /// None of the above, with a non-empty [`EffectPlan::ops`]: it can run an
    /// operation, and discharges every one of them itself.
    Handled,
    /// None of the above, reaching no operation at all.
    Quiet,
}

impl Cause {
    /// The claim, phrased to follow the subject: `it {claim}` for a definition's
    /// own sentence, ``` `name` {claim} ``` for the program's.
    const fn claim(self) -> &'static str {
        match self {
            Self::Escapes => {
                "lets an effectful computation escape where no signature can follow it"
            }
            Self::OpaqueCapture => "captures an effectful computation the signatures cannot follow",
            Self::TrackedCapture => "captures an effectful computation the signatures follow",
            Self::Performs => "still performs",
            Self::Handled => "handles every operation it can run",
            Self::Quiet => "performs no operation",
        }
    }
}

const NOTHING_BLOCKED: &str = "no unhandled operation escapes";

/// The operation stand-in for a definition the plan calls performing while its
/// latent set names nothing, so the sentence is never left dangling.
const AN_OPERATION: &str = "an operation";

/// Explain the lowering and report the strongest fact for each definition.
#[must_use]
pub fn explain(functions: &[TypedCoreFn], plan: &EffectPlan, strategy: EffectStrategy) -> String {
    let mut out = String::new();
    writeln!(
        out,
        "{PROGRAM}: lowered to {strategy} because {}.",
        program_cause(plan)
    )
    .unwrap();
    let reach = crate::core::cbpv::reach(&Core {
        fns: functions.iter().cloned().map(TypedCoreFn::erase).collect(),
    });
    let mut names: Vec<Sym> = plan.functions().collect();
    names.sort_unstable_by_key(|name| name.as_str());
    for name in names {
        let cause = definition_cause(plan, name);
        writeln!(
            out,
            "{}: lowered to {strategy} because it {cause}.",
            name.as_str()
        )
        .unwrap();
        if costly(plan, name).is_some() {
            if let Some(chain) = reach.chain(name) {
                writeln!(out, "  via {}", witness(plan, &chain)).unwrap();
            }
        }
    }
    out
}

/// The chain from `main` to a costing definition, with the edge into the first
/// definition on it that carries a costing fact drawn `=>`: that edge is where
/// the cost enters the path, so it is the one to cut.
fn witness(plan: &EffectPlan, chain: &[Sym]) -> String {
    let forced = chain.iter().position(|&name| costly(plan, name).is_some());
    let mut out = chain[0].as_str().to_string();
    for (i, name) in chain.iter().enumerate().skip(1) {
        let arrow = if forced == Some(i) { "=>" } else { "->" };
        write!(out, " {arrow} {}", name.as_str()).unwrap();
    }
    out
}

/// Prefer escaping operations over narrower capture facts.
fn costly(plan: &EffectPlan, name: Sym) -> Option<Cause> {
    [
        (plan.escaping(), Cause::Escapes),
        (plan.opaque_captures(), Cause::OpaqueCapture),
        (plan.tracked_captures(), Cause::TrackedCapture),
        (plan.genuine(), Cause::Performs),
    ]
    .into_iter()
    .find_map(|(set, cause)| set.contains(&name).then_some(cause))
}

fn program_cause(plan: &EffectPlan) -> String {
    for (set, cause) in [
        (plan.escaping(), Cause::Escapes),
        (plan.opaque_captures(), Cause::OpaqueCapture),
        (plan.genuine(), Cause::Performs),
    ] {
        if let Some(name) = set.iter().min_by_key(|name| name.as_str()) {
            return format!("`{}` {}", name.as_str(), clause(plan, *name, cause));
        }
    }
    NOTHING_BLOCKED.to_string()
}

/// The clause for one definition: the first fact it carries, widest first.
fn definition_cause(plan: &EffectPlan, name: Sym) -> String {
    if let Some(cause) = costly(plan, name) {
        return clause(plan, name, cause);
    }
    // Nothing survives here, but the reach set still separates a definition that
    // runs no operation from one that runs operations and handles them all: the
    // second may still have substantial work inside its handler.
    if plan.ops(name).is_empty() {
        Cause::Quiet.claim().to_string()
    } else {
        Cause::Handled.claim().to_string()
    }
}

/// One cause as a clause, with the operations spelled out where the claim ends
/// in them.
fn clause(plan: &EffectPlan, name: Sym, cause: Cause) -> String {
    match cause {
        Cause::Performs => format!("{} {}", cause.claim(), operations(plan, name)),
        _ => cause.claim().to_string(),
    }
}

/// The operations a definition still performs, read off the latent map the plan
/// was built from, mask depth dropped: the question is which effect, not how
/// many handlers of it are still to be skipped.
fn operations(plan: &EffectPlan, name: Sym) -> String {
    let ops: BTreeSet<&str> = plan
        .latent()
        .get(&name)
        .into_iter()
        .flatten()
        .map(|masked| masked.id.as_str())
        .collect();
    if ops.is_empty() {
        return AN_OPERATION.to_string();
    }
    ops.into_iter()
        .map(|op| format!("`{op}`"))
        .collect::<Vec<String>>()
        .join(", ")
}
