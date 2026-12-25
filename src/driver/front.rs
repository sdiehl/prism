//! The one staged front-end runner.
//!
//! Every driver entry point (`check`, `frontend`, `elaborated`, the dumps, the
//! interpreters) runs a prefix of lex/parse/resolve/desugar/typecheck/elaborate,
//! historically each with its own subtly different stops and warning policies. A
//! single [`run_front`] holds that pipeline; an entry point names WHAT it wants
//! as a [`FrontRequest`], and this module alone maps each request to its policy
//! preset, so a divergence is either a named request or it cannot happen (the
//! boolean policy bundle is private and cannot be assembled by callers).
//! Consumers read the stage they need off the returned [`Front`] and apply
//! their own presentation.

use crate::core::opt::PassStage;
use crate::core::{
    elaborate_typed, newtype_ctors, reachable_from, Core, ElaboratedCore, Hashes, TypedCore,
    TypedElaborated, VerifyEnv,
};
use crate::error::Error;
use crate::flags::WarnDupes;
use crate::resolve::{
    lint_prelude_captures, prelude_capture, resolve_loaded_modules, resolve_modules_in,
    resolve_modules_seeing, Module, Root, Seen,
};
use crate::syntax::ast::{self, Core as CorePhase, Program};
use crate::syntax::desugar::{desugar, retarget_cooperative};
use crate::syntax::reflect::parse_unit;
use crate::tc::{check_requested, Warning, WarningOrigin};
use crate::types::{check as typecheck, Checked, TypecheckSeed};
use crate::verify::check_program;

use super::downstream::run_typed_opt_queries;
use super::identity::stdlib_layers;
use super::input::{
    field, load_front_inputs, semantic_inputs_digest, semantic_loaded_inputs_digest,
    source_inputs_digest,
};
use super::prune::entry_closure;
use super::timing::{self, ArtifactKind, CountKey, Phase, RowExtras};
use super::verify::{fip_check, reconcile_effects, replayable_check};
use super::{
    core_root_digest, dupes, emit_warning, emit_warnings, lint_surface, validated_elaborated_core,
    BuildMode, Config,
};

const RAW_FRONT_QUERY_SCHEMA: &[u8] = b"prism-session-front-v1";
const SEMANTIC_FRONT_QUERY_SCHEMA: &[u8] = b"prism-session-semantic-front-v1";

// How far [`run_front`] drives the pipeline. A consumer that needs only types
// stops at `Checked` and never pays for elaboration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FrontStop {
    // Stop after typechecking; the resulting `Front` carries no Core.
    Checked,
    // Continue through elaboration into pre-optimizer Core.
    Elaborated,
}

// The explicit request algebra: every frontend consumer names WHAT it wants and
// this module alone decides HOW, mapping each request to a policy preset in one
// place (`policy` below). An invalid flag combination is unrepresentable
// because callers cannot construct `FrontOpts` at all.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FrontRequest {
    /// Type-check only, with diagnostics: the `check` family.
    Check,
    /// Type-check only, retaining typed holes as reports instead of raising
    /// them: the hole query surface (`check --at-hole`).
    CheckHoles,
    /// The documentation harness's verdict: hole-tolerant like `CheckHoles`,
    /// but elaborated and semantically validated like `CheckValidated`, and
    /// quiet, so a doc example is judged the way `prism check` judges a
    /// program (fip / noalloc / replayable claims included) without warning
    /// spew per block.
    CheckHolesValidated,
    /// The public validity verdict (`prism check`): elaborate and run every
    /// semantic validator, but stop before retarget/opt/lowering/codegen.
    CheckValidated,
    /// The full compile path feeding lowering and codegen.
    Full,
    /// The full interpreter path with typed holes elaborated to deterministic
    /// faults; kept distinct so native and wasm cannot inherit it.
    FullDeferredHoles,
    /// The content-addressed identity surface: pre-optimizer Core, no
    /// diagnostics, no retarget, so a hash depends on the source alone.
    Identity,
    /// The identity surface with the semantic validators, for store/package
    /// commits; byte-identical Core to `Identity`.
    IdentityValidated,
    /// The identity surface plus the per-node type strings, for the code index:
    /// it needs the same pre-optimizer Core every address is taken over *and* the
    /// types a reader hovers. Collection only fills side tables, leaving Core and
    /// its hashes byte-identical to `Identity`.
    IdentityTooltips,
    /// Typecheck-only analysis with per-node type/effect strings, for
    /// `dump typespans` and static documentation tooltips.
    TypedTooltips,
    /// The rendered-pipeline inspection surface (`report`).
    Report,
    /// The editor's analysis: the `CheckValidated` verdict with per-node type
    /// strings collected on the way.
    Analyze,
}

impl FrontRequest {
    // The single request-to-policy mapping. Private to this module on purpose:
    // the boolean bundle is an implementation detail of `run_front`, not a
    // surface any caller may assemble.
    const fn policy(self) -> FrontOpts {
        match self {
            Self::Check => FrontOpts::CHECK,
            Self::CheckHoles => FrontOpts::CHECK_HOLES,
            Self::CheckHolesValidated => FrontOpts::CHECK_HOLES_VALIDATED,
            Self::CheckValidated => FrontOpts::CHECK_VALIDATED,
            Self::Full => FrontOpts::FULL,
            Self::FullDeferredHoles => FrontOpts::FULL_DEFERRED_HOLES,
            Self::Identity => FrontOpts::IDENTITY,
            Self::IdentityValidated => FrontOpts::IDENTITY_VALIDATED,
            Self::IdentityTooltips => FrontOpts::IDENTITY_TOOLTIPS,
            Self::TypedTooltips => FrontOpts::TYPED_TOOLTIPS,
            Self::Report => FrontOpts::REPORT,
            Self::Analyze => FrontOpts::ANALYZE,
        }
    }
}

// The intentional, named divergences between frontend consumers. Every field is
// a difference that exists on purpose between two existing entry points; anything
// not expressible here cannot differ between them, because each entry point runs
// the single `run_front` with one of these presets.
// Each flag is an independent, on-purpose policy difference between entry points,
// not a state machine; the family is deliberately flat so the presets read as a
// table.
#[derive(Clone, Copy, Debug)]
#[allow(clippy::struct_excessive_bools)]
struct FrontOpts {
    // The stage to stop at.
    stop: FrontStop,
    // Compute surface lints and print checker/lint warnings to stderr. Off for the
    // quiet identity surface, which observes Core rather than diagnostics.
    diagnostics: bool,
    // Retarget the policy-neutral cooperative scheduler entry per `cfg.scheduler()`.
    // Off for the identity surface: a program's hash must not move with the
    // `--scheduler` choice.
    scheduler_retarget: bool,
    // Run the fip / replayable / effect-reconciliation validators. They judge the
    // program as written, so they run only on the full compile path, not on the
    // pre-opt identity surface or the type-only stop.
    validate: bool,
    // Run the pre-lowering Core-to-Core optimizer. Off for the identity surface:
    // identity is a property of the pre-optimizer term, independent of the level.
    pre_opt: bool,
    // Retain typed holes through elaboration. Only the interpreter's explicit
    // deferred-hole entry point selects this; every compiler/codegen preset
    // keeps the ordinary up-front refusal.
    allow_holes: bool,
    // Collect exact per-node type/effect strings for the read-only typespans
    // dump. Off everywhere else so presentation metadata cannot affect builds.
    typed_tooltips: bool,
    // Elaborate only the entry point's closure: after the whole program is
    // checked, drop the imported and prelude definitions `main` cannot reach.
    // On for the executable presets only; every identity, check, and report
    // surface keeps the whole namespace it is asked about.
    entry_closure: bool,
}

impl FrontOpts {
    // Type-check only, with diagnostics: the `check` family.
    const CHECK: Self = Self {
        stop: FrontStop::Checked,
        diagnostics: true,
        scheduler_retarget: false,
        validate: false,
        pre_opt: false,
        allow_holes: false,
        typed_tooltips: false,
        entry_closure: false,
    };
    // The hole query surface: the `CHECK` policy with typed holes retained as
    // reports rather than raised. An ordinary type error still fails exactly as
    // it does under `CHECK`, so the query answers only about programs whose one
    // remaining question is the hole itself.
    const CHECK_HOLES: Self = Self {
        stop: FrontStop::Checked,
        diagnostics: true,
        scheduler_retarget: false,
        validate: false,
        pre_opt: false,
        allow_holes: true,
        typed_tooltips: false,
        entry_closure: false,
    };
    // The documentation harness: the `CHECK_HOLES` tolerance with the
    // `CHECK_VALIDATED` depth, minus its diagnostics. Elaboration runs so the
    // semantic validators can judge each example the way `prism check` would;
    // lints and warning emission stay off because doc blocks are library-like
    // source and the harness reports through its own channel.
    const CHECK_HOLES_VALIDATED: Self = Self {
        stop: FrontStop::Elaborated,
        diagnostics: false,
        scheduler_retarget: false,
        validate: true,
        pre_opt: false,
        allow_holes: true,
        typed_tooltips: false,
        entry_closure: false,
    };
    // The full compile path: scheduler retarget, validators, and the pre-lowering
    // optimizer, feeding lowering and codegen.
    const FULL: Self = Self {
        stop: FrontStop::Elaborated,
        diagnostics: true,
        scheduler_retarget: true,
        validate: true,
        pre_opt: true,
        allow_holes: false,
        typed_tooltips: false,
        entry_closure: true,
    };
    // The full interpreter path with typed holes elaborated to deterministic
    // faults. Kept distinct from `FULL` so native and wasm cannot inherit it.
    const FULL_DEFERRED_HOLES: Self = Self {
        stop: FrontStop::Elaborated,
        diagnostics: true,
        scheduler_retarget: true,
        validate: true,
        pre_opt: true,
        allow_holes: true,
        typed_tooltips: false,
        entry_closure: true,
    };
    // The public validity verdict (`prism check`): elaborate and run every
    // semantic validator (fip / replayable / effect reconciliation), but stop
    // before scheduler retarget, optimization, lowering, and codegen. This is
    // what makes `check` agree with `build`: a program `check` accepts is one the
    // compiler considers valid, the fip / noalloc / replayable annotations
    // included. The type-only `CHECK` preset stays for internal callers (dump,
    // report, snapshots) that observe the checked program rather than judging it.
    const CHECK_VALIDATED: Self = Self {
        stop: FrontStop::Elaborated,
        diagnostics: true,
        scheduler_retarget: false,
        validate: true,
        pre_opt: false,
        allow_holes: false,
        typed_tooltips: false,
        entry_closure: false,
    };
    // The content-addressed identity surface, additionally validated: the store
    // and package paths commit only programs that pass every semantic validator,
    // so a persisted definition never carries an fbip / noalloc / replayable
    // claim the build path would reject. Validation is side-effect-free on the
    // pre-optimizer Core, so the committed identity is byte-identical to `IDENTITY`.
    const IDENTITY_VALIDATED: Self = Self {
        stop: FrontStop::Elaborated,
        diagnostics: false,
        scheduler_retarget: false,
        validate: true,
        pre_opt: false,
        allow_holes: false,
        typed_tooltips: false,
        entry_closure: false,
    };
    // The content-addressed identity surface: pre-optimizer Core with no scheduler
    // retarget, no validators, and no diagnostics, so a hash depends on the source
    // alone.
    const IDENTITY: Self = Self {
        stop: FrontStop::Elaborated,
        diagnostics: false,
        scheduler_retarget: false,
        validate: false,
        pre_opt: false,
        allow_holes: false,
        typed_tooltips: false,
        entry_closure: false,
    };
    // The identity surface with the per-node type strings the code index carries.
    // Identical to `IDENTITY` but for the side tables: presentation metadata still
    // cannot reach the Core a hash is taken over.
    const IDENTITY_TOOLTIPS: Self = Self {
        stop: FrontStop::Elaborated,
        diagnostics: false,
        scheduler_retarget: false,
        validate: false,
        pre_opt: false,
        allow_holes: false,
        typed_tooltips: true,
        entry_closure: false,
    };
    // Typecheck-only analysis for `dump typespans` and static documentation
    // tooltips. It shares every ordinary check policy except the extra facts.
    const TYPED_TOOLTIPS: Self = Self {
        stop: FrontStop::Checked,
        diagnostics: false,
        scheduler_retarget: false,
        validate: false,
        pre_opt: false,
        allow_holes: false,
        typed_tooltips: true,
        entry_closure: false,
    };
    // The rendered-pipeline inspection surface (`report`): quiet type-check stop,
    // no scheduler retarget and no optimizer, so the report shows the plain
    // pre-optimizer term. It routes through the one runner purely to share
    // `strip_tests_for_mode` and the logical-contract check, so the dump cannot
    // drift from a real check on test-fn visibility or contract validity. The
    // report re-elaborates and runs its own fip / replayable validators after this
    // stop, keeping their per-phase rendering.
    const REPORT: Self = Self {
        stop: FrontStop::Checked,
        diagnostics: false,
        scheduler_retarget: false,
        validate: false,
        pre_opt: false,
        allow_holes: false,
        typed_tooltips: false,
        entry_closure: false,
    };
    // The editor's analysis: `CHECK_VALIDATED`, so its verdict is the one
    // `prism check` gives, plus the per-node strings a hover shows. The tooltip
    // judgment is re-taken plainly before elaboration, as for `IDENTITY_TOOLTIPS`.
    const ANALYZE: Self = Self {
        stop: FrontStop::Elaborated,
        diagnostics: true,
        scheduler_retarget: false,
        validate: true,
        pre_opt: false,
        allow_holes: false,
        typed_tooltips: true,
        entry_closure: false,
    };
}

// The staged frontend result. The variant is the stage: there is no checked-only
// value carrying empty Core slots and no elaborated value missing one of its
// witnesses.
#[derive(Clone, Debug)]
pub(super) enum Front {
    Checked(CheckedFront),
    Elaborated(ElaboratedFront),
}

#[derive(Clone, Debug)]
pub(super) struct CheckedFront {
    program: Program<CorePhase>,
    checked: Checked,
}

#[derive(Clone, Debug)]
pub(super) struct ElaboratedFront {
    checked: CheckedFront,
    // The Core selected for this consumer (pre-optimizer for identity/check,
    // optimized for the full compile path), paired with its typed authority.
    typed_pre: Box<TypedFront>,
    core: ElaboratedCore,
    // The pre-optimizer identity Core, retained on the full path so hashing and
    // native metadata never re-run the frontend merely to recover it.
    #[cfg(feature = "native")]
    identity_core: ElaboratedCore,
}

#[derive(Clone, Debug)]
struct TypedFront {
    fusion_refusals: usize,
    core: TypedCore<TypedElaborated>,
    verify_env: VerifyEnv,
}

impl Front {
    pub(super) const fn fusion_refusals(&self) -> usize {
        match self {
            Self::Elaborated(front) => front.typed_pre.fusion_refusals,
            Self::Checked(_) => 0,
        }
    }

    const fn checked_front(&self) -> &CheckedFront {
        match self {
            Self::Checked(front) => front,
            Self::Elaborated(front) => &front.checked,
        }
    }

    const fn checked_front_mut(&mut self) -> &mut CheckedFront {
        match self {
            Self::Checked(front) => front,
            Self::Elaborated(front) => &mut front.checked,
        }
    }

    // The checked program, for a `FrontStop::Checked` consumer.
    pub(super) fn into_checked(self) -> Checked {
        match self {
            Self::Checked(front) => front.checked,
            Self::Elaborated(front) => front.checked.checked,
        }
    }

    pub(super) fn into_program_checked(self) -> (Program<CorePhase>, Checked) {
        let checked = match self {
            Self::Checked(front) => front,
            Self::Elaborated(front) => front.checked,
        };
        (checked.program, checked.checked)
    }

    // The verified artifact after the complete pre-lowering optimizer. The raw
    // tree travels with it only for existing compatibility consumers.
    pub(super) fn into_typed_pre(
        self,
    ) -> (
        Program<CorePhase>,
        Checked,
        ElaboratedCore,
        TypedCore<TypedElaborated>,
        VerifyEnv,
    ) {
        let Self::Elaborated(front) = self else {
            panic!("Front::into_typed_pre requires an elaborated request");
        };
        (
            front.checked.program,
            front.checked.checked,
            front.core,
            front.typed_pre.core,
            front.typed_pre.verify_env,
        )
    }

    // The elaborated stages as the legacy positional tuple. Only called by
    // consumers that requested `FrontStop::Elaborated`, so a missing Core is a
    // driver bug, not a user error.
    pub(super) fn into_elaborated(self) -> (Program<CorePhase>, Checked, ElaboratedCore) {
        let (program, checked, core, _typed, _verify_env) = self.into_typed_pre();
        (program, checked, core)
    }

    #[cfg(feature = "native")]
    pub(super) fn into_compilation(
        self,
    ) -> (
        Program<CorePhase>,
        Checked,
        ElaboratedCore,
        ElaboratedCore,
        TypedCore<TypedElaborated>,
        VerifyEnv,
    ) {
        let Self::Elaborated(front) = self else {
            panic!("Front::into_compilation requires an elaborated request");
        };
        (
            front.checked.program,
            front.checked.checked,
            front.identity_core,
            front.core,
            front.typed_pre.core,
            front.typed_pre.verify_env,
        )
    }
}

struct PreparedFront {
    program: Program<CorePhase>,
    lints: Vec<Warning>,
}

// The one canonical frontend runner. Every entry point derives its stages from
// here, selecting the intentional divergences through `opts`; nothing else may
// differ between them.
pub(super) fn run_front(
    src: &str,
    roots: &[Root],
    cfg: &Config,
    request: FrontRequest,
) -> Result<Front, Error> {
    let front = run_front_located(src, roots, cfg, request)
        .map_err(|e| crate::resolve::with_origin_source(e, roots))?;
    deny_warnings(cfg, request.policy(), &front)?;
    Ok(front)
}

// How the failure names the knob that caused it.
const DENY_FLAG: &str = "`--deny-warnings`";

// Under the deny knob a front that reported warnings fails. The check reads the
// finished judgment, after any cache lookup, so the knob stays out of every key.
fn deny_warnings(cfg: &Config, opts: FrontOpts, front: &Front) -> Result<(), Error> {
    if !cfg.flags().deny_warnings || !opts.diagnostics {
        return Ok(());
    }
    let count = front.checked_front().checked.reports.warnings.len();
    if count == 0 {
        return Ok(());
    }
    let noun = if count == 1 { "warning" } else { "warnings" };
    Err(Error::ResolveCommand(format!(
        "denied {count} {noun} ({DENY_FLAG})"
    )))
}

fn run_front_located(
    src: &str,
    roots: &[Root],
    cfg: &Config,
    request: FrontRequest,
) -> Result<Front, Error> {
    let opts = request.policy();
    // Discovery visits each root once and each test has its own synthetic entry.
    // Retaining every whole-program front pins all their dependency closures.
    // Keep the session for module reuse, but let each test front die with its caller.
    let Some(session) = cfg
        .session()
        .filter(|_| cfg.mode() != BuildMode::Test && !cfg.flags().testing_proposal())
    else {
        return run_front_uncached(src, roots, cfg, opts);
    };
    let loaded = if cfg.timing().is_none() {
        Some(load_front_inputs(src, roots, cfg.flags().query_threads)?)
    } else {
        None
    };
    let raw_key = if let Some(inputs) = &loaded {
        front_key_for(RAW_FRONT_QUERY_SCHEMA, &inputs.raw_digest, cfg, opts)
    } else {
        front_key(src, roots, cfg, opts)?
    };
    if let Some(front) = session.lookup(&raw_key) {
        session.record_hit();
        if opts.diagnostics && !cfg.flags().quiet {
            emit_warnings(src, &front.checked_front().checked);
        }
        return Ok(front);
    }
    let (semantic_key, prepared) = if let Some(inputs) = loaded {
        let semantic =
            semantic_loaded_inputs_digest(src, &inputs.modules, roots, cfg.flags().query_threads)?;
        let key = front_key_for(SEMANTIC_FRONT_QUERY_SCHEMA, &semantic, cfg, opts);
        let prepared = prepare_loaded_front(src, cfg, opts, inputs.root, inputs.modules)?;
        (key, prepared)
    } else {
        (
            semantic_front_key(src, roots, cfg, opts)?,
            prepare_front(src, roots, cfg, opts)?,
        )
    };
    if let Some(mut front) = session.lookup(&semantic_key) {
        session.record_hit();
        let checked = front.checked_front_mut();
        checked.program = prepared.program;
        refresh_warnings(&checked.program, &mut checked.checked, prepared.lints);
        if opts.diagnostics && !cfg.flags().quiet {
            emit_warnings(src, &front.checked_front().checked);
        }
        session.insert_aliases([raw_key], &front);
        return Ok(front);
    }
    session.record_miss();
    let front = finish_front(src, cfg, opts, prepared)?;
    session.insert_aliases([raw_key, semantic_key], &front);
    Ok(front)
}

fn front_key(src: &str, roots: &[Root], cfg: &Config, opts: FrontOpts) -> Result<String, Error> {
    let input = source_inputs_digest(src, roots, cfg.flags().query_threads)?;
    Ok(front_key_for(RAW_FRONT_QUERY_SCHEMA, &input, cfg, opts))
}

fn semantic_front_key(
    src: &str,
    roots: &[Root],
    cfg: &Config,
    opts: FrontOpts,
) -> Result<String, Error> {
    let input = semantic_inputs_digest(src, roots, cfg.flags().query_threads)?;
    Ok(front_key_for(
        SEMANTIC_FRONT_QUERY_SCHEMA,
        &input,
        cfg,
        opts,
    ))
}

fn front_key_for(schema: &[u8], input: &str, cfg: &Config, opts: FrontOpts) -> String {
    let mut h = blake3::Hasher::new();
    field(&mut h, schema);
    field(&mut h, input.as_bytes());
    field(&mut h, cfg.execution_entry().as_str().as_bytes());
    field(
        &mut h,
        cfg.artifact_identity_for(crate::driver::ArtifactBackend::Frontend)
            .fingerprint()
            .as_bytes(),
    );
    field(
        &mut h,
        &[
            opts.stop as u8,
            u8::from(opts.diagnostics),
            u8::from(opts.scheduler_retarget),
            u8::from(opts.validate),
            u8::from(opts.pre_opt),
            u8::from(opts.allow_holes),
            u8::from(opts.typed_tooltips),
            u8::from(opts.entry_closure),
            // Redundant-definition detection is diagnostics-only and never touches
            // a content hash, so it is absent from the artifact fingerprint; it must
            // still split the cache, or a warn/strict run could be served a front
            // computed (and stored warning-free) under a different mode. All three
            // knobs (own clones, stdlib reimplementations, prelude captures) split
            // it.
            cfg.flags().warn_dupes as u8,
            cfg.flags().warn_stdlib_dupes as u8,
            cfg.flags().warn_prelude_capture as u8,
            u8::from(cfg.flags().warn_shadowing),
            // The build mode changes which declarations the front retains
            // (production strips `test fn`; test keeps them) without entering the
            // artifact fingerprint, so it must split the session cache: a shared
            // session must never serve a test-mode consumer a production front
            // (tests stripped) of the same source, or the reverse.
            u8::from(cfg.mode() == BuildMode::Test),
        ],
    );
    h.finalize().to_hex().to_string()
}

/// The resolved program and the checker's verdict on it.
///
/// Every other entry point returns nothing at all when the checker refuses, so
/// no front-end artifact exists for a rejected program and a negative oracle
/// has nothing to compare against. Desugar runs before typechecking, so the
/// resolved tree of a rejected program was already built; this hands it back
/// alongside the refusal instead of discarding both. The policy is the one the
/// accepting artifacts use, so an accepted program's tree is identical here.
///
/// Not cached: the session cache stores fronts, and a refusal is not one.
///
/// # Errors
/// Fails on lex, parse, module, or contract errors. Those refuse before a
/// resolved tree exists, so there is nothing to report a verdict against.
pub(super) fn run_front_verdict(
    src: &str,
    roots: &[Root],
    cfg: &Config,
) -> Result<(Program<CorePhase>, Option<Error>), Error> {
    let opts = FrontRequest::TypedTooltips.policy();
    let prepared = prepare_front(src, roots, cfg, opts)?;
    let program = prepared.program.clone();
    match finish_front(src, cfg, opts, prepared) {
        Ok(_) => Ok((program, None)),
        Err(error) => Ok((program, Some(error))),
    }
}

/// [`run_front`] over a resolution that also records every reference and
/// definition the renamer saw, so one pass yields both the front and the
/// occurrence document. Not cached: the resolver's observations are not part of
/// a cached front.
///
/// # Errors
/// Fails exactly as [`run_front`] does for the same request.
pub(super) fn run_front_seeing(
    src: &str,
    roots: &[Root],
    cfg: &Config,
    request: FrontRequest,
) -> Result<(Front, Seen), Error> {
    let run = || {
        let opts = request.policy();
        let (program, seen) = resolve_modules_seeing(parse_unit(src)?, src, roots)?;
        let prepared = prepare_resolved_front(src, cfg, opts, program)?;
        let front = finish_front(src, cfg, opts, prepared)?;
        deny_warnings(cfg, opts, &front)?;
        Ok((front, seen))
    };
    run().map_err(|e| crate::resolve::with_origin_source(e, roots))
}

fn run_front_uncached(
    src: &str,
    roots: &[Root],
    cfg: &Config,
    opts: FrontOpts,
) -> Result<Front, Error> {
    let prepared = prepare_front(src, roots, cfg, opts)?;
    finish_front(src, cfg, opts, prepared)
}

fn prepare_front(
    src: &str,
    roots: &[Root],
    cfg: &Config,
    opts: FrontOpts,
) -> Result<PreparedFront, Error> {
    let timer = cfg.timing();
    let program = timing::timed_res(
        timer,
        Phase::Parse,
        src,
        || parse_unit(src),
        |program: &Program| {
            RowExtras::default().count(CountKey::AstDepth, ast::program_depth(program))
        },
    )?;
    let program = timing::timed_res(
        timer,
        Phase::Resolve,
        src,
        || resolve_modules_in(program, roots),
        |_| RowExtras::default(),
    )?;
    prepare_resolved_front(src, cfg, opts, program)
}

fn prepare_loaded_front(
    src: &str,
    cfg: &Config,
    opts: FrontOpts,
    root: Program,
    modules: Vec<Module>,
) -> Result<PreparedFront, Error> {
    debug_assert!(cfg.timing().is_none());
    let program = resolve_loaded_modules(root, modules)?;
    prepare_resolved_front(src, cfg, opts, program)
}

fn prepare_resolved_front(
    src: &str,
    cfg: &Config,
    opts: FrontOpts,
    mut program: Program,
) -> Result<PreparedFront, Error> {
    let timer = cfg.timing();
    // Production neutrality: `test fn` declarations are removed here, before any
    // linting, desugar, typecheck, elaboration, hashing, or backend reachability,
    // so a production compile is byte-identical whether or not tests are present.
    // Only `prism test` selects `BuildMode::Test`, which retains them for the test
    // supplements the harness checks. This is the single chokepoint every
    // production identity path (`elaborated`, `namespace_root`, the `core-hash`
    // dump, the store commit) flows through; it shares the strip with the project
    // module check via `strip_tests_for_mode`.
    super::modules::strip_tests_for_mode(cfg.mode(), &mut program);
    let mut lints = if opts.diagnostics {
        lint_surface(src, &program, cfg.flags().warn_shadowing)
    } else {
        Vec::new()
    };
    if opts.diagnostics {
        apply_prelude_captures(cfg, &program, &mut lints)?;
    }
    // The logical checker validates every `logic fn` and contract clause
    // against the resolved surface program, before desugar erases them. A
    // malformed contract is a source error; a valid one leaves the runtime path
    // untouched. Solver-free.
    check_program(&program)?;
    let mut program = timing::timed_res(
        timer,
        Phase::Desugar,
        src,
        || desugar(program),
        |program: &Program<CorePhase>| {
            RowExtras::default().count(CountKey::AstDepth, ast::program_depth(program))
        },
    )?;
    if opts.scheduler_retarget {
        if let Some(target) = cfg.scheduler().retarget() {
            retarget_cooperative(&mut program, target);
        }
    }
    Ok(PreparedFront { program, lints })
}

// Surface the name captures resolution recorded, per `warn_prelude_capture`.
// `Strict` fails the compile at the first capture in source order (the table is
// keyed by name, so the earliest span is chosen explicitly); `Warn` adds one
// surface lint per capture, carried with the other surface lints so a cache hit
// re-emits them; `Off` says nothing. Either way the name resolves to the user's
// definition, so this changes no program's meaning.
fn apply_prelude_captures(
    cfg: &Config,
    program: &Program,
    lints: &mut Vec<Warning>,
) -> Result<(), Error> {
    match cfg.flags().warn_prelude_capture {
        WarnDupes::Warn if cfg.flags().warn_shadowing => {
            lints.extend(lint_prelude_captures(program));
        }
        WarnDupes::Off | WarnDupes::Warn => {}
        WarnDupes::Strict => {
            if let Some((name, capture)) = program
                .prelude_captures
                .iter()
                .min_by_key(|(_, capture)| capture.span.start)
            {
                return Err(Error::Type(prelude_capture(name, capture).at(capture.span)));
            }
        }
    }
    Ok(())
}

// Attach the surface lints to the judgment the front returns and print its
// warnings, when the preset asks for diagnostics.
fn diagnose(src: &str, cfg: &Config, opts: FrontOpts, checked: &mut Checked, lints: Vec<Warning>) {
    if opts.diagnostics {
        checked.extend_warnings(lints);
        if !cfg.flags().quiet {
            emit_warnings(src, checked);
        }
    }
}

fn finish_front(
    src: &str,
    cfg: &Config,
    opts: FrontOpts,
    prepared: PreparedFront,
) -> Result<Front, Error> {
    let timer = cfg.timing();
    let PreparedFront { program, lints } = prepared;
    let mut checked = timing::timed_res(
        timer,
        Phase::Typecheck,
        src,
        || {
            let trace = cfg.flags().dump_tc_trace.as_deref();
            let seed = &TypecheckSeed::default();
            check_requested(&program, seed, opts.typed_tooltips, opts.allow_holes, trace)
        },
        |c: &Checked| RowExtras::default().count(CountKey::Defs, c.defs.decls.len()),
    )?;
    if opts.stop == FrontStop::Checked {
        diagnose(src, cfg, opts, &mut checked, lints);
        return Ok(Front::Checked(CheckedFront { program, checked }));
    }
    // The instrumented tooltip checker delimits a fresh effect row around every
    // node, so its zonked schemes can be alpha-variants of the plain judgment's
    // (same types, differently ordered quantifiers), and every content hash
    // folds the rendered scheme. Nothing presentation-driven may reach
    // elaboration or a hash, so past the checked stop the judgment is re-taken
    // plainly and only the per-node tooltip strings are kept.
    let mut checked = if opts.typed_tooltips {
        let mut canonical = typecheck(&program)?;
        canonical.adopt_tooltips_from(checked);
        canonical
    } else {
        checked
    };
    diagnose(src, cfg, opts, &mut checked, lints);
    // The whole program has been judged above; the executable presets now
    // narrow to the entry point's closure so elaboration and everything after
    // it pay only for definitions that can run.
    let program = if opts.entry_closure {
        entry_closure(program, &checked, cfg.execution_entry().as_str())
    } else {
        program
    };
    let elaboration = timing::timed_res(
        timer,
        Phase::Elaborate,
        src,
        || elaborate_typed(&program, &checked),
        |elaboration| {
            RowExtras::default()
                .count(CountKey::Defs, program.fns.len())
                .out(
                    ArtifactKind::Core,
                    core_root_digest(&program, &checked, elaboration.compatibility()),
                )
        },
    )?;
    let (core, typed, verify_env) = elaboration.into_parts();
    if opts.validate {
        fip_check(&program, &checked, &core, &typed, &verify_env)?;
        replayable_check(&program, &checked)?;
        reconcile_effects(&checked, &core)?;
    }
    // Duplicate detection runs on the pre-optimizer identity Core (matching the
    // stdlib fingerprint's regime), only on the user-facing validated paths, and
    // never on the hashing/identity surfaces. It reports after the batch warning
    // emit above, so its findings are emitted here, not through that pass. The
    // stdlib-reimplementation half is on by default; the own-clone half is opt-in.
    if opts.diagnostics
        && opts.validate
        && (cfg.flags().warn_dupes.enabled() || cfg.flags().warn_stdlib_dupes.enabled())
    {
        apply_dupes(src, cfg, &program, &mut checked, &core)?;
    }
    // Mid-level Core-to-Core optimization tier. Runs above the interpreter/native
    // fork so both backends consume the same optimized Core (the parity oracle
    // holds by construction). Placed after the fip/effect validators so they
    // still judge the program as written. Newtype erasure is mandatory (a
    // representation both backends depend on); specialization is opt-out via
    // `PRISM_NO_SPECIALIZE`. The level comes from the CLI `-O` flag (default O1),
    // unless an explicit `--passes` spec overrides it with its pre-stage list.
    #[cfg(feature = "native")]
    let identity_core = core.clone();
    let core = core.into_core();
    let mut fusion_refusals = 0;
    let (core, typed) = if opts.pre_opt {
        timing::timed_res(
            timer,
            Phase::OptPre,
            src,
            || -> Result<(Core, TypedCore<TypedElaborated>), Error> {
                let nt = newtype_ctors(&program);
                // Optimize only the semantic closure of the entry point.
                // Lowering and emission already restrict themselves to
                // `reachable_fns`, so a definition outside it can never be
                // observed and optimizing it is pure waste; the set is
                // over-approximate (call heads plus free variables) and taken
                // on unoptimized Core, so anything downstream can reach was
                // optimized. A program with no entry point (a bare library
                // dump) defines no root and keeps every definition.
                let entry = cfg.execution_entry();
                let typed = if core.fns.iter().any(|f| f.name == entry) {
                    typed.retain_reachable(&reachable_from(&core, entry))
                } else {
                    typed
                };
                let (typed, refused) = run_typed_opt_queries(
                    typed,
                    &verify_env,
                    &nt,
                    PassStage::PreLowering,
                    cfg,
                    cfg.flags().pass_fuel,
                )?;
                fusion_refusals = refused;
                Ok((typed.clone().erase(), typed))
            },
            |_| RowExtras::default(),
        )?
    } else {
        (core, typed)
    };
    Ok(Front::Elaborated(ElaboratedFront {
        checked: CheckedFront { program, checked },
        typed_pre: Box::new(TypedFront {
            fusion_refusals,
            core: typed,
            verify_env,
        }),
        core: validated_elaborated_core(core)?,
        #[cfg(feature = "native")]
        identity_core,
    }))
}

// Run duplicate detection and surface each finding per the knob that governs it:
// own-clone groups by `warn_dupes`, stdlib reimplementations by
// `warn_stdlib_dupes`. A finding under a `Strict` knob aborts the compile with its
// declaration-family E-code (the earliest such wins, findings being source-sorted);
// a finding under `Warn` is recorded on `checked` (so a non-quiet semantic cache
// hit re-emits it) and emitted immediately unless quiet. The stdlib definition
// table is memoized in the process and in the store, so a cold process pays one
// fold per compiler binary rather than one per compile.
fn apply_dupes(
    src: &str,
    cfg: &Config,
    program: &Program<CorePhase>,
    checked: &mut Checked,
    core: &Core,
) -> Result<(), Error> {
    let want = dupes::Want {
        clone: cfg.flags().warn_dupes.enabled(),
        stdlib: cfg.flags().warn_stdlib_dupes.enabled(),
    };
    // Only the stdlib comparison reads the fingerprint; the clone check alone
    // never pays for it.
    let stdlib_defs = if want.stdlib {
        stdlib_layers(cfg)?.defs
    } else {
        Hashes::default()
    };
    let found = dupes::findings(src, program, checked, core, &stdlib_defs, want);
    for finding in found {
        let mode = if finding.is_stdlib() {
            cfg.flags().warn_stdlib_dupes
        } else {
            cfg.flags().warn_dupes
        };
        if mode == WarnDupes::Strict {
            return Err(finding.into_error());
        }
        let warning = finding.warning();
        if !cfg.flags().quiet {
            emit_warning(src, &warning);
        }
        checked.push_warning(warning);
    }
    Ok(())
}

fn refresh_warnings(
    program: &Program<CorePhase>,
    checked: &mut Checked,
    surface_lints: Vec<Warning>,
) {
    checked.refresh_surface_warnings(surface_lints, |origin| match origin {
        WarningOrigin::Decl(name) => program
            .fns
            .iter()
            .find(|decl| decl.name == name.as_str())
            .map(|decl| decl.span),
        WarningOrigin::RootInstance(name) => program
            .instances
            .iter()
            .find(|instance| instance.module.is_empty() && instance.name == name.as_str())
            .map(|instance| instance.span),
        WarningOrigin::Imported | WarningOrigin::Surface => None,
    });
}

#[cfg(test)]
mod typed_pass_route_tests {
    use super::*;
    use crate::core::OptLevel;
    use crate::lineage::QueryKind;
    use crate::CompilerSession;

    #[test]
    fn test_roots_do_not_accumulate_in_the_session() {
        let session = CompilerSession::new();
        let mut cfg = Config::default().with_session(session.clone());
        cfg.set_mode(BuildMode::Test);
        for value in [1, 2, 1] {
            let source = format!("fn main() : Int = {value}\n");
            run_front(&source, &[], &cfg, FrontRequest::Full).expect("test front");
        }
        assert_eq!(session.stats().writes, 0);
        assert_eq!(session.stats().hits, 0);
    }

    #[test]
    fn front_retains_the_verified_full_typed_pre_result_across_session_clones() {
        let session = CompilerSession::new();
        let cfg = Config::default()
            .with_session(session.clone())
            .with_opt(OptLevel::O2);
        let source = r"newtype Wrap = Wrap(Int)
fn unwrap(w : Wrap) : Int = match w of { Wrap(n) => n }
fn main() : Int = unwrap(Wrap(42))
";

        let cold = run_front(source, &[], &cfg, FrontRequest::Full)
            .expect("cold front with retained typed pre result")
            .into_typed_pre();
        let warm = run_front(source, &[], &cfg, FrontRequest::Full)
            .expect("warm front with retained typed pre result")
            .into_typed_pre();
        let (_, _, cold_compatibility, cold_typed, cold_env) = cold;
        let (_, _, warm_compatibility, warm_typed, warm_env) = warm;

        assert_eq!(session.stats().hits, 1);
        crate::core::audit_typed_core(&cold_typed, &cold_env)
            .expect("cold retained pre result verifies");
        crate::core::audit_typed_core(&warm_typed, &warm_env)
            .expect("cached retained pre result verifies");
        assert_eq!(cold_typed, warm_typed, "the cache clones typed witnesses");
        assert_eq!(&cold_typed.erase(), &*cold_compatibility);
        assert_eq!(&warm_typed.erase(), &*warm_compatibility);
    }

    #[test]
    fn typed_pass_route_publishes_no_optimizer_queries() {
        let store =
            std::env::temp_dir().join(format!("prism-typed-newtype-query-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&store);

        let session = CompilerSession::new();
        let mut cfg = Config::default()
            .with_session(session.clone())
            .with_opt(OptLevel::O1);
        cfg.update_flags(|flags| {
            flags.compiler_cache = true;
            flags.store_path = Some(store.clone());
        });
        let source = r"newtype Wrap = Wrap(Int)
fn unwrap(w : Wrap) : Int = match w of { Wrap(n) => n }
fn untouched(x : Int) : Int = x
fn main() : Int = untouched(unwrap(Wrap(42)))
";

        run_front(source, &[], &cfg, FrontRequest::Full).expect("cold typed frontend");
        assert!(
            session
                .decisions()
                .iter()
                .all(|decision| decision.kind != QueryKind::Optimizer),
            "the mid-end runs in-process and records no optimizer query decisions"
        );

        let _ = std::fs::remove_dir_all(store);
    }
}

#[cfg(all(test, feature = "native"))]
mod bootstrap;
