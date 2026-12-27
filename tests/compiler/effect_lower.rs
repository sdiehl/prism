// Effect-lowering strategy and boundary tests: relocated from the
// `effect_lower` module when the middle end moved to `prism-core`, because
// they exercise the full front end (resolve, check, elaborate) that lives
// above that crate.

use crate::fixtures::{typed_from_program, typed_from_source};
use std::collections::BTreeMap;
#[cfg(not(debug_assertions))]
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use prism::core::CoreOp;
use prism::types::ty::Label;

use prism::core::typed::verify::OperationSig;
use prism::core::typed::{CompSig, CoreFnSig, CoreType, TypedBinder, TypedPattern};

use prism::core::typed::effect_lower::*;
use prism::core::typed::*;
use prism::core::EffectStrategy::StateFusion;
use prism::core::{
    audit_typed_core, verify_typed_core, EffectStrategy, OpGrades, UncheckedTypedCore,
};
use prism::flags::DynFlags;
use prism::names;
use prism::types::ty::EffRow;
use prism::types::CtorInfo;
use prism::types::Type;
use prism_common::sym::Sym;
use prism_syntax::ast::Grade;

fn sym(name: &str) -> Sym {
    Sym::new(name)
}

// The row-union failure path is unreachable on well-typed input, so a debug
// build keeps it loud: `union_effects` trips the invariant debug_assert. This is
// the development tripwire, not a program-visible outcome.
#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "typed effect-lowering row union invariant")]
fn row_union_failure_is_loud_in_debug() {
    let left = EffRow::Var(sym("left"));
    let right = EffRow::Var(sym("right"));
    let _ = union_effects(&left, &right);
}

// In release the same path must never crash: it degrades to a total, silent
// widening (the union of both children's effects under the left tail, keeping
// every effect). A tier-observable panic here would betray which lowering fired,
// exactly what the determinism contract forbids, so the release gate pins the
// widening rather than a panic.
#[test]
#[cfg(not(debug_assertions))]
fn row_union_failure_widens_in_release() {
    let left = EffRow::canonical([Label::bare("State")], EffRow::Var(sym("l")));
    let right = EffRow::canonical([Label::bare("Exn")], EffRow::Var(sym("r")));
    let widened = union_effects(&left, &right);
    let names: BTreeSet<&str> = widened
        .labels()
        .iter()
        .map(|label| label.name.as_str())
        .collect();
    assert!(
        names.contains("State") && names.contains("Exn"),
        "widening must keep every effect; got {}",
        widened.show()
    );
}

const fn source(ty: Type) -> CoreType {
    CoreType::Source(ty)
}

const fn int() -> CoreType {
    source(Type::Int)
}

const fn pure_sig(result: CoreType) -> CompSig {
    CompSig::new(result, EffRow::Empty)
}

fn var(name: &str, ty: CoreType) -> TypedValue {
    TypedValue::new(
        ty,
        TypedValueKind::Var {
            name: sym(name),
            instantiation: Vec::new(),
        },
    )
}

const fn lit(n: i64) -> TypedValue {
    TypedValue::new(int(), TypedValueKind::Int(n))
}

fn contains_init_at(comp: &TypedComp) -> bool {
    if matches!(comp.kind(), TypedCompKind::InitAt(..)) {
        return true;
    }
    let mut found = false;
    walk::each_subterm(comp, &mut |child| found |= contains_init_at(child));
    found
}

fn ret(v: TypedValue) -> TypedComp {
    TypedComp::new(pure_sig(v.ty().clone()), TypedCompKind::Return(v))
}

fn bind(first: TypedComp, name: &str, ty: CoreType, rest: TypedComp) -> TypedComp {
    TypedComp::new(
        rest.sig().clone(),
        TypedCompKind::Bind(
            Box::new(first),
            TypedBinder::new(sym(name), ty),
            Box::new(rest),
        ),
    )
}

fn call(f: &str, args: Vec<TypedValue>, result: CoreType) -> TypedComp {
    TypedComp::new(
        pure_sig(result),
        TypedCompKind::Call {
            callee: sym(f),
            instantiation: Vec::new(),
            args,
        },
    )
}

const fn prim(op: CoreOp, result: CoreType, a: TypedValue, b: TypedValue) -> TypedComp {
    TypedComp::new(pure_sig(result), TypedCompKind::Prim(op, a, b))
}

fn int_fn(name: &str, params: &[&str], body: TypedComp) -> TypedCoreFn {
    TypedCoreFn::new(
        sym(name),
        params
            .iter()
            .map(|p| TypedBinder::new(sym(p), int()))
            .collect(),
        body,
        CoreFnSig::new(Vec::new(), vec![int(); params.len()], pure_sig(int())),
        0,
    )
}

// Verify both sides of the typed phase transition and its erased residual
// invariant. Individual fixtures pin the strategy and structure they are
// intended to exercise.
fn assert_lowering(
    functions: Vec<TypedCoreFn>,
    env: &VerifyEnv,
    ctors: &BTreeMap<String, CtorInfo>,
) -> TypedLowering {
    let input = verify_typed_core(UncheckedTypedCore::new(functions), env)
        .unwrap_or_else(|violations| panic!("input fixture is invalid: {violations:#?}"));
    assert_typed_lowering(input, env, ctors, &DynFlags::default(), &OpGrades::new())
}

fn assert_typed_lowering(
    input: TypedCore<Elaborated>,
    env: &VerifyEnv,
    ctors: &BTreeMap<String, CtorInfo>,
    flags: &DynFlags,
    grades: &OpGrades,
) -> TypedLowering {
    if let Err(violations) = audit_typed_core(&input, env) {
        panic!("input fixture is invalid: {violations:#?}");
    }
    let out = lower_effects(input, env, ctors, flags, grades).expect("typed lowering succeeds");
    if let Err(violations) = audit_typed_core(out.core(), out.env()) {
        panic!("lowered typed Core is invalid: {violations:#?}");
    }
    prism::core::residual_effects(&out.core().clone().erase())
        .expect("typed lowering must eliminate raw effects");
    out
}

// A pure program with a dead helper: the transition prunes to the reachable
// set, classifies pure, and extends nothing.
#[test]
fn pure_program_lowers_with_reachability_pruning() {
    let helper = int_fn(
        "helper",
        &["x"],
        prim(CoreOp::Add, int(), var("x", int()), lit(1)),
    );
    let dead = int_fn("dead", &[], ret(lit(9)));
    let main = int_fn(
        "main",
        &[],
        bind(
            call("helper", vec![lit(41)], int()),
            "r",
            int(),
            ret(var("r", int())),
        ),
    );
    let out = assert_lowering(
        vec![helper, main, dead],
        &VerifyEnv::new(),
        &BTreeMap::new(),
    );
    assert_eq!(out.strategy(), EffectStrategy::Pure);
    let names: Vec<&str> = out
        .core()
        .functions()
        .iter()
        .map(|f| f.name().as_str())
        .collect();
    assert_eq!(names, ["helper", "main"], "dead helper pruned, order kept");
}

// Without an entry point nothing is pruned (a library compile).
#[test]
fn entryless_program_is_left_unpruned() {
    let helper = int_fn("helper", &["x"], ret(var("x", int())));
    let out = assert_lowering(vec![helper], &VerifyEnv::new(), &BTreeMap::new());
    assert_eq!(out.core().functions().len(), 1);
    assert_eq!(out.strategy(), EffectStrategy::Pure);
}

// The entry point discharges an unhandled operation with a runtime trap.
#[test]
fn effectful_program_routes_to_the_state_lowering() {
    let operation = sym("ask");
    let effect = sym("Ask");
    let mut env = VerifyEnv::new();
    env.insert_operation(
        operation,
        OperationSig::new(Vec::new(), Vec::new(), int(), Label::bare(effect)),
    );
    let body = TypedComp::new(
        CompSig::new(int(), EffRow::singleton(effect)),
        TypedCompKind::Do {
            operation,
            instantiation: Vec::new(),
            args: Vec::new(),
        },
    );
    let main = TypedCoreFn::new(
        sym("main"),
        Vec::new(),
        body,
        CoreFnSig::new(
            Vec::new(),
            Vec::new(),
            CompSig::new(int(), EffRow::singleton(effect)),
        ),
        0,
    );
    let out = assert_lowering(vec![main], &env, &BTreeMap::new());
    assert_eq!(out.strategy(), StateFusion);
}

#[test]
fn direct_io_survives_state_lowering_reification() {
    let flags = DynFlags::default();
    let compiled = typed_from_source(
        r"effect Ask
  ask() : Int

fn main() =
  let answer = ask()
  println(answer)
",
    );
    let (typed, env, ctors, grades) = compiled;
    let out = assert_typed_lowering(typed, &env, &ctors, &flags, &grades);
    assert_eq!(out.strategy(), StateFusion);
}

#[test]
fn an_open_callback_row_coalesces_into_the_monadic_ambient() {
    let flags = DynFlags::default();
    let (typed, env, ctors, grades) = typed_from_source(
            include_str!("../fixtures/programs/unformatted/effect_lower/an_open_callback_row_coalesces_into_the_monadic_ambient.pr"),
        );
    let out = assert_typed_lowering(typed, &env, &ctors, &flags, &grades);
    assert_eq!(out.strategy(), StateFusion);
    let use_fn = out
        .core()
        .functions()
        .iter()
        .find(|function| function.name().as_str() == "use")
        .expect("use survives reachability");
    assert!(use_fn
        .sig()
        .body()
        .effects()
        .label_names()
        .contains(&sym("IO")));
}

// Compile source through the real front end so fixtures carry the exact
// desugar shapes: parse -> resolve -> desugar -> typecheck ->
// elaborate_typed.
fn assert_program_lowering(src: &str) -> TypedLowering {
    assert_compiled_lowering(typed_from_program(src))
}

fn assert_source_lowering(src: &str) -> TypedLowering {
    assert_compiled_lowering(typed_from_source(src))
}

fn assert_compiled_lowering(
    compiled: (
        TypedCore<Elaborated>,
        VerifyEnv,
        BTreeMap<String, CtorInfo>,
        OpGrades,
    ),
) -> TypedLowering {
    let (typed, env, ctors, grades) = compiled;
    if let Err(violations) = audit_typed_core(&typed, &env) {
        panic!("compiled fixture is invalid: {violations:#?}");
    }
    let flags = DynFlags::default();
    let out = lower_effects(typed, &env, &ctors, &flags, &grades).expect("typed lowering succeeds");
    if let Err(violations) = audit_typed_core(out.core(), out.env()) {
        panic!("lowered typed Core is invalid: {violations:#?}");
    }
    prism::core::residual_effects(&out.core().clone().erase())
        .expect("typed lowering must eliminate raw effects");
    out
}

// Reading a durable memo decodes its value through a serialization
// dictionary. Constructing the dictionary must leave its methods' rows
// intact even when the driver performs IO to load the snapshot.
#[test]
fn durable_get_preserves_the_payload_and_dictionary_rows() {
    let compiled = typed_from_program(
        r#"
import Incr (..)

fn main() =
  let answer = run_incr_durable("memo.snap", "read") fn
    let n = input(41)
    get(memo(\() -> get(n) + 1))
  println(answer)
"#,
    );
    let get = compiled
        .0
        .functions()
        .iter()
        .find(|f| f.name().as_str() == "Incr.get")
        .expect("the fixture must call the polymorphic reader");
    assert!(
        matches!(get.sig().body().result(), CoreType::Source(Type::Var(_))),
        "reader result: {:?}",
        get.sig().body().result()
    );
    let lowered = assert_compiled_lowering(compiled);
    assert_eq!(lowered.strategy(), StateFusion);
}

// A loop-free var program: the var handler erases to a mutable cell on
// both sides and the residue classifies pure, byte-identically (fresh
// `{n}@cell` names included).
#[test]
fn var_block_erases_to_a_cell() {
    let out = assert_source_lowering(
        r"fn main() : Int ! {} =
  var x := 1
  x := 2
  x
",
    );
    assert_eq!(out.strategy(), EffectStrategy::Pure);
}

// Nested vars erase inside out, keeping the two cells distinct.
#[test]
fn nested_var_blocks_erase_to_two_cells() {
    let out = assert_source_lowering(
        r"fn main() : Int ! {} =
  var x := 1
  var y := 10
  x := y + 1
  y := x + 1
  x + y
",
    );
    assert_eq!(out.strategy(), EffectStrategy::Pure);
}

// A guard `return` with no loop: the return handler erases to `Step`
// threading and a seed unwrap.
#[test]
fn guard_return_erases_to_step_threading() {
    let out = assert_source_lowering(
        r"fn classify(n : Int) : Int =
  if n < 0 then
    return 0 - 1
  1

fn main() : Int = classify(0 - 8)
",
    );
    assert_eq!(out.strategy(), EffectStrategy::Pure);
}

// A return inside a match arm threads through the arm.
#[test]
fn return_in_match_arm_erases() {
    let out = assert_source_lowering(
        r"fn describe(n : Int) : Int =
  match n of
    0 => return 100
    _ => n * 2

fn main() : Int = describe(0)
",
    );
    assert_eq!(out.strategy(), EffectStrategy::Pure);
}

// Promotion passes the bound and initial counter directly to the loop driver.
#[test]
fn break_loop_erases_to_a_driver() {
    let out = assert_program_lowering(include_str!(
        "../fixtures/programs/effect_lower/break_loop_erases_to_a_driver.pr"
    ));
    assert_eq!(out.strategy(), EffectStrategy::Pure);
    let functions = out.core().functions();
    let lookup = |name| functions.iter().find(|f| f.name() == name).unwrap();
    let mut tail = lookup(sym("count_to")).body();
    while let TypedCompKind::Bind(init, _, rest) = tail.kind() {
        assert_eq!(init.sig().result(), &int());
        tail = rest;
    }
    let TypedCompKind::Call { callee, args, .. } = tail.kind() else {
        panic!("expected a tail call with the promoted counter: {tail:?}");
    };
    assert!(matches!(args.as_slice(), [bound, _] if *bound == var("n", int())));
    assert!(lookup(*callee).params().iter().all(|p| p.ty() == &int()));
}

// A tail-resumptive reader: the clause answers its operation and resumes in
// tail position, so no continuation is ever reified and the consolidated state
// route takes the whole program.
#[test]
fn the_default_route_is_the_consolidated_state_route() {
    let (typed, env, ctors, grades) = typed_from_program(include_str!(
        "../fixtures/programs/unformatted/effect_lower/ask_reader.pr"
    ));
    let out = assert_typed_lowering(typed, &env, &ctors, &DynFlags::default(), &grades);
    assert_eq!(out.strategy(), EffectStrategy::StateFusion);
}

// The signature prepass replaces `run`'s source residual row with a fresh
// ambient row. An unchanged polymorphic call retains that row in its explicit
// Core instantiation, both inside a handler clause and after the handle, so
// the substitution has to cover the entire typed body before the threading
// rewrite. Both fixture bodies must verify independently.
#[test]
fn residual_rows_are_rewritten_through_the_whole_body() {
    let fixtures = [
        include_str!("../cases/run/evidence_residual_row_clause.pr"),
        include_str!("../cases/run/evidence_residual_row_after_handle.pr"),
    ];
    for src in fixtures {
        let (typed, env, ctors, grades) = typed_from_program(src);
        let default = assert_typed_lowering(typed, &env, &ctors, &DynFlags::default(), &grades);
        assert_eq!(default.strategy(), EffectStrategy::StateFusion);
    }
}

// A callback stored in data is recovered through a pattern, so the flow plan
// cannot attach one exact runtime convention to it. Even when every concrete
// callback is pure, the stored effectful witness is authoritative after that
// extraction.
#[test]
fn declared_effectful_callbacks_hidden_in_data_verify() {
    let src = include_str!("../cases/run/row_widen_named_effect_list.pr");
    let (typed, env, ctors, grades) = typed_from_program(src);
    let flags = DynFlags::default();
    let lowered = assert_typed_lowering(typed, &env, &ctors, &flags, &grades);
    assert_eq!(lowered.strategy(), StateFusion);
}

// A stream producer returns an effectful thunk rather than performing in
// the producer call itself. The signature plan must widen that returned
// thunk from `flow.ret`, then carry the new witness through map/filter
// calls and their handler clauses.
#[test]
fn returned_stream_thunks_thread_by_value() {
    let (typed, env, ctors, grades) = typed_from_program(include_str!(
        "../../examples/fixtures/compiler/stream_fuse.pr"
    ));
    let out = assert_typed_lowering(typed, &env, &ctors, &DynFlags::default(), &grades);
    assert_eq!(out.strategy(), EffectStrategy::StateFusion);
}

// A whole arena program through the production pipeline, and the first higher-order
// handler program to lower exactly. Preparation rewrites the constructors
// `build` and `scratch` allocate into `alloc`/`init_at` and re-verifies; the
// threading then carries the `Alloc` clause `with_arena` installs down to
// them, including through `body`, the thunk parameter `with_arena` forces.
//
// That last step is what this pins. `body : () -> a ! {Alloc}` is a rank-2
// position: its ambient row is bound inside the parameter's own type, and the
// caller's thunk and the callee's declared parameter are minted by different
// passes that share no counter, so they agree only because the row is named
// by the operations it carries rather than by a counter.
#[test]
fn arena_program_lowers_exactly() {
    let (typed, env, ctors, grades) = typed_from_program(include_str!(
        "../fixtures/programs/unformatted/effect_lower/arena_program_lowers_exactly.pr"
    ));
    let out = assert_typed_lowering(typed, &env, &ctors, &DynFlags::default(), &grades);
    assert_eq!(out.strategy(), EffectStrategy::StateFusion);
}

#[test]
fn arena_preparation_rewrites_constructors_and_verifies() {
    let src = include_str!(
        "../fixtures/programs/unformatted/effect_lower/arena_program_lowers_exactly.pr"
    );
    let (typed, mut env, _, _) = typed_from_program(src);
    // The production seam (`prepare` in this module) seeds the region-hook
    // signatures before invoking the pass; a direct invocation must too.
    arena::insert_builtin_sigs(&mut env);
    let before = typed.clone().erase();
    let prepared = arena::prepare(typed.functions().to_vec(), &env).expect("preparation");
    assert_eq!(audit_typed_core(&prepared, &env), Ok(()));
    assert!(
        prepared
            .functions()
            .iter()
            .any(|function| contains_init_at(function.body())),
        "arena preparation must introduce InitAt"
    );
    let after = prepared.erase();
    assert_ne!(after, before, "an arena program must be rewritten");
}

// The no-op path: a program that never installs an `Alloc` handler must come
// through arena preparation untouched, which is what keeps the whole non-arena
// corpus byte-identical.
#[test]
fn a_program_without_an_arena_is_untouched_by_preparation() {
    let (typed, env, _, _) = typed_from_program("fn main() : List(Int) = Cons(1, Nil)\n");
    let before = typed.clone().erase();
    let prepared = arena::prepare(typed.functions().to_vec(), &env).expect("preparation");
    assert_eq!(prepared.erase(), before);
}

// A production State fixture must route through the typed State path.
fn assert_state_fusion_routes(src: &str) {
    let out = assert_program_lowering(src);
    assert_eq!(
        out.strategy(),
        EffectStrategy::StateFusion,
        "the fixture must exercise the State production path"
    );
}

// A `get`/`put` handler interpreting state by parameter passing must produce
// a verified effect-free tree.
#[test]
fn threading_eff_state_verifies_and_eliminates_effects() {
    let src = include_str!(
        "../fixtures/programs/effect_lower/threading_eff_state_verifies_and_eliminates_effects.pr"
    );
    let (typed, env, ctors, grades) = typed_from_program(src);
    let flags = DynFlags::default();
    let (threaded, threaded_env) = threaded_state_typed(typed, &env, &ctors, &flags, &grades)
        .expect("the typed program lowers")
        .expect("and the state engine threads this program");
    assert_eq!(audit_typed_core(&threaded, &threaded_env), Ok(()));
    prism::core::residual_effects(&threaded.erase()).expect("no raw effects survive");
}

// The writer, the other answer convention: the threaded accumulator is itself
// the answer, its return clause is the identity transformer and is absorbed,
// and the accumulator is a list rather than an `Int`, so nothing about the
// threading may assume the shape `eff_state` happens to have.
#[test]
fn threading_a_writer_verifies() {
    assert_threading_verifies(include_str!(
        "../fixtures/programs/effect_lower/threading_a_writer_verifies.pr"
    ));
}

// A stream chain: `srange` returns an escaping producer thunk (a lambda that
// performs `emit` when forced), so the thunk gains evidence and accumulator
// parameters, `sfold`'s parameter declares the threaded type, and the force
// site inside the fold handle appends the matching arguments. This is the
// shape the whole `srange`-based corpus is built from.
#[test]
fn threading_a_stream_chain_verifies() {
    assert_threading_verifies("fn main() = println(srange(1, 5).ssum())\n");
}

// The forwarder and the escaping thunk together: `smap` re-emits under fresh
// shadowing evidence, and both the source and the mapped stream are escaping
// thunks. Producer, map and fold collapse to one loop.
#[test]
fn threading_a_mapped_stream_verifies() {
    assert_threading_verifies(
        r"fn dbl(n) = n * 2

fn main() = println(srange(1, 5).smap(dbl).ssum())
",
    );
}

// Early termination through the `Step` protocol: `stake` drops its
// continuation after three elements, so every producer threads `Step` and
// stops on `SDone`, the take's evidence pairs its counter with the
// downstream state, and the fold's evidence becomes `Step`-aware. The whole
// pipeline still collapses to one loop.
#[test]
fn threading_a_take_verifies() {
    assert_threading_verifies("fn main() = println(srange(1, 10).stake(3).ssum())\n");
}

// The corpus take program whole: folds, maps, filters, takes, collects, a
// seeded sfold, and a for-loop control consumer, mixed in one program. This
// is `tests/cases/run/stream_take.pr` inlined (never `include_str!`: paths
// outside the compiler source roots are invisible to the gate cache).
//
#[test]
fn threading_the_take_corpus_program_verifies() {
    assert_threading_verifies(include_str!(
        "../fixtures/programs/effect_lower/threading_the_take_corpus_program_verifies.pr"
    ));
}

// Every public corpus program routed through state threading, plus the two
// compiler-only stream fixtures, read from the tree and checked one by one.
// This is the population, not a sample, so a threading change that loses any
// one of them fails at its source. Read at run time rather than `include_str!`;
// this is an always-run library test, not a cached native verdict.
#[test]
fn production_state_corpus_routes_and_eliminates_effects() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let corpus = [
        "examples/eff_state.pr",
        "examples/eff_writer.pr",
        "examples/interaction.pr",
        "examples/param_effects.pr",
        "examples/fixtures/compiler/stream_fold.pr",
        "examples/streams.pr",
        "examples/fixtures/compiler/stream_ufcs.pr",
        "tests/cases/run/comp_map_once.pr",
        "tests/cases/run/fold_chains.pr",
        "tests/cases/run/stream_take.pr",
        "tests/cases/run/streams_edge.pr",
    ];
    for path in corpus {
        let src = fs::read_to_string(root.join(path)).unwrap_or_else(|e| panic!("{path}: {e}"));
        let (typed, env, ctors, grades) = typed_from_program(&src);
        let flags = DynFlags::default();
        let threaded = lower_effects(typed, &env, &ctors, &flags, &grades)
            .unwrap_or_else(|e| panic!("{path}: the typed production path fails: {e:?}"));
        assert_eq!(threaded.strategy(), EffectStrategy::StateFusion);
        assert_eq!(
            audit_typed_core(threaded.core(), threaded.env()),
            Ok(()),
            "{path}: typed State output must verify"
        );
        prism::core::residual_effects(&threaded.core().clone().erase())
            .unwrap_or_else(|error| panic!("{path}: {error}"));
    }
}

// The threaded corpus must verify before the path stamps `EffectLowered`;
// this runs per program so a violation names its program.
#[test]
fn threaded_state_corpus_verifies() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let corpus = [
        "examples/eff_state.pr",
        "examples/eff_writer.pr",
        "examples/interaction.pr",
        "examples/param_effects.pr",
        "examples/fixtures/compiler/stream_fold.pr",
        "examples/streams.pr",
        "examples/fixtures/compiler/stream_ufcs.pr",
        "tests/cases/run/comp_map_once.pr",
        "tests/cases/run/fold_chains.pr",
        "tests/cases/run/stream_take.pr",
        "tests/cases/run/streams_edge.pr",
    ];
    let mut failures = Vec::new();
    for path in corpus {
        let src = fs::read_to_string(root.join(path)).unwrap_or_else(|e| panic!("{path}: {e}"));
        let (typed, env, ctors, grades) = typed_from_program(&src);
        let flags = DynFlags::default();
        let (threaded, env2) = threaded_state_typed(typed, &env, &ctors, &flags, &grades)
            .unwrap_or_else(|e| panic!("{path}: lowering fails: {e:?}"))
            .unwrap_or_else(|| panic!("{path}: declines"));
        if let Err(violations) = audit_typed_core(&threaded, &env2) {
            failures.push(format!(
                "{path}: {} violations, first three: {:#?}",
                violations.len(),
                &violations[..violations.len().min(3)]
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn threaded_state_bind_rows_cover_transformed_children() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for path in ["examples/eff_state.pr", "examples/param_effects.pr"] {
        let src = fs::read_to_string(root.join(path)).unwrap_or_else(|e| panic!("{path}: {e}"));
        let (typed, env, ctors, grades) = typed_from_program(&src);
        let (threaded, env2) =
            threaded_state_typed(typed, &env, &ctors, &DynFlags::default(), &grades)
                .unwrap_or_else(|e| panic!("{path}: lowering fails: {e:?}"))
                .unwrap_or_else(|| panic!("{path}: state engine declines"));
        if let Err(violations) = audit_typed_core(&threaded, &env2) {
            panic!("{path}: transformed Bind hides child effects: {violations:#?}");
        }
    }
}

// Exercise the State engine directly and require its witness and erased
// residual invariants.
fn assert_threading_verifies(src: &str) {
    let (typed, env, ctors, grades) = typed_from_program(src);
    let flags = DynFlags::default();
    let (threaded, threaded_env) = threaded_state_typed(typed, &env, &ctors, &flags, &grades)
        .expect("the typed program lowers")
        .expect("and the state engine threads this program");
    assert_eq!(audit_typed_core(&threaded, &threaded_env), Ok(()));
    prism::core::residual_effects(&threaded.erase()).expect("no raw effects survive");
}

// A `get`/`put` handler interpreting state by parameter passing: each clause
// returns a transformer `\s -> ..` and `k(v)(s)` threads the state forward.
// The return clause `\(_s) -> r` is a get-style transformer, so the answer is
// the producer value rather than the accumulator.
#[test]
fn parameter_passing_state_handler_routes() {
    assert_state_fusion_routes(include_str!(
        "../fixtures/programs/effect_lower/parameter_passing_state_handler_routes.pr"
    ));
}

#[test]
fn native_function_answer_region_matches_the_typed_production_route() {
    let src = include_str!(
        "../fixtures/programs/effect_lower/threading_eff_state_verifies_and_eliminates_effects.pr"
    );
    assert_program_lowering(src);
}

#[test]
fn returned_thunk_preserves_its_own_io_row() {
    let src = include_str!("../fixtures/tier_cross/returned_io_thunk.pr");
    let (source, env, ctors, grades) = typed_from_source(src);
    let flags = DynFlags {
        quiet: true,
        ..DynFlags::default()
    };
    let out = assert_typed_lowering(source, &env, &ctors, &flags, &grades);
    assert_eq!(out.strategy(), StateFusion);
    let make = out
        .core()
        .functions()
        .iter()
        .find(|function| function.name().as_str() == "make")
        .expect("make remains reachable through its first-class reference");
    assert_eq!(make.sig().body().effects(), &EffRow::Empty);
    let CoreType::Thunk(sig) = make.sig().body().result() else {
        panic!("make returns a thunk")
    };
    let CoreType::Function(fun) = sig.result() else {
        panic!("expected a callback")
    };
    assert!(fun.body().effects().label_names().contains(&sym("IO")));
}

#[test]
fn one_producer_answer_chain_sets_the_convention_for_the_whole_program() {
    let writer = include_str!("../fixtures/programs/effect_lower/writer.pr");
    let state = include_str!("../fixtures/programs/effect_lower/state.pr");

    assert_state_fusion_routes(&format!(
        r"{writer}
fn main() = println(sum(run_writer()))
"
    ));
    assert_state_fusion_routes(&format!(
        r"{state}
fn main() = println(run_counter(0))
"
    ));

    let (typed, env, ctors, grades) = typed_from_program(&format!(
        r"{writer}
{state}
fn main() =
  println(sum(run_writer()))
  println(run_counter(0))
"
    ));
    let flags = DynFlags::default();
    let out = assert_typed_lowering(typed, &env, &ctors, &flags, &grades);
    assert_eq!(out.strategy(), StateFusion);
}
#[test]
fn a_read_whose_value_is_computed_with_threads() {
    // The two programs differ only in the tail of `counter`, which is what
    // makes the pair worth more than either half: the handler, the operations
    // and the producers are identical, so the gate cannot be what separates
    // them. A bare read is coincident (a read returns the state); binding that
    // read and computing with it is not.
    let program = |tail: &str| {
        format!(
            include_str!("../fixtures/programs/unformatted/templates/state_tail.pr.in"),
            tail = tail
        )
    };
    assert_state_fusion_routes(&program("get()"));

    let (typed, env, ctors, grades) = typed_from_program(&program("let n = get()\n  n + 100"));
    let flags = DynFlags::default();
    let out = assert_typed_lowering(typed, &env, &ctors, &flags, &grades);
    assert_eq!(out.strategy(), StateFusion);
}

// Two independent chains, each folding its own effect at its own accumulator
// type. Nothing ties the two accumulators together: no producer is latent in
// both operations, so `p1` threads an `Int` and `p2` a `Bool`.
//
// The accumulator is therefore a property of a producer's own operations, not
// of the program: reading every fold clause in the program and demanding one
// type incorrectly declines this fusible program.
#[test]
fn two_chains_fold_at_their_own_accumulator_types() {
    assert_state_fusion_routes(include_str!(
        "../fixtures/programs/effect_lower/two_chains_fold_at_their_own_accumulator_types.pr"
    ));
}

// The same independent-operation boundary through escaping producer thunks.
// Each dynamic application passes only the evidence carried by the forced
// thunk; the other chain's globally numbered evidence is neither in scope nor
// part of the widened thunk signature.
#[test]
fn two_escaping_chains_pass_only_their_carried_evidence() {
    assert_state_fusion_routes(include_str!(
        "../fixtures/programs/effect_lower/two_escaping_chains_pass_only_their_carried_evidence.pr"
    ));
}

// A writer, the other answer convention: the return clause `\(log) -> log` is
// the identity transformer, so the threaded accumulator is itself the answer.
// One handler, several fold clauses, and a `Cons` accumulator rather than an
// `Int` all ride the same gate.
#[test]
fn writer_handler_routes() {
    assert_state_fusion_routes(include_str!(
        "../fixtures/programs/effect_lower/writer_handler_routes.pr"
    ));
}

// A var in scope of a genuinely multishot handler must NOT erase (a cell
// would share state across resumptions that must remain independent).
#[test]
fn multishot_scope_blocks_var_erasure() {
    let src = include_str!(
        "../fixtures/programs/unformatted/effect_lower/multishot_scope_blocks_var_erasure.pr"
    );
    let (typed, env, ctors, grades) = typed_from_source(src);
    if let Err(violations) = audit_typed_core(&typed, &env) {
        panic!("compiled fixture is invalid: {violations:#?}");
    }
    let flags = DynFlags::default();
    let out = assert_typed_lowering(typed, &env, &ctors, &flags, &grades);
    assert_eq!(out.strategy(), StateFusion);
}

// The clause classification, not the declared grade, decides multishot
// membership. A stale `once` grade on a clause that resumes twice must not
// re-admit var erasure: erasing would share one cell across resumptions the
// pure semantics keeps independent, and the miscompile would only surface in
// release builds if the disagreement were guarded by a debug assertion.
#[test]
fn a_multishot_clause_outranks_a_stale_once_grade() {
    let src = include_str!(
        "../fixtures/programs/unformatted/effect_lower/multishot_scope_blocks_var_erasure.pr"
    );
    let (typed, env, ctors, mut grades) = typed_from_source(src);
    grades.insert(sym("flip"), Grade::Once);
    let flags = DynFlags::default();
    let recognized = assert_typed_lowering(typed, &env, &ctors, &flags, &grades).strategy();
    assert_ne!(
        recognized,
        EffectStrategy::Pure,
        "a twice-resuming clause must block var erasure whatever the grade says"
    );
}

// Effects hiding inside thunks and constructor fields are still seen by
// the raw-effects scan.
#[test]
fn raw_effects_sees_through_thunks() {
    let operation = sym("ask");
    let effect = sym("Ask");
    let do_node = TypedComp::new(
        CompSig::new(int(), EffRow::singleton(effect)),
        TypedCompKind::Do {
            operation,
            instantiation: Vec::new(),
            args: Vec::new(),
        },
    );
    let thunk = TypedValue::new(
        CoreType::Thunk(Box::new(do_node.sig().clone())),
        TypedValueKind::Thunk(Box::new(do_node)),
    );
    assert!(raw_effects(&ret(thunk.clone())));
    // An unboxed carrier is still a carrier: a thunk hidden in an unboxed
    // tuple field must not slip past the scan.
    let field_type = Type::Fun(Vec::new(), EffRow::singleton(effect), Box::new(Type::Int));
    let unboxed = TypedValue::new(
        CoreType::Source(Type::UnboxedTuple(vec![field_type])),
        TypedValueKind::UnboxedTuple(vec![thunk]),
    );
    assert!(raw_effects(&ret(unboxed)));
    assert!(!raw_effects(&ret(lit(1))));
    let _ = TypedPattern::Wild;
}

#[test]
fn lowering_supports_a_closure_hidden_behind_boundary_variables() {
    let out = assert_program_lowering(include_str!(
        "../fixtures/programs/effect_lower/closure_hidden_behind_boundary_variables.pr"
    ));
    assert_eq!(out.strategy(), StateFusion);
}

fn dynamic_application_program(value: &str, consumer: &str) -> String {
    format!(
        include_str!("../fixtures/programs/unformatted/templates/log_consumer.pr.in"),
        consumer = consumer,
        value = value
    )
}

#[test]
fn lowering_supports_a_closure_returned_by_dynamic_application() {
    let source = dynamic_application_program("make_through(\\() -> \\() -> 7)", "invoke");
    let out = assert_program_lowering(&source);
    assert_eq!(out.strategy(), StateFusion);
}

#[test]
fn scalar_dynamic_application_preserves_the_local_split() {
    let source = dynamic_application_program("make_through(\\() -> 7)", "identity");
    let out = assert_program_lowering(&source);
    assert_eq!(out.strategy(), StateFusion);
}

#[test]
fn applying_the_returned_closure_recovers_its_scalar_result() {
    let source = dynamic_application_program("invoke(make_through(\\() -> \\() -> 7))", "identity");
    let out = assert_program_lowering(&source);
    assert_eq!(out.strategy(), StateFusion);
}

#[test]
fn lowering_supports_a_closure_returned_through_resume() {
    let source =
        include_str!("../fixtures/programs/effect_lower/closure_returned_through_resume.pr");
    let out = assert_program_lowering(source);
    assert_eq!(out.strategy(), StateFusion);
}

#[test]
fn state_backed_mixed_routes_and_is_exact() {
    let src = include_str!("../cases/run/local_mono_combined.pr");
    let out = assert_program_lowering(src);
    assert_eq!(out.strategy(), StateFusion);
}

#[test]
fn mixed_with_an_evidence_rest_routes_and_verifies() {
    let src = include_str!("../fixtures/programs/unformatted/effect_lower/mixed_with_an_evidence_rest_routes_and_verifies.pr");
    let (typed, env, ctors, grades) = typed_from_program(src);
    let out = assert_typed_lowering(typed, &env, &ctors, &DynFlags::default(), &grades);
    assert_eq!(out.strategy(), StateFusion);
    assert_eq!(audit_typed_core(out.core(), out.env()), Ok(()));
}

#[test]
fn mixed_retags_direct_and_tuple_carried_closures_exactly() {
    let src = include_str!("../fixtures/tier_cross/tuple_callbacks.pr");
    assert_program_lowering(src);
}

#[test]
fn mixed_region_retains_its_direct_io_row_exactly() {
    let src = include_str!("../cases/run/local_mono_combined.pr").replace(
        "fn logged() =\n",
        r#"fn logged() =
  println("inside")
"#,
    );
    let out = assert_program_lowering(&src);
    let logged = out
        .core()
        .functions()
        .iter()
        .find(|function| function.name().as_str() == "logged")
        .expect("the handler survives");
    assert!(logged
        .sig()
        .body()
        .effects()
        .label_names()
        .contains(&Sym::from(names::IO_EFFECT)));
}

fn reify_flags() -> DynFlags {
    DynFlags {
        quiet: true,
        ..DynFlags::default()
    }
}

fn assert_reified_landing(src: &str) -> TypedLowering {
    let (source, env, ctors, grades) = typed_from_program(src);
    let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    assert_eq!(out.strategy(), StateFusion);
    assert!(functions_use_constructor(out.core().functions(), "EOp"));
    out
}

#[test]
fn a_pure_cleanup_can_be_drained_by_a_catcher_that_performs_io() {
    assert_reified_landing(
        include_str!("../fixtures/programs/effect_lower/a_pure_cleanup_can_be_drained_by_a_catcher_that_performs_io.pr"),
    );
}

#[test]
fn multishot_clause_reifies_on_the_state_route() {
    assert_reified_landing(include_str!(
        "../fixtures/programs/effect_lower/multishot_clause_reifies_on_the_state_route.pr"
    ));
}

#[test]
fn a_resumed_abort_uses_the_same_queue_as_the_suspended_producer() {
    assert_reified_landing(include_str!("../fixtures/tier_cross/abort_after_resume.pr"));
}

#[test]
fn recursive_mappers_capture_the_producers_evidence() {
    let (source, env, ctors, grades) = typed_from_program(include_str!(
        "../fixtures/language/recursion/scheme_effects.pr"
    ));
    let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    assert_eq!(out.strategy(), StateFusion);
}

#[test]
fn state_on_either_side_of_a_multishot_handler_uses_cells() {
    assert_reified_landing(include_str!(
        "../fixtures/language/multishot/state_placement.pr"
    ));
}

#[test]
fn an_escaping_abort_discards_the_pending_count() {
    assert_reified_landing(include_str!(
        "../fixtures/tier_cross/abort_skips_effects.pr"
    ));
}

#[test]
fn threaded_operation_beside_a_reified_one_lands() {
    assert_reified_landing(include_str!(
        "../fixtures/programs/effect_lower/threaded_operation_beside_a_reified_one_lands.pr"
    ));
}

#[test]
fn thunk_valued_performer_reifies_at_its_declared_type() {
    assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/thunk_valued_performer_reifies_at_its_declared_type.pr"),
    );
}

// A memo thunk handed to `Incr.memo` is stored and forced later, so it reaches
// the parameter as a cell bridged at the source row, `Fail` included. The
// threaded callee spells that row without the fused label, and the bridge is
// re-aimed at it.
#[test]
fn a_memo_thunk_that_may_fail_lands_on_the_state_route() {
    assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/a_memo_thunk_that_may_fail_lands_on_the_state_route.pr"),
    );
}

// The same shape with a memo thunk that also prints: its cell widens to the
// ambient row while threading, which leaves its bridge an identity.
#[test]
fn a_memo_thunk_that_prints_lands_on_the_state_route() {
    assert_reified_landing(include_str!(
        "../fixtures/programs/effect_lower/a_memo_thunk_that_prints_lands_on_the_state_route.pr"
    ));
}

// A handler over a thunk parameter typed over a bare row variable, whose
// result mentions that variable: the parameter is read as cells because the
// flow says every thunk reaching it is rebuilt, and the driver is quantified
// as the function it is minted inside.
#[test]
fn row_polymorphic_handle_site_reifies_with_a_quantified_driver() {
    assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/row_polymorphic_handle_site_reifies_with_a_quantified_driver.pr"),
    );
}

// A `var` handler that runs under a multishot operation: the operation
// arrives in a thunk parameter, so the state handle is met inside cells and
// becomes a driver over cells of its own, forwarding the multishot operation
// outward. Each resumption then gets its own state, printing [1, 1].
#[test]
fn state_handle_nested_under_a_multishot_operation_reifies() {
    assert_reified_landing(
        include_str!("../fixtures/programs/effect_lower/state_handle_nested_under_a_multishot_operation_reifies.pr"),
    );
}

// A scheduler host quantified over a row tail beyond the reified effect and
// `IO`: the island row is spelled under that tail, calls back into the host
// from cells subtract the labels the extension added and close the tail, and
// a command value whose row argument is a representation phantom passes to a
// consumer spelling the residual row.
#[test]
fn row_tailed_scheduler_host_reifies_over_a_phantom_row_carrier() {
    assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/row_tailed_scheduler_host_reifies_over_a_phantom_row_carrier.pr"),
    );
}

// A latent operation at the entry point wraps `main` in a fault handle, and
// that handle is promoted because its body reaches the reified `yield`: the
// whole of `main` becomes cells at its own site row, which carries the `IO`
// its prints perform while the island's row is empty. The scheduler's cells
// are read at the wider row through a representation conversion.
#[test]
fn entry_fault_handle_reads_island_cells_at_the_site_row() {
    assert_reified_landing(include_str!("../fixtures/programs/unformatted/effect_lower/entry_fault_handle_reads_island_cells_at_the_site_row.pr"));
}

// Every capability operation is reified by the replay handlers, so no named
// function is a member of the island: the only performer is the thunk `main`
// hands the world handler, and its body performs real IO through `record`.
// A thunk literal handed to a cells position is a member without a name, and
// the island's row names what its body keeps.
#[test]
fn a_handed_thunk_literal_contributes_its_row_to_the_island() {
    assert_reified_landing(include_str!("../fixtures/programs/effect_lower/a_handed_thunk_literal_contributes_its_row_to_the_island.pr"));
}

// A forwarding wrapper around a reified body: its resuming arms re-perform the
// operation and its never-arm runs a cleanup before re-raising. The handle is
// promoted because its body reaches the reified `yield`, so how its arms agree
// is never asked of the threaded fold. The cleanup thunk is typed over the row
// variable the carrying body also spells, but the flow says nothing reified
// reaches it, so its force is direct code.
#[test]
fn a_forwarding_wrapper_with_a_never_arm_and_a_direct_cleanup_reifies() {
    assert_reified_landing(include_str!("../fixtures/programs/unformatted/effect_lower/a_forwarding_wrapper_with_a_never_arm_and_a_direct_cleanup_reifies.pr"));
}

// A reified island resumes by applying its queue and re-entering its driver,
// and its cells compose through `ebind`: every hop is a call, so without the
// trampoline a long forwarding chain runs the stack out.
#[test]
fn a_reified_island_installs_the_trampoline() {
    let src = include_str!(
        "../fixtures/programs/effect_lower/a_reified_island_installs_the_trampoline.pr"
    );
    let landed = assert_reified_landing(src);
    assert!(
        landed
            .core()
            .functions()
            .iter()
            .any(|f| f.name().as_str() == "prism_drive"),
        "the landed island is driven by the trampoline loop"
    );
}

// The reified set is keyed by operation, not by handler: a multishot handler
// of `peek` in one function makes every performer of `peek` cells code, and a
// tail-resumptive handler of the same operation over a direct loop elsewhere
// is promoted rather than folded. The loop's lowered signature answers a
// cell, which pins the boundary as measured, not as local.
#[test]
fn an_independent_multishot_handler_reifies_a_direct_loop_over_the_same_operation() {
    let landed = assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/an_independent_multishot_handler_reifies_a_direct_loop_over_the_same_operation.pr"),
    );
    let count = landed
        .core()
        .functions()
        .iter()
        .find(|f| f.name().as_str() == "count")
        .expect("the direct loop survives lowering under its own name");
    assert!(
        matches!(
            count.sig().body().result(),
            CoreType::Lowered(LoweredType::Eff(_))
        ),
        "the direct loop over a reified operation answers a cell: {:?}",
        count.sig().body().result()
    );
}

// A stream handler whose answer is typed over its own row quantifier, read by
// a consumer that is quantified the same way: the caller instantiates both
// quantifiers at the reified effect, so the thunks the driver's clauses build
// and the reads the consumer performs are cells on both sides, and the host
// that instantiates them reads the consumer's answer through a runner. The
// consumer being direct while the handler consumed the effect gave native
// output that disagreed with the interpreter (a cell read as a step tag).
#[test]
fn a_handler_answering_over_its_quantifier_and_its_consumer_are_members() {
    let out = assert_reified_landing(
        include_str!("../fixtures/programs/effect_lower/a_handler_answering_over_its_quantifier_and_its_consumer_are_members.pr"),
    );
    let answers_cells: BTreeMap<&str, bool> = out
        .core()
        .functions()
        .iter()
        .map(|f| {
            (
                f.name().as_str(),
                abi::answers_with_effect_cell(f.sig().body().result()),
            )
        })
        .collect();
    for member in ["leaves", "to_stream", "same"] {
        assert_eq!(
            answers_cells.get(member),
            Some(&true),
            "{member} answers cells"
        );
    }
    assert_eq!(
        answers_cells.get("main"),
        Some(&false),
        "the entry is read by the runtime"
    );
}

fn answers_cells_by_name(out: &TypedLowering) -> BTreeMap<&str, bool> {
    out.core()
        .functions()
        .iter()
        .map(|f| {
            (
                f.name().as_str(),
                abi::answers_with_effect_cell(f.sig().body().result()),
            )
        })
        .collect()
}

const FIRST_INSTANCE: usize = 1;
const STREAM_HOST: &str =
    include_str!("../fixtures/programs/unformatted/effect_lower/stream_host.pr");

// A mutually recursive pair of direct functions with different arities,
// reached only from an unexecuted branch under a multishot handler: the pair
// answers plain values, so its tail calls are a native loop and not bounces,
// and the island lands. Seeding the trampoline's bounce set with every
// function declined this program as an island the trampoline refuses.
#[test]
fn a_direct_cycle_behind_an_unexecuted_multishot_branch_is_not_bounced() {
    let out = assert_reified_landing(
        include_str!("../fixtures/programs/effect_lower/a_direct_cycle_behind_an_unexecuted_multishot_branch_is_not_bounced.pr"),
    );
    let answers_cells = answers_cells_by_name(&out);
    assert_eq!(answers_cells.get("probe_it"), Some(&true));
    for direct in ["direct_a", "direct_b"] {
        assert_eq!(
            answers_cells.get(direct),
            Some(&false),
            "{direct} stays direct code"
        );
    }
}

// A closed-row forwarder: a handler declared over `{Gen, Peek}` that answers
// `yield` and lets `peek` pass to the multishot handler outside it. The
// forwarder is a member by its spelled label, with no row quantifier
// involved, and the outer driver resumes it twice.
#[test]
fn a_forwarder_over_a_closed_row_lands() {
    let out = assert_reified_landing(include_str!(
        "../fixtures/programs/effect_lower/a_forwarder_over_a_closed_row_lands.pr"
    ));
    let answers_cells = answers_cells_by_name(&out);
    assert_eq!(answers_cells.get("work"), Some(&true));
    assert_eq!(answers_cells.get("count_yields"), Some(&true));
    assert_eq!(answers_cells.get("main"), Some(&false));
}

// A host quantified over the reified effect is instantiated once at the
// reified row and once at the empty row, in either order. Both
// instantiations of the host answer cells, and the pure one is read through a
// runner rather than folded.
#[test]
fn a_reifying_and_a_pure_instantiation_of_one_host_land_in_either_order() {
    for tail in [
        r"fn main() =
  println(total(to_stream(\() -> count(3))))
  println(total(to_stream(\() -> ())))
",
        r"fn main() =
  println(total(to_stream(\() -> ())))
  println(total(to_stream(\() -> count(3))))
",
    ] {
        let out = assert_reified_landing(&format!("{STREAM_HOST}\n{tail}"));
        let answers_cells = answers_cells_by_name(&out);
        assert_eq!(answers_cells.get("to_stream"), Some(&true));
        // The two readers need distinct conventions. The original accepts
        // plain continuations, the closed instance accepts cell producers.
        let loud = names::carrier_instance("total", FIRST_INSTANCE);
        assert_eq!(answers_cells.get("total"), Some(&false));
        assert_eq!(answers_cells.get(loud.as_str()), Some(&true));
        assert_eq!(answers_cells.get("main"), Some(&false));
    }
}

// The calling convention is recorded per named call. A host answering cells
// that is passed as a function value reaches the lowering as a lambda that
// calls the host by name at the reader's instantiation, so the edge the
// convention needs is there, and the reader is cloned at that row. The
// program lands, and the host is a member on both of its uses.
#[test]
fn a_cells_answering_host_passed_as_a_value_calls_it_by_name() {
    let out = assert_reified_landing(&format!(
        r"{STREAM_HOST}
fn apply(f, t) = f(t)

fn main() =
  println(total(to_stream(\() -> count(3))))
  println(total(apply(to_stream, \() -> count(2))))
"
    ));
    let answers_cells = answers_cells_by_name(&out);
    assert_eq!(answers_cells.get("to_stream"), Some(&true));
    assert_eq!(answers_cells.get("main"), Some(&false));
}

fn contains_bind_of(comp: &TypedComp, name: &str) -> bool {
    if matches!(comp.kind(), TypedCompKind::Bind(_, binder, _) if binder.name().as_str() == name) {
        return true;
    }
    let mut found = false;
    walk::each_subterm(comp, &mut |child| found |= contains_bind_of(child, name));
    found
}

// A parameter read as direct code, applied through a `let` alias that shares
// the driver's row quantifier with the cells. The alias is read by its type,
// not by the parameter's reading: giving the alias the parameter's reading
// made the record clauses of the replay corpus fail verification, because
// their resume thunks are bound to a name before they are applied and that
// name is the site the native corpus validated. The alias survives to the
// typed lowering, so the shape is exercised rather than folded away.
#[test]
fn a_direct_parameter_applied_through_an_alias_lands() {
    let out = assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/a_direct_parameter_applied_through_an_alias_lands.pr"),
    );
    let with_cleanup = out
        .core()
        .functions()
        .iter()
        .find(|f| f.name().as_str() == "with_cleanup")
        .expect("the driver survives under its own name");
    assert!(
        contains_bind_of(with_cleanup.body(), "c"),
        "the alias of the direct parameter is still bound in the lowered driver"
    );
}

/// A landed driver whose parameters keep their declared thunk types over the
/// quantifier, read at each instantiation, and whose answer is cells.
fn assert_answers_cells(out: &TypedLowering, name: &str) {
    let f = out
        .core()
        .functions()
        .iter()
        .find(|f| f.name().as_str() == name)
        .expect("the driver survives under its own name");
    assert!(
        matches!(f.sig().body().result(), CoreType::Lowered(_)),
        "`{name}` answers cells, not the declared word"
    );
    for param in f.params() {
        assert!(
            matches!(param.ty(), CoreType::Thunk(_)),
            "`{name}` keeps its thunk parameters at their declared types"
        );
    }
}

// The alias fixture with a second reified effect instantiating the driver's
// quantifier from outside: `cleanup` is typed over `e`, carries nothing, and
// is built by its caller at a row naming `Tick`. The driver must read it at
// that row.
#[test]
fn an_alias_of_a_parameter_over_an_instantiated_quantifier_lands() {
    let out = assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/an_alias_of_a_parameter_over_an_instantiated_quantifier_lands.pr"),
    );
    assert_answers_cells(&out, "with_cleanup");
}

// The replay recorder: its one parameter over the quantifier is the thunk
// its handle drives, forced once, and its answer is not typed over the
// quantifier, so the handle consumes the operations it answers and the
// recorder's clauses stay direct, with the threaded evidence in the
// resumption's type out of cells code. Read from the tree so the pin follows
// the stdlib.
#[test]
fn the_replay_recorder_consumes_on_its_driven_quantifier() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let src =
        fs::read_to_string(root.join("examples/record_replay.pr")).expect("the corpus program");
    let (source, env, ctors, grades) = typed_from_program(&src);
    assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    assert_reified_landing(&src);
}

// A parameter typed over the driver's own quantifier, read after the handle
// that answers the reified effect. Its caller builds it at a row naming the
// effect, so the callee reads cells there even though its own handle has
// already answered them: subtracting the handled effect from the quantifier
// read `b` as direct code and returned a heap cell as the `Int`.
#[test]
fn a_parameter_read_past_a_driver_on_its_own_quantifier_lands() {
    let out = assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/a_parameter_read_past_a_driver_on_its_own_quantifier_lands.pr"),
    );
    assert_answers_cells(&out, "run_both");
}

// The same parameter read inside the handle's body, beside the one the
// clauses answer.
#[test]
fn a_parameter_read_beside_a_driver_on_its_own_quantifier_lands() {
    assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/a_parameter_read_beside_a_driver_on_its_own_quantifier_lands.pr"),
    );
}

// The driver instantiated at two rows from one caller: the one naming the
// reified effect reads its parameters as cells, the empty one as direct code.
#[test]
fn a_driver_instantiated_at_two_rows_lands_at_each() {
    assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/a_driver_instantiated_at_two_rows_lands_at_each.pr"),
    );
}

// The parameter read on the branch the driver does not take.
#[test]
fn two_drivers_forcing_different_parameters_over_one_quantifier_land() {
    let src = include_str!("../fixtures/programs/unformatted/effect_lower/two_drivers_forcing_different_parameters_over_one_quantifier_land.pr");
    let out = assert_reified_landing(src);
    assert_answers_cells(&out, "run_two");
}

#[test]
fn a_branch_reading_a_parameter_past_a_driver_lands() {
    assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/a_branch_reading_a_parameter_past_a_driver_lands.pr"),
    );
}

#[test]
fn a_foreign_effect_beside_a_driver_verifies() {
    for src in [
        include_str!("../fixtures/tier_cross/foreign_pair.pr"),
        include_str!("../fixtures/tier_cross/foreign_choice.pr"),
    ] {
        let (source, env, ctors, grades) = typed_from_program(src);
        assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    }
}

// Branches threaded at distinct open tails: one answers the reified effect
// on the quantifier, the other forwards a foreign one. The producer's own
// residual joins the receiver's row, so both branches run at one row and
// the single-resume driver threads as plain state.
#[test]
fn branches_threaded_at_distinct_tails_land() {
    let (source, env, ctors, grades) = typed_from_program(include_str!(
        "../fixtures/programs/unformatted/effect_lower/branches_threaded_at_distinct_tails_land.pr"
    ));
    let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    assert_eq!(out.strategy(), StateFusion);
}

// A foreign effect read past a single-resume driver on the driver's own
// quantifier: the handle's residual row keeps the quantifier and the scope
// it is threaded in runs at the receiver's row, which the residual joins.
#[test]
fn a_handle_at_a_row_its_scope_joins_lands() {
    let (source, env, ctors, grades) = typed_from_program(include_str!(
        "../fixtures/programs/unformatted/effect_lower/a_handle_at_a_row_its_scope_joins_lands.pr"
    ));
    let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    assert_eq!(out.strategy(), StateFusion);
}

// The parameter counts of every callable stored in a `ctor` cell of the
// lowered program, in construction order.
fn stored_callable_arities(out: &TypedLowering, ctor: &str) -> Vec<usize> {
    fn callable_arity(ty: &CoreType) -> Option<usize> {
        match ty {
            CoreType::Thunk(inner) => match inner.result() {
                CoreType::Function(fun) => Some(fun.params().len()),
                _ => None,
            },
            CoreType::Source(Type::Fun(params, _, _)) => Some(params.len()),
            _ => None,
        }
    }
    fn in_value(value: &TypedValue, ctor: &str, out: &mut Vec<usize>) {
        let TypedValueKind::Ctor { name, fields, .. } = value.kind() else {
            return;
        };
        if name.as_str() == ctor {
            out.extend(fields.iter().filter_map(|f| callable_arity(f.ty())));
        }
        for field in fields {
            in_value(field, ctor, out);
        }
    }
    fn in_comp(comp: &TypedComp, ctor: &str, out: &mut Vec<usize>) {
        walk::each_value(comp, &mut |value| in_value(value, ctor, out));
        walk::each_subcomp(comp, &mut |child| in_comp(child, ctor, out));
    }
    let mut arities = Vec::new();
    for f in out.core().functions() {
        in_comp(f.body(), ctor, &mut arities);
    }
    arities
}

const GEN: &str = include_str!("../fixtures/programs/unformatted/effect_lower/gen.pr");

// A callable stored in a constructor cell and forced after projection takes
// exactly one evidence parameter beyond its source arity, whether the cell
// is a newtype or a field nested inside another constructor. The lowered
// program is audited by the independent verifier against the widened
// declarations, so the store and the force site agree by construction.
#[test]
fn stored_callables_take_one_evidence_parameter_at_landing() {
    for (src, ctor, arity) in [
        (
            include_str!("../fixtures/programs/effect_lower/stored_newtype.pr"),
            "Act",
            1,
        ),
        (
            include_str!("../fixtures/programs/effect_lower/stored_nested.pr"),
            "Inner",
            1,
        ),
        // A carrier stored through a generic type argument is declared by
        // the constructor's scheme at that argument, so the store widens it
        // exactly as a field the constructor spells itself.
        (
            include_str!("../fixtures/programs/effect_lower/stored_generic.pr"),
            "Box",
            1,
        ),
        // The same beside a second operation on the accumulator channel: the
        // stored carrier takes both operations' evidence and the accumulator.
        (
            include_str!("../fixtures/programs/effect_lower/stored_accumulator.pr"),
            "Box",
            3,
        ),
        // A value-channel carrier forced inside a scope threading an
        // accumulator takes its one evidence and no accumulator: the force
        // site hands what the carrier's own type declares, not what the
        // scope around it threads.
        (
            include_str!("../fixtures/programs/effect_lower/stored_value_in_accumulator.pr"),
            "Box",
            1,
        ),
    ] {
        let (source, env, ctors, grades) = typed_from_program(src);
        let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
        assert_eq!(out.strategy(), StateFusion, "{ctor}");
        assert_eq!(stored_callable_arities(&out, ctor), vec![arity], "{ctor}");
    }
}

// A head or tail inside a scope threading an accumulator that performs only
// a value-channel operation, through a named producer or a stored carrier,
// takes that operation's evidence exactly as it would in a value scope: the
// accumulator passes through it, and its answer is read beside it.
// An operation's parameter is not a store position. A carrier handed
// through one reads back in the clause at the row the clause was elaborated
// at, while the store that keeps it and the perform sites that hand it name
// their own, and widened carriers at different rows are different types with
// no subtyping between them. A payload carrying the operation's own effect
// mentions the operation's own row quantifier, which makes the operation
// reified: the payload is cells, and the fold threads what is left.
#[test]
fn a_carrier_payload_over_the_operation_own_effect_reifies() {
    assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/a_carrier_payload_over_the_operation_own_effect_reifies.pr"),
    );
}

// A payload carrying another fused effect names no quantifier of its own
// operation, so nothing makes the operation reified, and the store the
// clause keeps it in is refused by name before anything is threaded.
#[test]
fn a_carrier_payload_over_another_fused_effect_verifies() {
    let src = include_str!("../fixtures/tier_cross/operation_carrier.pr");
    let (source, env, ctors, grades) = typed_from_program(src);
    assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
}

#[test]
fn value_channel_heads_inside_a_state_scope_take_their_evidence() {
    const TICK: &str = include_str!("../fixtures/programs/effect_lower/tick.pr");
    for (name, body) in [
        (
            "named head",
            r"fn g() : Int ! {Gen} = gen() + gen()

fn force() : Int ! {Gen, Tick} =
  let a = g()
  a + tick()

",
        ),
        (
            "named tail",
            r"fn g() : Int ! {Gen} = gen() + gen()

fn force() : Int ! {Gen, Tick} =
  let t = tick()
  g() + t

",
        ),
        (
            "carrier tail",
            include_str!("../fixtures/programs/unformatted/effect_lower/value_channel_heads_inside_a_state_scope_take_their_evidence.pr"),
        ),
    ] {
        let src = format!("{GEN}{body}{TICK}");
        let (source, env, ctors, grades) = typed_from_program(&src);
        let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
        assert_eq!(
            out.strategy(),
            StateFusion,
            "{name}",
        );
    }
}

#[test]
fn stores_without_one_convention_verify() {
    let src = include_str!("../fixtures/tier_cross/mixed_stores.pr");
    let (source, env, ctors, grades) = typed_from_program(src);
    assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
}

// A producer under several aborts has no one stop to step onto, so the
// aborts are reified: the handle answering them drives cells, and the
// program still reaches threaded state.
#[test]
fn two_aborts_in_one_producer_land_on_the_reified_route() {
    let src = include_str!("../fixtures/programs/unformatted/effect_lower/two_aborts_in_one_producer_land_on_the_reified_route.pr");
    assert_reified_landing(src);
}

// Two aborts each raised by a producer of its own and joined only at the
// handle answering both: the scope under that handle reaches two aborts, so
// they are reified together.
#[test]
fn two_aborts_joined_at_one_handle_land_on_the_reified_route() {
    let src = include_str!("../fixtures/programs/unformatted/effect_lower/two_aborts_joined_at_one_handle_land_on_the_reified_route.pr");
    assert_reified_landing(src);
}

// A handle inside a live scope that discharges the scope's abort has no
// threading arm: the accumulator threaded past it cannot survive the abort
// inside a step. The abort and the operation that accumulator is threaded
// for are reified together, and the fold answering that operation drives
// the cells.
#[test]
fn an_abort_discharged_inside_a_state_producer_lands_on_the_reified_route() {
    let src = include_str!("../fixtures/programs/effect_lower/an_abort_discharged_inside_a_state_producer_lands_on_the_reified_route.pr");
    assert_reified_landing(src);
}

// The channel of an operation is decided once for the program, so a direct
// consumer of an operation another handler folds over an Int has no seed of
// that type to thread. Its operations are reified instead: each handle
// answers its own performs from the queue.
#[test]
fn a_consumer_of_an_operation_pinned_elsewhere_lands_on_the_reified_route() {
    let src = include_str!("../fixtures/programs/effect_lower/a_consumer_of_an_operation_pinned_elsewhere_lands_on_the_reified_route.pr");
    assert_reified_landing(src);
}

// A while loop's condition is a producing head of a thunk parameter: not a
// read, not a write, and not unit, so an accumulator alone cannot rebuild
// it. The scope carries the accumulator and the value side by side instead,
// which needs no reified continuation.
#[test]
fn a_while_head_over_state_threads_a_pair() {
    let src =
        include_str!("../fixtures/programs/effect_lower/a_while_head_over_state_threads_a_pair.pr");
    let (source, env, ctors, grades) = typed_from_program(src);
    for erasures in [false, true] {
        let flags = DynFlags {
            erasures,
            quiet: true,
            ..DynFlags::default()
        };
        let out = assert_typed_lowering(source.clone(), &env, &ctors, &flags, &grades);
        assert_eq!(out.strategy(), StateFusion, "erasures = {erasures}");
    }
}

// A producer's closed declared row keeps labels the fold does not answer.
// Those labels stand ahead of the ambient in the producer's row, so the IO
// it performs at its own top level types there, and a caller instantiates
// the ambient at its row less what the producer already spells.
#[test]
fn a_state_producer_keeps_its_declared_residual_labels() {
    let src = include_str!(
        "../fixtures/programs/effect_lower/a_state_producer_keeps_its_declared_residual_labels.pr"
    );
    let (source, env, ctors, grades) = typed_from_program(src);
    for erasures in [false, true] {
        let flags = DynFlags {
            erasures,
            quiet: true,
            ..DynFlags::default()
        };
        let out = assert_typed_lowering(source.clone(), &env, &ctors, &flags, &grades);
        assert_eq!(out.strategy(), StateFusion, "erasures = {erasures}");
    }
}

// A `var` is a cell by the time the reified rewrite sees the scope that
// declares it: reading and writing the cell performs nothing reified, so a
// direct scope carries those computations as it carries any other value
// traffic.
#[test]
fn a_var_cell_read_in_a_direct_scope_lands_on_the_reified_route() {
    let src = include_str!("../fixtures/programs/effect_lower/a_var_cell_read_in_a_direct_scope_lands_on_the_reified_route.pr");
    assert_reified_landing(src);
}

// A bare-row thunk parameter forced under a var-cell handler: nothing in
// the forwarder's scope fixes `cput`'s effect parameter, so the forwarder
// binds a quantifier for it and the call under the handler instantiates
// that quantifier from the row it hands over. Both channels: the put-only
// twin's clause has no result to keep generic.
#[test]
fn a_bare_row_carrier_with_an_unfixed_effect_parameter_lands() {
    let run_cell = include_str!("../fixtures/programs/unformatted/effect_lower/run_cell.pr");
    for tick in [
        r"fn tick(v : Int) : Int ! {Cell(Int)} =
  cput(cget() + 1)
  v

",
        r"fn tick(v : Int) : Int ! {Cell(Int)} =
  cput(v)
  v

",
        r"fn tick(v : Int) : Int ! {Cell(Int)} =
  v + cget()

",
    ] {
        let src = format!(
            r"{run_cell}{tick}fn main() =
  let r = run_cell(0, \() -> apply(\(a, b) -> tick(a + b), 1, 2))
  println(r)
"
        );
        let (source, env, ctors, grades) = typed_from_program(&src);
        for erasures in [false, true] {
            let flags = DynFlags {
                erasures,
                quiet: true,
                ..DynFlags::default()
            };
            let out = assert_typed_lowering(source.clone(), &env, &ctors, &flags, &grades);
            assert_eq!(out.strategy(), StateFusion, "erasures = {erasures}: {tick}");
        }
    }
}

// An operation whose parameter mentions the operation's own row quantifier:
// no clause type fixes that quantifier from the forwarder's scope, so the
// operation is reified and its payload is cells. The payload names an effect
// the fold threads, whose evidence the forwarder's caller made: it runs at
// the row that evidence is typed at, the caller is credited with what it
// performs, and the forwarder reads it through its gained ambient.
#[test]
fn an_operation_own_row_quantifier_in_a_parameter_reifies() {
    assert_reified_landing(include_str!("../fixtures/programs/effect_lower/an_operation_own_row_quantifier_in_a_parameter_reifies.pr"));
}

// The same forwarder with a generic clause row: the forwarder's own handle
// answers the reified operation over its quantifier, the payload is written
// where the caller's handler for the threaded effect lives, and a thunk
// built there that performs nothing threaded runs at the island's row.
#[test]
fn a_payload_forwarder_with_a_generic_clause_row_reifies() {
    assert_reified_landing(include_str!("../fixtures/programs/unformatted/effect_lower/a_payload_forwarder_with_a_generic_clause_row_reifies.pr"));
}

// A mask resolves statically on the state route: its body threads under the
// evidence the innermost handler hides, here `outer`'s parameter, so the call
// to `inner` reaches `main`'s handler and the mask lowers to nothing.
#[test]
fn a_masked_effect_threads_the_skipped_handlers_evidence() {
    let src = include_str!("../fixtures/programs/effect_lower/a_masked_effect_threads_the_skipped_handlers_evidence.pr");
    let (source, env, ctors, grades) = typed_from_program(src);
    let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    assert_eq!(out.strategy(), StateFusion);
}

// A mask whose skipped handler lies outside the function takes that
// handler's evidence as a second parameter for the same operation, the one
// its innermost evidence hides, so the caller hands both handlers in.
#[test]
fn a_mask_past_the_functions_own_handlers_takes_both_evidences() {
    let src = include_str!("../fixtures/programs/effect_lower/a_mask_past_the_functions_own_handlers_takes_both_evidences.pr");
    let (source, env, ctors, grades) = typed_from_program(src);
    let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    assert_eq!(out.strategy(), StateFusion);
}

// A recursive masking function hands its own two evidences to itself.
#[test]
fn a_recursive_mask_hands_both_evidences_down() {
    let src = include_str!("../fixtures/programs/unformatted/effect_lower/a_recursive_mask_hands_both_evidences_down.pr");
    let (source, env, ctors, grades) = typed_from_program(src);
    let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    assert_eq!(out.strategy(), StateFusion);
}

// A masking lambda handed to a parameter typed with the doubled row: the
// parameter carries one evidence slot per occurrence of the label.
#[test]
fn a_masking_thunk_crosses_a_doubled_row_parameter() {
    let src = include_str!(
        "../fixtures/programs/effect_lower/a_masking_thunk_crosses_a_doubled_row_parameter.pr"
    );
    let (source, env, ctors, grades) = typed_from_program(src);
    let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    assert_eq!(out.strategy(), StateFusion);
}

// A mask under an open tail reaches the outer handler while the tail's own
// effect passes through to its handler further out.
#[test]
fn a_mask_under_an_open_tail_reaches_the_outer_handler() {
    let src = include_str!("../fixtures/programs/unformatted/effect_lower/a_mask_under_an_open_tail_reaches_the_outer_handler.pr");
    let (source, env, ctors, grades) = typed_from_program(src);
    let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    assert_eq!(out.strategy(), StateFusion);
}

#[test]
fn masks_cross_state_handlers_via_reified_continuations() {
    for src in [
        include_str!("../fixtures/tier_cross/masked_state.pr"),
        include_str!("../fixtures/tier_cross/masked_resume.pr"),
    ] {
        assert_reified_landing(src);
    }
}

// A state producer with an open declared row names its own ambient, so a
// consumer it calls returns at that ambient rather than a second open tail.
#[test]
fn a_state_producer_with_an_open_row_calls_a_consumer_at_its_ambient() {
    let src = include_str!("../fixtures/programs/effect_lower/a_state_producer_with_an_open_row_calls_a_consumer_at_its_ambient.pr");
    let (source, env, ctors, grades) = typed_from_program(src);
    let out = assert_typed_lowering(source, &env, &ctors, &reify_flags(), &grades);
    assert_eq!(out.strategy(), StateFusion);
}

// An open-row adapter whose direct clause performs an operation a downstream
// handler threads as state: the clause holds no accumulator to hand that
// operation, so its own operation reifies, and the island closes over the
// state handler its clause performs into.
#[test]
fn an_open_row_adapter_over_a_state_consumer() {
    let src = include_str!(
        "../fixtures/programs/effect_lower/an_open_row_adapter_over_a_state_consumer.pr"
    );
    assert_reified_landing(src);
}

// The same adapter resuming from inside a thunk: the clause is reified on
// its own account, and the state operation it performs still joins its
// island rather than leaving the driver's body at a row its signature lost.
#[test]
fn a_thunk_resuming_adapter_over_a_state_consumer() {
    assert_reified_landing(
        include_str!("../fixtures/programs/unformatted/effect_lower/a_thunk_resuming_adapter_over_a_state_consumer.pr"),
    );
}

// A multishot adapter performing a state operation: the island closure is
// what keeps the verifier from seeing a driver whose body keeps `Tell`.
#[test]
fn resuming_into_a_state_body_does_not_make_a_direct_clause_an_island() {
    // The resumption's type carries the row of the rest of the handled body,
    // here `tick`, which the outer handler folds. Resuming is not the clause
    // performing `tick`: the inner handle stays threaded, and nothing is
    // reified.
    let src = include_str!("../fixtures/programs/effect_lower/resuming_into_a_state_body_does_not_make_a_direct_clause_an_island.pr");
    let (source, env, ctors, grades) = typed_from_program(src);
    {
        let flags = reify_flags();
        let out = assert_typed_lowering(source, &env, &ctors, &flags, &grades);
        assert_eq!(out.strategy(), StateFusion);
        assert!(
            !functions_use_constructor(out.core().functions(), "EOp"),
            "the direct clause was promoted to a cell"
        );
    }
}

#[test]
fn a_multishot_adapter_over_a_state_consumer() {
    assert_reified_landing(include_str!(
        "../fixtures/programs/effect_lower/a_multishot_adapter_over_a_state_consumer.pr"
    ));
}

const SETTLED_READ: &str = "an operation cell reached a site whose row admits none";

fn comp_mentions_str(comp: &TypedComp, needle: &str) -> bool {
    let mut found = false;
    walk::each_value(comp, &mut |value| {
        found |= value_mentions_str(value, needle);
    });
    walk::each_subcomp(comp, &mut |child| found |= comp_mentions_str(child, needle));
    found
}

fn value_mentions_str(value: &TypedValue, needle: &str) -> bool {
    match value.kind() {
        TypedValueKind::Str(text) => text.contains(needle),
        TypedValueKind::Thunk(body) => comp_mentions_str(body, needle),
        TypedValueKind::Ctor { fields, .. }
        | TypedValueKind::Tuple(fields)
        | TypedValueKind::UnboxedTuple(fields) => {
            fields.iter().any(|field| value_mentions_str(field, needle))
        }
        TypedValueKind::UnboxedRecord(fields) => fields
            .iter()
            .any(|(_, field)| value_mentions_str(field, needle)),
        TypedValueKind::Reinterpret(inner)
        | TypedValueKind::LoweredRepr { value: inner, .. }
        | TypedValueKind::NewtypeRepr { value: inner, .. } => value_mentions_str(inner, needle),
        _ => false,
    }
}

// The functions whose lowered bodies read a cells thunk through a settled
// plain adapter: the adapter forces the cells thunk and reads the value out
// of the pure cell, and its operation arm is the ICE no admitted row reaches.
fn settled_readers(out: &TypedLowering) -> Vec<String> {
    out.core()
        .functions()
        .iter()
        .filter(|function| comp_mentions_str(function.body(), SETTLED_READ))
        .map(|function| function.name().as_str().to_string())
        .collect()
}

// A combinator (`rw_try`) quantified over the rule's row builds its result
// thunk as cells where the row reifies, and `main` hands that result to a
// reader (`rw_bottom_up` instantiated at a row admitting nothing reified)
// whose own type spells a plain thunk. The hand-off must settle the cells
// result rather than pass it plain: passing it plain read the pure cell as
// the value natively while every verifier passed, since a cells thunk and a
// plain one are the same machine word. The settled reader drives the cells
// at the island's row and is bridged back to the declared type. The corpus
// program is read from the tree (its imports are outside the compiler source
// roots).
#[test]
fn a_cells_combinator_result_settles_at_its_plain_reader() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let src = fs::read_to_string(root.join("tests/cases/run/rewrite_strategies.pr")).unwrap();
    let (typed, env, ctors, grades) = typed_from_program(&src);
    let out = assert_typed_lowering(typed, &env, &ctors, &reify_flags(), &grades);
    assert_eq!(out.strategy(), StateFusion);
    let readers = settled_readers(&out);
    assert!(
        readers.iter().any(|name| name == "main"),
        "`main` must settle the combinator's cells result before handing it to a plain reader: {readers:?}"
    );
}

#[test]
fn returned_masking_lambda_keeps_both_evidence_arguments() {
    assert_program_lowering(include_str!(
        "../fixtures/language/soundness/returned_mask.pr"
    ));
}

#[test]
fn shared_cell_producer_preserves_lexical_callback_rows() {
    for source in [
        include_str!("../fixtures/programs/effect_lower/shared_cell_pure.pr"),
        include_str!("../fixtures/programs/effect_lower/shared_cell_delayed.pr"),
        include_str!("../fixtures/programs/effect_lower/shared_cell_wrapped.pr"),
    ] {
        assert_source_lowering(source);
    }
}

#[test]
fn forwarded_callback_shares_the_expected_prefix() {
    assert_program_lowering(include_str!(
        "../fixtures/programs/effect_lower/forwarded_prefix.pr"
    ));
}
