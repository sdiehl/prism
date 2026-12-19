#[path = "../../../../../../tests/support/stack_gate.rs"]
mod gate;

use super::*;
use Comp::{Bind, Call, Force, Io, Prim, Return};
use CorePass::{Cse, Inline, Simplify};
use Value::{Int, Var};

fn function(name: &str, params: &[&str], body: Comp) -> CoreFn {
    CoreFn {
        name: name.into(),
        params: params.iter().copied().map(Sym::new).collect(),
        body,
        dict_arity: 0,
    }
}

fn bind(rhs: Comp, x: &str, body: Comp) -> Comp {
    Bind(Box::new(rhs), x.into(), Box::new(body))
}
fn var(x: &str) -> Value {
    Var(x.into())
}
fn read() -> Comp {
    Io(IoOp::ReadInt, vec![])
}
fn div(n: i64) -> Comp {
    Prim(CoreOp::Div, Int(n), var("y"))
}

fn check(pass: CorePass, a: Comp, b: Comp) -> Verdict {
    let f = function("f", &["x", "y"], a);
    let g = function("f", &["x", "y"], b);
    compare(
        f.name,
        &BTreeMap::from([(f.name, &f)]),
        &BTreeMap::from([(g.name, &g)]),
        pass,
    )
}

const RESULT: Verdict = Verdict::Invalid("changed result");
const TRACE: Verdict = Verdict::Invalid("changed effect or trap trace");

#[test]
fn constants_and_binder_positions() {
    let add = Prim(CoreOp::Add, Int(2), Int(3));
    assert_eq!(check(Simplify, add.clone(), Return(Int(5))), Verdict::Valid);
    assert_eq!(check(Simplify, add, Return(Int(6))), RESULT);
    let pair = Value::Tuple(vec![var("x"), var("y")]);
    let pat = CorePat::Tuple(vec![Some("u".into()), Some("v".into())]);
    let first = Comp::Case(pair, vec![(pat, Return(var("u")))]);
    assert_eq!(
        check(Simplify, first.clone(), Return(var("x"))),
        Verdict::Valid
    );
    assert_eq!(check(Simplify, first, Return(var("y"))), RESULT);
}

#[test]
fn closures_capture_the_definition_environment() {
    let thunk = Value::Thunk(Box::new(Comp::Lam(
        vec!["z".into()],
        Box::new(Return(var("x"))),
    )));
    let apply = Comp::App(Box::new(Force(var("f"))), vec![var("y")]);
    let original = bind(Return(thunk), "f", bind(Return(var("y")), "x", apply));
    assert_eq!(
        check(Inline, original.clone(), Return(var("x"))),
        Verdict::Valid
    );
    assert_eq!(check(Inline, original, Return(var("y"))), RESULT);
}

#[test]
fn inline_substitutes_once_and_freshens() {
    let callee = function(
        "callee",
        &["u"],
        bind(Return(Int(1)), "x", Return(var("u"))),
    );
    let program = |body| Core {
        fns: vec![function("caller", &["x"], body), callee.clone()],
    };
    let original = program(bind(read(), "arg", Call(callee.name, vec![var("arg")])));
    let fresh = program(bind(
        read(),
        "v",
        bind(Return(Int(1)), "fresh", Return(var("v"))),
    ));
    verify(Inline, &[Inline], &original, &fresh).unwrap();
    let repeated = program(bind(read(), "v", read()));
    let err = verify(Inline, &[Inline], &original, &repeated).unwrap_err();
    assert!(err.contains("Inline for caller: changed effect or trap trace"));
    let captured = program(bind(read(), "v", Return(var("x"))));
    assert!(verify(Inline, &[Inline], &original, &captured)
        .unwrap_err()
        .contains("caller: changed result"));
}

#[test]
fn effects_and_traps_are_strict() {
    let trap = Prim(CoreOp::Div, Int(1), Int(0));
    assert_eq!(check(Simplify, read(), bind(read(), "z", read())), TRACE);
    assert_eq!(
        check(
            Simplify,
            bind(read(), "z", trap.clone()),
            bind(trap.clone(), "z", read())
        ),
        TRACE
    );
    assert_eq!(
        check(Simplify, bind(trap.clone(), "z", read()), trap),
        Verdict::Valid
    );
    assert_eq!(
        check(Cse, bind(div(1), "z", div(2)), bind(div(2), "z", div(1))),
        TRACE
    );
    assert_eq!(check(Cse, bind(div(1), "z", div(1)), div(1)), TRACE);
}

#[test]
fn cse_shares_only_within_a_pure_region() {
    let add = Prim(CoreOp::Add, var("x"), Int(1));
    let shared = Return(var("saved"));
    let surround = |mid: Comp, last| bind(add.clone(), "saved", bind(mid, "z", last));
    let unit = Return(Value::Unit);
    assert_eq!(
        check(
            Cse,
            surround(unit.clone(), add.clone()),
            surround(unit, shared.clone())
        ),
        Verdict::Valid
    );
    for barrier in [read(), div(1)] {
        assert_eq!(
            check(
                Cse,
                surround(barrier.clone(), add.clone()),
                surround(barrier, shared.clone())
            ),
            Verdict::Unsupported("sharing across an effect or trap")
        );
    }
}

#[test]
fn cache_scopes_success_to_configuration_and_callees() {
    let program = |n| Core {
        fns: vec![
            function("cache_caller", &[], Call("leaf".into(), vec![])),
            function("leaf", &[], Return(Int(n))),
            function("unknown", &["x"], Force(var("x"))),
            function("loop", &[], Call("loop".into(), vec![])),
        ],
    };
    let before = program(1);
    let check = |passes: &[CorePass], after: &Core| {
        let mut r = Report::default();
        r.check(Inline, passes, &before, after).unwrap();
        r
    };
    let first = check(&[Inline], &before);
    assert_eq!((first.valid, first.unsupported, first.limited), (4, 0, 0));
    assert_eq!(check(&[Inline], &before).cached, 4);
    assert_eq!(check(&[Inline, Cse], &before).cached, 0);
    assert_eq!(check(&[Inline], &program(2)).invalid, 2);
    let broken = Core {
        fns: vec![function("dup", &[], read()); 2],
    };
    assert!(verify(Inline, &[Inline], &broken, &broken)
        .unwrap_err()
        .contains("infrastructure"));
}

#[test]
fn growing_terms_exhaust_the_arena() {
    let body = Return(Value::Tuple(
        (0..=NODES).map(|n| Value::U64(n as u64)).collect(),
    ));
    assert_eq!(check(Simplify, body.clone(), body), Verdict::Limited);
}

#[test]
fn nesting_past_the_limit_stops_within_a_small_stack() {
    gate::run(|| {
        let rhs_spine = (0..gate::DEPTH).fold(read(), |rhs, _| bind(rhs, "x", Return(var("x"))));
        assert_eq!(
            check(Simplify, rhs_spine.clone(), rhs_spine),
            Verdict::Limited
        );
        let body_spine = (0..gate::DEPTH).fold(Return(var("x")), |body, _| bind(read(), "x", body));
        assert_eq!(
            check(Simplify, body_spine.clone(), body_spine),
            Verdict::Limited
        );
        let nested = (0..gate::DEPTH).fold(var("x"), |v, _| Value::Tuple(vec![v]));
        let nested = Return(nested);
        assert_eq!(check(Simplify, nested.clone(), nested), Verdict::Limited);
    });
}

fn branch(cond: Value, yes: Comp, no: Comp) -> Comp {
    Comp::If(cond, Box::new(yes), Box::new(no))
}

#[test]
fn symbolic_branches_preserve_correlated_guards_and_effects() {
    let yes = Return(Int(1));
    let no = Return(Int(2));
    let original = branch(var("x"), yes.clone(), no.clone());
    let refined = branch(var("x"), branch(var("x"), yes.clone(), read()), no.clone());
    assert_eq!(check(Simplify, original.clone(), refined), Verdict::Valid);
    let wrong = branch(var("x"), yes.clone(), yes.clone());
    assert_eq!(check(Simplify, original.clone(), wrong), RESULT);
    let effect = branch(var("x"), yes, bind(read(), "unused", no));
    assert_eq!(check(Inline, original, effect), TRACE);
}

#[test]
fn symbolic_patterns_keep_tag_order_and_field_positions() {
    let pair = |a: &str, b: &str, result: &str| {
        Comp::Case(
            var("x"),
            vec![
                (
                    CorePat::Ctor("Pair".into(), vec![Some(a.into()), Some(b.into())]),
                    Return(var(result)),
                ),
                (CorePat::Wild, Return(Int(0))),
            ],
        )
    };
    let first = pair("a", "b", "a");
    assert_eq!(
        check(Inline, first.clone(), pair("c", "d", "c")),
        Verdict::Valid
    );
    assert_eq!(check(Inline, first.clone(), pair("c", "d", "d")), RESULT);
    assert_eq!(check(Inline, first, Return(Int(0))), RESULT);
    let tuple = |a: &str| {
        Comp::Case(
            var("x"),
            vec![(CorePat::Tuple(vec![None, Some(a.into())]), Return(var(a)))],
        )
    };
    assert_eq!(check(Simplify, tuple("u"), tuple("v")), Verdict::Valid);
}

#[test]
fn paths_and_unsupported_arms_never_count_as_proofs() {
    let opaque = branch(var("x"), Return(Int(1)), escaping());
    assert_eq!(
        check(Inline, opaque.clone(), opaque),
        Verdict::Unsupported("escaping closure")
    );
    let mut tree = Return(Int(0));
    for i in 0..=MAX_PATHS {
        let guard = Prim(CoreOp::Eq, var("y"), Int(i64::try_from(i).unwrap()));
        tree = bind(guard, "test", branch(var("test"), Return(Int(1)), tree));
    }
    assert_eq!(check(Simplify, tree.clone(), tree), Verdict::Limited);
}

#[test]
fn coverage_distinguishes_changed_and_cached_definitions() {
    let program = |body| Core {
        fns: vec![
            function("changed", &[], body),
            function("still", &[], Return(Int(0))),
            function("opaque", &["x"], escaping()),
        ],
    };
    let before = program(Prim(CoreOp::Add, Int(2), Int(3)));
    let after = program(Return(Int(5)));
    for cached in [0, 2] {
        let mut r = Report::default();
        r.check(Simplify, &[Simplify], &before, &after).unwrap();
        assert_eq!((r.changed, r.changed_valid, r.cached), (1, 1, cached));
        assert_eq!(r.reasons.get("escaping closure"), Some(&1));
    }
}

fn escaping() -> Comp {
    Return(Value::Tuple(vec![Value::Thunk(Box::new(read()))]))
}

#[test]
fn opaque_calls_preserve_target_arguments_order_and_multiplicity() {
    let call = |f, arg| Comp::App(Box::new(Force(var(f))), vec![Int(arg)]);
    let once = call("x", 1);
    assert_eq!(
        check(
            Inline,
            once.clone(),
            bind(Return(var("x")), "g", call("g", 1))
        ),
        Verdict::Valid
    );
    assert_eq!(check(Inline, once.clone(), call("y", 1)), TRACE);
    assert_eq!(check(Inline, once.clone(), call("x", 2)), TRACE);
    assert_eq!(
        check(Inline, once.clone(), bind(once.clone(), "_", once.clone())),
        TRACE
    );
    assert_eq!(
        check(
            Inline,
            bind(read(), "_", once.clone()),
            bind(once, "_", read())
        ),
        TRACE
    );
    let forwarded = Comp::App(
        Box::new(Force(var("x"))),
        vec![Value::Thunk(Box::new(read()))],
    );
    assert_eq!(
        check(Inline, forwarded.clone(), forwarded),
        Verdict::Unsupported("escaping closure")
    );
}

#[test]
fn returned_functions_keep_captures_and_delay_effects() {
    let closure = |param: &str, body| {
        Return(Value::Thunk(Box::new(Comp::Lam(
            vec![param.into()],
            Box::new(body),
        ))))
    };
    let identity = closure("z", Return(var("z")));
    assert_eq!(
        check(
            Simplify,
            identity.clone(),
            closure("fresh", Return(var("fresh")))
        ),
        Verdict::Valid
    );
    assert_eq!(
        check(Simplify, identity, closure("z", Return(var("x")))),
        RESULT
    );
    let early = bind(read(), "v", closure("z", Return(var("v"))));
    assert_eq!(check(Inline, early, closure("z", read())), TRACE);
}

#[test]
fn recursive_edges_preserve_arguments_and_the_return_path() {
    let recur = |arg| Call("f".into(), vec![arg, var("y")]);
    let body = |arg| branch(var("y"), recur(arg), Return(Int(0)));
    assert_eq!(
        check(Simplify, body(var("x")), body(var("x"))),
        Verdict::Valid
    );
    assert_eq!(check(Inline, body(var("x")), body(Int(0))), TRACE);
    assert_eq!(check(Simplify, recur(var("x")), Return(Int(0))), TRACE);
    assert_eq!(
        check(
            Inline,
            recur(var("x")),
            bind(recur(var("x")), "_", Return(Int(1)))
        ),
        RESULT
    );
}

#[test]
fn symbolic_projections_keep_their_field_identity() {
    let project = |field: &str| Comp::UnboxedProject(var("x"), field.into());
    assert_eq!(check(Simplify, project("a"), project("a")), Verdict::Valid);
    assert_eq!(check(Simplify, project("a"), project("b")), RESULT);
}

#[test]
fn byte_folds_use_utf8_offsets_and_keep_symbolic_inputs() {
    let text = Value::Str("é".into());
    let byte = |i| Comp::StrBuiltin(Builtin::ByteAt, vec![text.clone(), Int(i)]);
    for (i, expected) in [(-1, -1), (0, 195), (1, 169), (2, -1)] {
        assert_eq!(
            check(Simplify, byte(i), Return(Int(expected))),
            Verdict::Valid
        );
    }
    let len = Comp::StrBuiltin(Builtin::ByteLen, vec![text.clone()]);
    assert_eq!(check(Simplify, len.clone(), Return(Int(2))), Verdict::Valid);
    assert_eq!(check(Simplify, len, Return(Int(1))), RESULT);
    let eq = |arg| Comp::StrBuiltin(Builtin::StrEq, vec![text.clone(), arg]);
    assert_eq!(
        check(Simplify, eq(text.clone()), Return(Value::Bool(true))),
        Verdict::Valid
    );
    assert_eq!(check(Inline, eq(var("x")), eq(var("y"))), RESULT);
}

#[test]
fn numeric_lanes_and_potentially_trapping_calls_are_observable() {
    let neg = Comp::Neg(NegLane::Float, Value::Float(0.0));
    assert_eq!(
        check(Simplify, neg.clone(), Return(Value::Float(-0.0))),
        Verdict::Valid
    );
    assert_eq!(check(Simplify, neg, Return(Value::Float(0.0))), RESULT);
    let sqrt = |x| Comp::FloatBuiltin(FloatOp::Sqrt, x);
    assert_eq!(
        check(
            Inline,
            bind(Return(var("x")), "z", sqrt(var("z"))),
            sqrt(var("x"))
        ),
        Verdict::Valid
    );
    assert_eq!(check(Cse, sqrt(var("x")), sqrt(var("y"))), RESULT);
    let read_at = |i| Comp::StrBuiltin(Builtin::TbufGet, vec![var("x"), Int(i)]);
    assert_eq!(check(Inline, read_at(0), read_at(1)), TRACE);
    assert_eq!(
        check(
            Simplify,
            bind(read_at(0), "unused", Return(Int(0))),
            Return(Int(0))
        ),
        TRACE
    );
}
