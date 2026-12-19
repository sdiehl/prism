#[path = "../support/stack_gate.rs"]
mod gate;

use std::collections::BTreeMap;

use gate::{run, DEPTH};
use prism::core::hash::hash_program;
use prism::core::typed::{
    build_typed_owned, cse, inline, interchange, lower_effects, simplify, specialize::specialize,
    uniquify, verify, verify::core_subtype, CompSig, CoreFnSig, CoreType, VerifyEnv,
};
use prism::core::{
    pp_core, pp_core_pretty, CheckedHandler, Comp, Core, CoreFn, NativeShape, OpGrades, Value,
};
use prism::flags::DynFlags;
use prism::parse::parse;
use prism::store::{
    codec::{decode_def, encode_def, AnonEntry},
    CodecError,
};
use prism::syntax::{
    ast::{expr_depth, sp, Arm, Expr, HandlerArm, HandlerMode, Pattern, Span, Spanned, Sugar},
    desugar::{desugar, desugar_expr},
};
use prism::types::ty::{EffRow, Label};
use prism::types::{layout_of_type, layout_of_type_in, Dict, Repr, Type};
use prism_common::limits::{MAX_INSTANCE_DEPTH, MAX_OR_EXPANSION};
use prism_syntax::kind::Kind;

#[test]
fn nesting_diagnostic_precedes_tree_construction() {
    run(|| {
        for (open, close, leaf) in [
            ("fn f() = ", "", "1"),
            ("fn f(x : ", ") = x", "Int"),
            ("fn f(x) = match x of ", " => 1", "_"),
        ] {
            let source = format!(
                "{open}{}{leaf}{}{close}",
                "(".repeat(DEPTH),
                ")".repeat(DEPTH)
            );
            assert_eq!(parse(&source).unwrap_err().code(), "E7102");
        }
    });
}

#[test]
fn deeply_nested_product_layout() {
    run(|| {
        let mut ty = Type::Con("Boxed".into(), Vec::new());
        for _ in 0..DEPTH {
            ty = Type::UnboxedTuple(vec![ty]);
        }
        assert_eq!(layout_of_type(&ty).local().field_width_words(), None);
        assert_eq!(
            layout_of_type_in(&ty, |_| true).local().field_width_words(),
            Some(1)
        );
        let copy = ty.clone();
        assert_eq!(copy, ty);
        drop(ty);
        drop(copy);
    });
}

#[test]
fn deeply_nested_rows_and_binders() {
    run(|| {
        let mut row = EffRow::Empty;
        let mut ty = Type::Int;
        for _ in 0..DEPTH {
            row = EffRow::Extend(Label::bare("IO"), Box::new(row));
            ty = Type::Forall("a".into(), Box::new(ty));
        }
        assert_eq!(row, row.clone());
        assert_eq!(ty, ty.clone());
        assert!(Type::Tuple(vec![ty.clone()]) < Type::Tuple(vec![ty, Type::Int]));
    });
}

#[test]
fn long_statement_block() {
    run(|| {
        let statements = "  let _x = true\n".repeat(DEPTH);
        let source = format!(
            r"fn main() =
{statements}  _x
"
        );
        let parsed = parse(&source).unwrap();
        let body = desugar_expr(&parsed.program.fns[0].body).unwrap();
        assert_eq!(expr_depth(&body), DEPTH + 1);
        let (core, _, _) = prism::store_def_inputs(&source).unwrap();
        assert_eq!(core.fns.len(), 1);
        prism::check(&source).unwrap();
        #[cfg(feature = "native")]
        assert!(!prism::dump(prism::DumpPhase::Llvm, &source)
            .unwrap()
            .is_empty());
    });
}

#[test]
fn nested_handlers_and_expressions() {
    run(|| {
        let span = Span::empty(0);
        let mut term = sp(Expr::Unit, span);
        for _ in 0..DEPTH {
            let body = sp(Expr::Neg(Box::new(term)), span);
            term = sp(
                Expr::Handle(
                    Box::new(body),
                    vec![HandlerArm::Return(
                        "x".into(),
                        sp(Expr::Var("x".into()), span),
                    )],
                    HandlerMode::Exhaustive,
                ),
                span,
            );
        }
        let surface = term.clone();
        assert_eq!(expr_depth(&surface), expr_depth(&term));
        drop(term);
        let body = desugar_expr(&surface).unwrap();
        let copy = body.clone();
        assert_eq!(expr_depth(&surface), 2 * DEPTH + 1);
        assert_eq!(expr_depth(&body), expr_depth(&copy));
        assert_eq!(expr_depth(&copy), 2 * DEPTH + 1);
    });
}

#[test]
fn nested_match_pattern() {
    run(|| {
        let span = Span::empty(0);
        let mut pat = Spanned::new(Pattern::Wild, span);
        for _ in 0..DEPTH {
            pat = Spanned::new(Pattern::Ctor("Box".into(), vec![pat]), span);
        }
        let unit = sp(Expr::Unit, span);
        let arm = Arm {
            pat,
            guard: None,
            body: unit.clone(),
            alt: false,
        };
        let term = sp(Expr::Match(Box::new(unit), vec![arm]), span);
        let body = desugar_expr(&term).unwrap();
        let Expr::Match(_, arms) = &body.node else {
            panic!("expected match")
        };
        assert_eq!(Pattern::walk(&arms[0].pat).count(), DEPTH + 1);
    });
}

#[test]
fn alternating_thunks_and_computations() {
    run(|| {
        let mut term = Comp::Return(Value::Int(1));
        for _ in 0..DEPTH {
            term = Comp::Return(Value::Thunk(Box::new(term)));
        }
        let encoded = serde_json::to_vec(&term).unwrap();
        let decoded: Comp = serde_json::from_slice(&encoded).unwrap();
        assert_eq!(term, decoded);
        assert_eq!(encoded, serde_json::to_vec(&decoded).unwrap());
        let copy = term.clone();
        assert_eq!(copy, term);
        drop(term);
        drop(copy);
    });
}

#[test]
fn typed_bind_spine_round_trip() {
    run(|| {
        let mut body = Comp::Return(Value::Unit);
        for _ in 0..DEPTH {
            body = Comp::Bind(
                Box::new(Comp::Return(Value::Unit)),
                "x".into(),
                Box::new(body),
            );
        }
        typed_round_trip(body, true);
    });
}

#[test]
fn typed_handler_spine_round_trip() {
    run(|| {
        let mut body = Comp::Return(Value::Unit);
        for _ in 0..DEPTH {
            body = Comp::Handle {
                body: Box::new(body),
                return_var: Some("x".into()),
                return_body: Some(Box::new(Comp::Return(Value::Var("x".into())))),
                finally_body: None,
                ops: CheckedHandler::new(vec![]).unwrap(),
            };
        }
        typed_round_trip(body, false);
    });
}

#[test]
fn typed_conditional_spine_round_trip() {
    run(|| {
        let mut body = Comp::Return(Value::Unit);
        for _ in 0..DEPTH {
            body = Comp::If(
                Value::Bool(true),
                Box::new(body),
                Box::new(Comp::Return(Value::Unit)),
            );
        }
        typed_round_trip(body, false);
    });
}

fn typed_round_trip(body: Comp, check_indented: bool) {
    let name = "main".into();
    let core = Core {
        fns: vec![CoreFn {
            name,
            params: vec![],
            body,
            dict_arity: 0,
        }],
    };
    assert!(pp_core(&core).len() > DEPTH);
    // Indenting a branch at every level would produce quadratic output.
    if check_indented {
        assert!(pp_core_pretty(&core).len() > DEPTH);
    }
    let sig = CoreFnSig::new(
        vec![],
        vec![],
        CompSig::new(CoreType::Source(Type::Unit), EffRow::Empty),
    );
    let env = VerifyEnv::new();
    let built = build_typed_owned(core.clone(), [(name, sig)].into(), &env).unwrap();
    let original_hashes = hash_program(&core, &BTreeMap::new());
    let bytes = encode_def(&AnonEntry {
        group: &[&core.fns[0]],
        target: 0,
        hash: &original_hashes[&name],
        deps: &original_hashes,
        meta: &BTreeMap::new(),
    });
    assert!(matches!(decode_def(&bytes), Err(CodecError::DepthLimit)));
    let renamed = verify(uniquify(built.clone()), &env).unwrap();
    assert_eq!(
        hash_program(&renamed.clone().erase(), &BTreeMap::new()),
        original_hashes
    );
    let specialized = verify(specialize(renamed).unwrap().0, &env).unwrap();
    let inlined = verify(inline(specialized).0, &env).unwrap();
    let shared = verify(cse(inlined.into_unchecked()).0, &env).unwrap();
    let lowered = lower_effects(
        shared,
        &env,
        &BTreeMap::new(),
        &DynFlags::default(),
        &OpGrades::new(),
    )
    .unwrap();
    let reduced = simplify(lowered.core().clone().into_unchecked()).unwrap().0;
    verify(reduced, lowered.env()).unwrap();
    let checked = verify(built, &env).unwrap();
    let program = desugar(
        parse(include_str!("../fixtures/programs/shared/unit_main.pr"))
            .unwrap()
            .program,
    )
    .unwrap();
    let document = interchange::encode(&checked, &program).unwrap();
    let decoded = interchange::decode(&document, &env).unwrap();
    assert_eq!(decoded.core, checked);
    let copy = checked.clone();
    assert_eq!(copy.functions(), checked.functions());
    drop(checked);
    assert_eq!(copy.erase(), core);
}

#[test]
fn nested_core_signatures() {
    run(|| {
        let nested = |leaf| {
            let mut ty = CoreType::Source(leaf);
            for _ in 0..DEPTH {
                ty = CoreType::Function(Box::new(CoreFnSig::new(
                    vec![],
                    vec![CoreType::Ref(Box::new(ty))],
                    CompSig::new(CoreType::Source(Type::Unit), EffRow::Empty),
                )));
            }
            ty
        };
        let signature = nested(Type::Int);
        assert_eq!(signature, signature.clone());
        assert_ne!(signature, nested(Type::Unit));
    });
}

#[test]
fn nested_native_shapes_copy_compare_and_serialize() {
    run(|| {
        let mut shape = NativeShape::Word;
        let mut repr = Repr::Bits64;
        for _ in 0..DEPTH {
            shape = NativeShape::Product(vec![shape]);
            repr = Repr::Product(vec![repr]);
        }
        assert_eq!(repr, repr.clone());
        assert_eq!(shape, shape.clone());
        assert_eq!(
            serde_json::to_string(&shape).unwrap(),
            format!(
                "{}\"Word\"{}",
                "{\"Product\":[".repeat(DEPTH),
                "]}".repeat(DEPTH)
            )
        );
    });
}

#[test]
fn nested_signatures_compare_by_representation() {
    run(|| {
        let nested = |leaf| {
            let mut source = leaf;
            for _ in 0..DEPTH {
                source = Type::Tuple(vec![source]);
            }
            let mut ty = CoreType::Source(source);
            for _ in 0..DEPTH {
                ty = CoreType::Thunk(Box::new(CompSig::new(ty, EffRow::Empty)));
            }
            ty
        };
        assert!(core_subtype(&nested(Type::Int), &nested(Type::Char)));
        assert!(!core_subtype(&nested(Type::Int), &nested(Type::Bool)));
    });
}

#[test]
fn long_surface_constructor_chain() {
    run(|| {
        let span = Span::empty(0);
        let mut term = sp(Expr::Unit, span);
        for _ in 0..DEPTH {
            term = sp(
                Expr::Sugar(Sugar::Cons(Box::new(sp(Expr::Unit, span)), Box::new(term))),
                span,
            );
        }
        let copy = term.clone();
        assert_eq!(expr_depth(&copy), expr_depth(&term));
        let core = desugar_expr(&copy).unwrap();
        assert_eq!(expr_depth(&core), DEPTH + 1);
    });
}

#[test]
fn long_written_arrows_patterns_and_kinds() {
    run(|| {
        let arrows = "Int -> ".repeat(DEPTH);
        let tail = " :: _".repeat(DEPTH);
        let source = format!(
            r"alias Chain = {arrows}Int
fn f(g : {arrows}Chain, xs) =
  match xs of
    x{tail} => x
    _ => 0
"
        );
        let parsed = parse(&source).unwrap();
        let core = desugar(parsed.program).unwrap();
        assert_eq!(core.fns.len(), 1);
        let mut kind = Kind::Type;
        for _ in 0..DEPTH {
            kind = Kind::Fun(Box::new(Kind::Type), Box::new(kind));
        }
        let copy = kind.clone();
        // Compared outside the assertion so a failure never prints the chain.
        let equal = copy == kind;
        assert!(equal);
        assert_eq!(copy.show().matches("->").count(), DEPTH);
    });
}

#[test]
fn cyclic_defaults_report_the_slot() {
    run(|| {
        let parsed = parse(include_str!("../fixtures/compiler/cyclic_default.pr")).unwrap();
        let err = desugar(parsed.program).expect_err("mutually recursive defaults");
        assert_eq!(err.code(), Some("E6091"));
    });
}

#[test]
fn instance_depth_names_the_limit() {
    let depth = MAX_INSTANCE_DEPTH + 1;
    let ty = format!("{}Bool{}", "Boxed(".repeat(depth), ")".repeat(depth));
    let source = include_str!("../fixtures/compiler/instance_depth.pr").replace("Boxed(Bool)", &ty);
    let Err(error) = prism::check(&source) else {
        panic!("instance depth must be bounded")
    };
    assert_eq!(error.code().to_string(), "E3008");
}

/// Resolution refuses a chain longer than the instance limit, so no
/// dictionary nests deeper than this. The derived walks over one that deep
/// are plain recursion and must fit.
#[test]
fn dictionaries_at_the_instance_limit_fit() {
    run(|| {
        let levels = MAX_INSTANCE_DEPTH + 2;
        let deepest = (0..levels).fold(Dict::Param(0), |inner, n| {
            Dict::Global(format!("inst{n}"), vec![inner])
        });
        let text = serde_json::to_string(&deepest).unwrap();
        let read: Dict = serde_json::from_str(&text).unwrap();
        let copy = deepest.clone();
        assert_eq!(copy, deepest);
        assert_eq!(read, deepest);
    });
}

#[test]
fn pattern_expansion_names_the_limit() {
    let span = Span::empty(0);
    let alternatives = vec![Spanned::new(Pattern::Wild, span); MAX_OR_EXPANSION + 1];
    let arm = Arm {
        pat: Spanned::new(Pattern::Or(alternatives), span),
        guard: None,
        body: sp(Expr::Unit, span),
        alt: false,
    };
    let term = sp(Expr::Match(Box::new(sp(Expr::Unit, span)), vec![arm]), span);
    let error = desugar_expr(&term).unwrap_err();
    assert_eq!(error.code(), Some("E6069"));
}
