//! Exercise even reserved tags which surface elaboration cannot produce.
//! This object tests wire structure only and is never evaluated.
use prism::core::builtins::{Builtin, FloatOp};
use prism::core::{
    hash_group, CheckedHandler, Comp, CoreFn, CoreOp, CorePat, HandleOp, Hashes, IoOp, NegLane,
    Value,
};
use prism::store::codec::{encode_def, AnonEntry};
use prism::sym::Sym;
use std::collections::BTreeMap;

pub fn example() -> (String, Vec<u8>) {
    let x = Sym::new("x");
    let token = Sym::new("token");
    let state = Sym::new("get@value@37");
    let pair = Value::UnboxedRecord(vec![(x, Value::Int(i64::MAX))]);
    let unit = || Box::new(Comp::Return(Value::Unit));
    let handler = |cleanup| Comp::Handle {
        body: Box::new(Comp::Do(state, vec![])),
        return_var: Some(x),
        return_body: Some(Box::new(Comp::Return(Value::Var(x)))),
        finally_body: cleanup,
        ops: CheckedHandler::new(vec![HandleOp {
            name: state,
            params: vec![],
            resume: x,
            body: Comp::Return(Value::Var(x)),
        }])
        .unwrap(),
    };
    let nodes = vec![
        Comp::Return(Value::UnboxedTuple(vec![
            pair.clone(),
            Value::I64(i64::MIN),
            Value::U64(u64::MAX),
            Value::Float(-0.0),
            Value::Float(f64::from_bits(0x7ff8000000000012)),
        ])),
        Comp::UnboxedProject(pair, x),
        Comp::Bind(unit(), x, Box::new(Comp::Return(Value::Var(x)))),
        Comp::Force(Value::Thunk(unit())),
        Comp::App(Box::new(Comp::Lam(vec![x], unit())), vec![Value::Unit]),
        Comp::If(Value::Bool(true), unit(), unit()),
        Comp::Prim(CoreOp::Add, Value::Int(1), Value::Int(-2)),
        Comp::Call(Sym::new("intrinsic"), vec![]),
        Comp::Io(IoOp::PrintS, vec![Value::Str("λ".into())]),
        Comp::Error(Value::Unit),
        Comp::Case(Value::Unit, vec![(CorePat::Wild, *unit())]),
        Comp::FloatBuiltin(FloatOp::AbsFloat, Value::Float(-1.0)),
        Comp::Neg(NegLane::I64, Value::I64(3)),
        handler(None),
        handler(Some(unit())),
        Comp::Mask(vec![Sym::new("z"), x], unit()),
        Comp::StrBuiltin(Builtin::Concat, vec![Value::Str("".into()); 2]),
        Comp::Dup(Value::Unit),
        Comp::Drop(Value::Unit),
        Comp::WithReuse {
            token,
            freed: Value::Tuple(vec![]),
            body: Box::new(Comp::Reuse(token, Value::Ctor(x, 1, vec![]))),
        },
        Comp::RefNew(Value::Unit),
        Comp::RefGet(Value::Unit),
        Comp::RefSet(Value::Unit, Value::Unit),
    ];
    let body = Comp::Return(Value::Tuple(
        nodes
            .into_iter()
            .map(|c| Value::Thunk(Box::new(c)))
            .collect(),
    ));
    let f = CoreFn {
        name: Sym::new("wire"),
        params: vec![],
        dict_arity: 0,
        body,
    };
    let deps = Hashes::default();
    let meta = BTreeMap::new();
    let hashes = hash_group(std::slice::from_ref(&f), &deps, &meta);
    let hash = &hashes[&f.name];
    let bytes = encode_def(&AnonEntry {
        group: &[&f],
        target: 0,
        hash,
        deps: &deps,
        meta: &meta,
    });
    (hash.to_string(), bytes)
}
