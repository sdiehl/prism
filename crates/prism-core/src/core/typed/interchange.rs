//! Versioned elaborator boundary. The flat prefix grammar keeps JSON depth
//! independent of term depth. Only the independent verifier mints the result.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use super::build::lower_value_type;
use prism_common::sym::Sym;
use prism_common::worklist::{Descend, Stack, Stk};
use prism_syntax::ast::{Core, Program, Span};
use prism_syntax::{kw, names};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::value::RawValue;
use serde_json::Value;

use super::{
    verify, BinderErasure, CompSig, CoreFnSig, CoreInstantiation, CoreQuantifier, CoreType,
    Elaborated, OperationSig, TypedBinder, TypedComp, TypedCompKind, TypedCore, TypedCoreFn,
    TypedForward, TypedHandleOp, TypedHandler, TypedPattern, TypedValue, TypedValueKind,
    UncheckedTypedCore, VerifyEnv,
};
use crate::core::{
    builtins::{Builtin, FloatOp},
    CoreOp, IoOp, NegLane,
};
use crate::types::{
    coeffect::CoeffectRow,
    ty::{EffRow, Kind, Label, ARRAY, BUF, FLOAT_BUF, INT_BUF},
    CtorInfo, Type,
};

const EFFECT_SCHEMA: &str = "prism.typed-core/3";
const KINDED_SCHEMA: &str = "prism.typed-core/4";
const INVALID_OP: &str = "invalid typed Core operation";
const MODULE_SCHEMA: &str = "prism.typed-core/2";
const INVALID_DATA: &str = "invalid typed Core data declaration";
/// Built-in buffer types a data field may hold without a declaration.
const OPAQUE_BUFFERS: [&str; 3] = [BUF, FLOAT_BUF, INT_BUF];
const SCHEMA: &str = "prism.typed-core/1";
const UNSUPPORTED: &str = "unsupported typed Core schema";
/// Largest encoded document accepted by the interchange decoder.
pub const MAX_BYTES: usize = 64 * 1024 * 1024;
// Keep per-stream and constructor expansion limits independent of the
// aggregate budget. A full frontend module needs about 3.5M flat tokens.
const MAX_TOKENS: usize = 2_000_000;
const MODULE_TOKENS: usize = 2 * MAX_TOKENS;
const ARRAY_ARITY: usize = 1;
const INVALID: &str = "invalid typed Core token";
const LIMIT: &str = "typed Core document exceeds size limit";
const PHASE: &str = "lowered node in elaborated Core";

type Result<T> = std::result::Result<T, &'static str>;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    schema: String,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "read_declarations"
    )]
    declarations: Option<Vec<Value>>,
    functions: Vec<Function>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Function {
    #[serde(deserialize_with = "Deserialize::deserialize")]
    span: Option<(usize, usize)>,
    #[serde(deserialize_with = "read_tokens")]
    tokens: Vec<Value>,
}

fn read_declarations<'de, D: Deserializer<'de>>(
    de: D,
) -> std::result::Result<Option<Vec<Value>>, D::Error> {
    read_tokens(de).map(Some)
}

// Reject nested JSON before materializing it. Counts in the prefix stream
// never serve as allocation hints.
fn read_tokens<'de, D: Deserializer<'de>>(de: D) -> std::result::Result<Vec<Value>, D::Error> {
    struct Tokens;
    impl<'de> Visitor<'de> for Tokens {
        type Value = Vec<Value>;
        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("a flat typed Core token stream")
        }
        fn visit_seq<A: SeqAccess<'de>>(
            self,
            mut seq: A,
        ) -> std::result::Result<Self::Value, A::Error> {
            let mut tokens = Vec::new();
            while let Some(raw) = seq.next_element::<&RawValue>()? {
                if tokens.len() == MAX_TOKENS {
                    return Err(A::Error::custom(LIMIT));
                }
                if raw.get().starts_with(['[', '{']) {
                    return Err(A::Error::custom(INVALID));
                }
                tokens.push(serde_json::from_str(raw.get()).map_err(A::Error::custom)?);
            }
            Ok(tokens)
        }
    }
    de.deserialize_seq(Tokens)
}

/// Verified functions and their declaration ranges in program order.
#[derive(Debug)]
pub struct Decoded {
    pub core: TypedCore<Elaborated>,
    pub spans: Vec<Option<Span>>,
}

/// Write the checked program, attaching source locations where available.
///
/// # Errors
/// Rejects unsupported symbols, phase-private nodes and oversized documents.
pub fn encode(core: &TypedCore<Elaborated>, program: &Program<Core>) -> Result<Vec<u8>> {
    let spans: BTreeMap<_, _> = program
        .fns
        .iter()
        .map(|f| (f.name.as_str(), f.span))
        .collect();
    let mut functions = Vec::new();
    let mut stack = Stack::new();
    let mut remaining = MAX_TOKENS;
    for f in core.functions() {
        let mut tokens = Vec::new();
        stack.enter(|stk| f.write(stk, &mut tokens)).finish()?;
        remaining = remaining.checked_sub(tokens.len()).ok_or(LIMIT)?;
        let span = spans.get(f.name().as_str()).map(|s| (s.start, s.end));
        functions.push(Function { span, tokens });
    }
    let bytes = serde_json::to_vec(&Document {
        schema: SCHEMA.into(),
        declarations: None,
        functions,
    })
    .map_err(|_| INVALID)?;
    if bytes.len() > MAX_BYTES {
        return Err(LIMIT);
    }
    Ok(bytes)
}

/// Read a candidate against the caller's trusted declaration environment.
///
/// # Errors
/// Returns a fixed diagnostic for malformed input or failed verification.
/// No candidate-provided text is interpolated into diagnostics.
pub fn decode(bytes: &[u8], env: &VerifyEnv) -> Result<Decoded> {
    let doc = read_document(bytes)?;
    if doc.schema != SCHEMA || doc.declarations.is_some() {
        return Err("unsupported typed Core schema");
    }
    verify_functions(doc.functions, env, MAX_TOKENS)
}

fn read_document(bytes: &[u8]) -> Result<Document> {
    if bytes.len() > MAX_BYTES {
        return Err(LIMIT);
    }
    serde_json::from_slice(bytes).map_err(|_| "invalid typed Core document")
}

/// A closed module verified against its own positional data declarations.
#[derive(Debug)]
pub struct VerifiedModule {
    pub program: Decoded,
    pub constructors: BTreeMap<String, CtorInfo>,
    pub env: VerifyEnv,
}

struct Operation {
    name: Sym,
    effect: Sym,
    params: Vec<Sym>,
    locals: Vec<CoreQuantifier>,
    inputs: Vec<Type>,
    result: Type,
}

struct Data {
    name: Sym,
    params: Vec<CoreQuantifier>,
    variants: Vec<(Sym, Vec<Type>)>,
}

/// An operation as written before parameters carried kinds.
struct PlainOperation {
    name: Sym,
    effect: Sym,
    params: Vec<Sym>,
    locals: Vec<Sym>,
    inputs: Vec<Type>,
    result: Type,
}

/// A data declaration as written before parameters carried kinds.
struct PlainData {
    name: Sym,
    params: Vec<Sym>,
    variants: Vec<(Sym, Vec<Type>)>,
}

impl From<PlainOperation> for Operation {
    fn from(op: PlainOperation) -> Self {
        Self {
            name: op.name,
            effect: op.effect,
            params: op.params,
            locals: op.locals.into_iter().map(CoreQuantifier::Type).collect(),
            inputs: op.inputs,
            result: op.result,
        }
    }
}

impl From<PlainData> for Data {
    fn from(data: PlainData) -> Self {
        Self {
            name: data.name,
            params: data.params.into_iter().map(CoreQuantifier::Type).collect(),
            variants: data.variants,
        }
    }
}

/// The declarations a module schema carries.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Declarations {
    Data,
    Effects,
    Kinded,
}

impl Declarations {
    fn of(schema: &str) -> Option<Self> {
        match schema {
            MODULE_SCHEMA => Some(Self::Data),
            EFFECT_SCHEMA => Some(Self::Effects),
            KINDED_SCHEMA => Some(Self::Kinded),
            _ => None,
        }
    }
}

const fn quantified(quantifier: &CoreQuantifier) -> (Sym, Kind) {
    match quantifier {
        CoreQuantifier::Type(name) => (*name, Kind::Type),
        CoreQuantifier::Row(name) => (*name, Kind::Row),
    }
}

/// The names a declaration may mention in its field and operation types.
struct Scope<'a> {
    types: BTreeSet<Sym>,
    rows: BTreeSet<Sym>,
    kinds: &'a BTreeMap<Sym, Vec<Kind>>,
    labels: &'a BTreeMap<Sym, usize>,
}

impl<'a> Scope<'a> {
    /// Bind the quantifiers of one declaration. A repeated name is refused.
    fn new(
        quantifiers: &[CoreQuantifier],
        kinds: &'a BTreeMap<Sym, Vec<Kind>>,
        labels: &'a BTreeMap<Sym, usize>,
    ) -> Option<Self> {
        let mut scope = Self {
            types: BTreeSet::new(),
            rows: BTreeSet::new(),
            kinds,
            labels,
        };
        for quantifier in quantifiers {
            let (name, kind) = quantified(quantifier);
            let fresh = !scope.types.contains(&name) && !scope.rows.contains(&name);
            let bound = if kind == Kind::Row {
                &mut scope.rows
            } else {
                &mut scope.types
            };
            if !fresh || !bound.insert(name) {
                return None;
            }
        }
        Some(scope)
    }

    fn check_row<'t>(&self, row: &'t EffRow, pending: &mut Vec<&'t Type>) -> Result<()> {
        let mut tail = row;
        while let EffRow::Extend(label, rest) = tail {
            let ambient = label.name.as_str() == names::IO_EFFECT && label.args.is_empty();
            if !ambient && self.labels.get(&label.name) != Some(&label.args.len()) {
                return Err(INVALID_DATA);
            }
            pending.extend(&label.args);
            tail = rest;
        }
        match tail {
            EffRow::Empty => Ok(()),
            EffRow::Var(name) if self.rows.contains(name) => Ok(()),
            _ => Err(INVALID_DATA),
        }
    }

    fn check_types(&self, mut pending: Vec<&Type>) -> Result<()> {
        while let Some(ty) = pending.pop() {
            match ty {
                Type::Int
                | Type::I64
                | Type::U64
                | Type::Float
                | Type::Char
                | Type::Bool
                | Type::Unit
                | Type::Str => (),
                Type::Tuple(fields) => pending.extend(fields),
                Type::Var(v) if self.types.contains(v) => (),
                Type::Con(key, fields)
                    if OPAQUE_BUFFERS.contains(&key.as_str()) && fields.is_empty() => {}
                Type::Con(key, fields) if key.as_str() == ARRAY && fields.len() == ARRAY_ARITY => {
                    pending.extend(fields);
                }
                Type::Fun(inputs, row, result) => {
                    self.check_row(row, &mut pending)?;
                    pending.extend(inputs);
                    pending.push(result);
                }
                Type::Con(key, fields) => {
                    let kinds = self
                        .kinds
                        .get(key)
                        .filter(|kinds| kinds.len() == fields.len())
                        .ok_or(INVALID_DATA)?;
                    for (field, kind) in fields.iter().zip(kinds) {
                        match (kind, field) {
                            (Kind::Row, Type::Row(row)) => self.check_row(row, &mut pending)?,
                            (Kind::Row, _) => return Err(INVALID_DATA),
                            _ => pending.push(field),
                        }
                    }
                }
                _ => return Err(INVALID_DATA),
            }
        }
        Ok(())
    }
}

/// Decode a self-contained module. Constructor tags are declaration ordinals,
/// never supplied by the constructor occurrence being verified.
///
/// # Errors
/// Rejects malformed declarations, open field types and invalid programs.
pub fn decode_module(bytes: &[u8]) -> Result<VerifiedModule> {
    let doc = read_document(bytes)?;
    let mut remaining = MODULE_TOKENS;
    let (constructors, env) = match (doc.schema.as_str(), doc.declarations) {
        // A module without declarations still calls the internal builtins
        // whose signatures the environment carries.
        (SCHEMA, None) => {
            let constructors = BTreeMap::new();
            let env = super::build_verify_env(&constructors, &BTreeMap::new())
                .map_err(|_| INVALID_DATA)?;
            (constructors, env)
        }
        (schema, Some(tokens)) => {
            let layout = Declarations::of(schema).ok_or(UNSUPPORTED)?;
            remaining = remaining.checked_sub(tokens.len()).ok_or(LIMIT)?;
            read_environment(tokens.into_iter(), layout)?
        }
        _ => return Err(UNSUPPORTED),
    };
    let program = verify_functions(doc.functions, &env, remaining)?;
    Ok(VerifiedModule {
        program,
        constructors,
        env,
    })
}

fn read<T: Wire>(input: &mut Input) -> Result<T> {
    Stack::new().enter(|stk| T::read(stk, input)).finish()
}

fn read_environment(
    mut input: Input,
    layout: Declarations,
) -> Result<(BTreeMap<String, CtorInfo>, VerifyEnv)> {
    let data: Vec<Data> = if layout == Declarations::Kinded {
        read(&mut input)?
    } else {
        let plain: Vec<PlainData> = read(&mut input)?;
        plain.into_iter().map(Data::from).collect()
    };
    let kinds: BTreeMap<_, Vec<_>> = data
        .iter()
        .map(|d| (d.name, d.params.iter().map(|q| quantified(q).1).collect()))
        .collect();
    if kinds.len() != data.len() {
        return Err(INVALID_DATA);
    }
    let operations: Vec<Operation> = match layout {
        Declarations::Data => Vec::new(),
        Declarations::Effects => {
            let plain: Vec<PlainOperation> = read(&mut input)?;
            plain.into_iter().map(Operation::from).collect()
        }
        Declarations::Kinded => read(&mut input)?,
    };
    let mut labels = BTreeMap::new();
    for op in &operations {
        let arity = op.params.len();
        if op.effect.as_str() == names::IO_EFFECT
            || labels
                .insert(op.effect, arity)
                .is_some_and(|old| old != arity)
        {
            return Err(INVALID_OP);
        }
    }
    let mut constructors = BTreeMap::new();
    // A parameter list occurs once on the wire but once per variant in
    // the verification environment. Bound that expansion independently.
    let mut slots = MAX_TOKENS;
    for d in data {
        let scope = Scope::new(&d.params, &kinds, &labels).ok_or(INVALID_DATA)?;
        if d.variants.is_empty() {
            return Err(INVALID_DATA);
        }
        let (params, param_kinds): (Vec<_>, Vec<_>) = d.params.iter().map(quantified).unzip();
        for (tag, (name, args)) in d.variants.into_iter().enumerate() {
            if kw::is_or_null_ctor(name.as_str()) {
                return Err(INVALID_DATA);
            }
            slots = slots.checked_sub(params.len()).ok_or(LIMIT)?;
            scope.check_types(args.iter().collect())?;
            let info = CtorInfo {
                type_name: d.name,
                params: params.clone(),
                param_kinds: param_kinds.clone(),
                args,
                tag,
                fields: Vec::new(),
            };
            if constructors.insert(name.to_string(), info).is_some() {
                return Err(INVALID_DATA);
            }
        }
    }
    let mut env =
        super::build_verify_env(&constructors, &BTreeMap::new()).map_err(|_| INVALID_DATA)?;
    for op in operations {
        if env.operation(op.name).is_some() {
            return Err(INVALID_OP);
        }
        let args = op.params.iter().copied().map(Type::Var).collect();
        let quantifiers: Vec<_> = op
            .params
            .into_iter()
            .map(CoreQuantifier::Type)
            .chain(op.locals)
            .collect();
        let scope = Scope::new(&quantifiers, &kinds, &labels).ok_or(INVALID_OP)?;
        scope.check_types(op.inputs.iter().chain([&op.result]).collect())?;
        // The producer cannot authorize once-only optimizations. The
        // native driver uses the conservative default grade for all ops.
        env.insert_operation(
            op.name,
            OperationSig::new(
                quantifiers,
                op.inputs.iter().map(lower_value_type).collect(),
                lower_value_type(&op.result),
                Label {
                    name: op.effect,
                    args,
                },
            ),
        );
    }
    if input.len() != 0 {
        return Err(INVALID_DATA);
    }
    Ok((constructors, env))
}

fn verify_functions(
    records: Vec<Function>,
    env: &VerifyEnv,
    mut remaining: usize,
) -> Result<Decoded> {
    let mut functions = Vec::new();
    let mut spans = Vec::new();
    let mut stack = Stack::new();
    for function in records {
        remaining = remaining.checked_sub(function.tokens.len()).ok_or(LIMIT)?;
        if function.span.is_some_and(|(start, end)| start > end) {
            return Err("invalid typed Core source range");
        }
        spans.push(function.span.map(Span::from));
        let mut input = function.tokens.into_iter();
        functions.push(
            stack
                .enter(|stk| TypedCoreFn::read(stk, &mut input))
                .finish()?,
        );
        if input.len() != 0 {
            return Err("trailing typed Core tokens");
        }
    }
    let core = verify(UncheckedTypedCore::new(functions), env)
        .map_err(|_| "typed Core verification failed")?;
    Ok(Decoded { core, spans })
}

type Input = std::vec::IntoIter<Value>;

trait Wire: Sized {
    async fn write(&self, stk: &mut Stk, out: &mut Vec<Value>) -> Result<()>;
    async fn read(stk: &mut Stk, input: &mut Input) -> Result<Self>;
}

async fn child<T: Wire>(stk: &mut Stk, input: &mut Input) -> Result<T> {
    stk.descend(|s| T::read(s, input)).await
}

macro_rules! scalar {
    ($($ty:ty),*) => {$(
        #[allow(clippy::unused_async_trait_impl)] // Scalar leaves implement the same walk as containers.
        impl Wire for $ty {
            async fn write(&self, _: &mut Stk, out: &mut Vec<Value>) -> Result<()> {
                out.push(serde_json::to_value(self).map_err(|_| INVALID)?);
                Ok(())
            }
            async fn read(_: &mut Stk, input: &mut Input) -> Result<Self> {
                serde_json::from_value(input.next().ok_or(INVALID)?).map_err(|_| INVALID)
            }
        }
    )*};
}
scalar!(Sym, bool, usize, u32, i64, u64, String, CoreOp, IoOp, FloatOp, NegLane, Builtin);

impl Wire for f64 {
    async fn write(&self, stk: &mut Stk, out: &mut Vec<Value>) -> Result<()> {
        self.to_bits().write(stk, out).await
    }
    async fn read(stk: &mut Stk, input: &mut Input) -> Result<Self> {
        Ok(Self::from_bits(u64::read(stk, input).await?))
    }
}

impl Wire for CoeffectRow {
    async fn write(&self, stk: &mut Stk, out: &mut Vec<Value>) -> Result<()> {
        self.facts()
            .iter()
            .map(|f| f.name().to_owned())
            .collect::<Vec<_>>()
            .write(stk, out)
            .await
    }
    async fn read(stk: &mut Stk, input: &mut Input) -> Result<Self> {
        Self::new(&Vec::<String>::read(stk, input).await?).map_err(|_| INVALID)
    }
}

impl<T: Wire> Wire for Vec<T> {
    async fn write(&self, stk: &mut Stk, out: &mut Vec<Value>) -> Result<()> {
        self.len().write(stk, out).await?;
        for item in self {
            stk.descend(|s| item.write(s, out)).await?;
        }
        Ok(())
    }
    async fn read(stk: &mut Stk, input: &mut Input) -> Result<Self> {
        let count = usize::read(stk, input).await?;
        if count > input.len() {
            return Err(INVALID);
        }
        let mut items = Self::new();
        for _ in 0..count {
            items.push(stk.descend(|s| T::read(s, input)).await?);
        }
        Ok(items)
    }
}

impl<T: Wire> Wire for Box<T> {
    async fn write(&self, stk: &mut Stk, out: &mut Vec<Value>) -> Result<()> {
        stk.descend(|s| (**self).write(s, out)).await
    }
    async fn read(stk: &mut Stk, input: &mut Input) -> Result<Self> {
        Ok(Self::new(stk.descend(|s| T::read(s, input)).await?))
    }
}

impl<T: Wire> Wire for Option<T> {
    async fn write(&self, stk: &mut Stk, out: &mut Vec<Value>) -> Result<()> {
        self.is_some().write(stk, out).await?;
        if let Some(item) = self {
            stk.descend(|s| item.write(s, out)).await?;
        }
        Ok(())
    }
    async fn read(stk: &mut Stk, input: &mut Input) -> Result<Self> {
        Ok(if bool::read(stk, input).await? {
            Some(stk.descend(|s| T::read(s, input)).await?)
        } else {
            None
        })
    }
}

impl<A: Wire, B: Wire> Wire for (A, B) {
    async fn write(&self, stk: &mut Stk, out: &mut Vec<Value>) -> Result<()> {
        stk.descend(|s| self.0.write(s, out)).await?;
        stk.descend(|s| self.1.write(s, out)).await
    }
    async fn read(stk: &mut Stk, input: &mut Input) -> Result<Self> {
        Ok((
            stk.descend(|s| A::read(s, input)).await?,
            stk.descend(|s| B::read(s, input)).await?,
        ))
    }
}

// The grammar fixes field order for both directions. A visitor over children
// alone cannot recover scalar fields, absent children or explicit witnesses.
macro_rules! record {
    ($ty:ident { $($field:ident),+ }) => {
        impl Wire for $ty {
            async fn write(&self, stk: &mut Stk, out: &mut Vec<Value>) -> Result<()> {
                let Self { $($field),+ } = self;
                $(stk.descend(|s| $field.write(s,out)).await?;)+
                Ok(())
            }
            async fn read(stk: &mut Stk, input: &mut Input) -> Result<Self> {
                Ok(Self { $($field: child(stk,input).await?),+ })
            }
        }
    };
}

macro_rules! variants {
    (@read $field:ident $stk:ident $input:ident) => { child($stk,$input).await? };
    ($ty:ident { $($tag:ident $(($($arg:ident),+))? $({$($field:ident),+})?),+ $(,)? } $($illegal:pat)?) => {
        #[allow(clippy::unused_async_trait_impl)] // A tag-only enum has no children to await.
        impl Wire for $ty {
            async fn write(&self, _stk: &mut Stk, out: &mut Vec<Value>) -> Result<()> {
                match self {
                    $(Self::$tag $(($($arg),+))? $({$($field),+})? => {
                        out.push(Value::from(stringify!($tag)));
                        $($(_stk.descend(|s| $arg.write(s,out)).await?;)+)?
                        $($(_stk.descend(|s| $field.write(s,out)).await?;)+)?
                        Ok(())
                    },)+
                    $($illegal => Err(PHASE),)?
                }
            }
            async fn read(_stk: &mut Stk, input: &mut Input) -> Result<Self> {
                match input.next().as_ref().and_then(Value::as_str) {
                    $(Some(stringify!($tag)) => Ok(Self::$tag
                        $(($(variants!(@read $arg _stk input)),+))?
                        $({$($field: variants!(@read $field _stk input)),+})?
                    ),)+
                    _ => Err(INVALID),
                }
            }
        }
    };
}

record!(TypedCoreFn {
    name,
    params,
    body,
    sig,
    dict_arity
});
record!(TypedBinder { name, ty, erasure });
variants!(BinderErasure {Identity} Self::RcSequence);
record!(Operation {
    name,
    effect,
    params,
    locals,
    inputs,
    result
});
record!(Data {
    name,
    params,
    variants
});
record!(PlainOperation {
    name,
    effect,
    params,
    locals,
    inputs,
    result
});
record!(PlainData {
    name,
    params,
    variants
});
record!(CoreFnSig {
    quantifiers,
    params,
    body
});
record!(CompSig { result, effects });
record!(Label { name, args });
record!(TypedComp { sig, kind });
record!(TypedValue { ty, kind });
record!(TypedHandler { arms, forwarded });
record!(TypedForward { operation, effect });
record!(TypedHandleOp {
    name,
    instantiation,
    params,
    resume,
    body
});

variants!(CoreQuantifier {Type(name), Row(name)});
variants!(CoreInstantiation {Type(ty), Row(row)});
variants!(CoreType {Source(ty), Thunk(sig), Function(sig)}
    Self::Lowered(_) | Self::Ref(_) | Self::ReuseToken(_));
variants!(EffRow {Empty, Extend(label, tail), Var(name), Exist(id)});
variants!(Type {
    Unit, Int, I64, U64, Bool, Float, Char, Str, Var(name), Exist(id),
    Forall(name,body), RowForall(name,body), Fun(params,effects,result),
    Con(name,args), App(head,arg), Tuple(fields), UnboxedTuple(fields),
    UnboxedRecord(fields), OrNull(inner), Row(row), Nat(n), Coeffect(inner,row),
});
variants!(TypedPattern {
    Wild, Var(binder), Ctor {name, instantiation, fields}, Tuple(fields),
});
variants!(TypedValueKind {
    Var {name, instantiation}, Int(n), I64(n), U64(n), Float(bits), Bool(b), Unit,
    Str(text), Reinterpret(value), NewtypeRepr {constructor, instantiation, value},
    Thunk(body), Ctor {name, tag, instantiation, fields}, Tuple(fields),
    UnboxedTuple(fields), UnboxedRecord(fields),
} Self::LoweredRepr {..});
variants!(TypedCompKind {
    Return(value), Bind(first,binder,rest), Force(value), Lam(params,body),
    App {callee,instantiation,args}, If(test,yes,no), Prim(op,left,right),
    Call {callee,instantiation,args}, Io(op,args), Error(value), Case(value,arms),
    FloatBuiltin(op,value), Neg(lane,value), UnboxedProject(value,field),
    Do {operation,instantiation,args},
    Handle {body,return_binder,return_body,finally_body,ops},
    Mask(labels,body), StrBuiltin {op,instantiation,args},
} Self::Dup(_) | Self::Drop(_) | Self::WithReuse {..} | Self::Reuse(..)
    | Self::InitAt(..) | Self::RefNew(_) | Self::RefGet(_) | Self::RefSet(..));
