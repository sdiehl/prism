//! Versioned elaborator boundary. The flat prefix grammar keeps JSON depth
//! independent of term depth. Only the independent verifier mints the result.

use std::collections::BTreeMap;
use std::fmt;

use prism_common::sym::Sym;
use prism_common::worklist::{Descend, Stack, Stk};
use prism_syntax::ast::{Core, Program, Span};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::value::RawValue;
use serde_json::Value;

use super::{
    verify, BinderErasure, CompSig, CoreFnSig, CoreInstantiation, CoreQuantifier, CoreType,
    Elaborated, TypedBinder, TypedComp, TypedCompKind, TypedCore, TypedCoreFn, TypedForward,
    TypedHandleOp, TypedHandler, TypedPattern, TypedValue, TypedValueKind, UncheckedTypedCore,
    VerifyEnv,
};
use crate::core::{
    builtins::{Builtin, FloatOp},
    CoreOp, IoOp, NegLane,
};
use crate::types::{
    coeffect::CoeffectRow,
    ty::{EffRow, Label},
    Type,
};

const SCHEMA: &str = "prism.typed-core/1";
const MAX_BYTES: usize = 64 * 1024 * 1024;
const MAX_TOKENS: usize = 2_000_000;
const INVALID: &str = "invalid typed Core token";
const LIMIT: &str = "typed Core document exceeds size limit";
const PHASE: &str = "lowered node in elaborated Core";

type Result<T> = std::result::Result<T, &'static str>;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    schema: String,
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
    if bytes.len() > MAX_BYTES {
        return Err(LIMIT);
    }
    let doc: Document = serde_json::from_slice(bytes).map_err(|_| "invalid typed Core document")?;
    if doc.schema != SCHEMA {
        return Err("unsupported typed Core schema");
    }
    let mut functions = Vec::new();
    let mut spans = Vec::new();
    let mut remaining = MAX_TOKENS;
    let mut stack = Stack::new();
    for function in doc.functions {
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
