//! Logical aggregate structure retained for native calls only. Register
//! placement and target support are decisions of the shared native emitter.
use super::{CoreFnSig, CoreType};
use crate::types::{Type, F32X4, F64X2, I32X4, I64X2};
use serde::Serialize;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum NativeShape {
    Word,
    Product(Vec<Self>),
    Vector,
}

#[derive(Clone, Debug, Serialize)]
pub struct NativeSignature {
    pub params: Vec<NativeShape>,
    pub result: NativeShape,
}

impl NativeShape {
    fn source(t: &Type) -> Option<Self> {
        match t {
            Type::UnboxedTuple(ts) => Some(Self::Product(
                ts.iter().map(Self::source).collect::<Option<_>>()?,
            )),
            Type::UnboxedRecord(fs) => Some(Self::Product(
                fs.iter()
                    .map(|(_, t)| Self::source(t))
                    .collect::<Option<_>>()?,
            )),
            Type::Con(n, args)
                if args.is_empty() && matches!(n.as_str(), F32X4 | F64X2 | I32X4 | I64X2) =>
            {
                Some(Self::Vector)
            }
            Type::Var(_)
            | Type::Exist(_)
            | Type::App(..)
            | Type::Forall(..)
            | Type::RowForall(..)
            | Type::Coeffect(..) => None,
            _ => Some(Self::Word),
        }
    }

    fn of(t: &CoreType) -> Option<Self> {
        if let CoreType::Source(ty) = t {
            Self::source(ty)
        } else {
            None
        }
    }
}

impl NativeSignature {
    pub(super) fn of(sig: &CoreFnSig) -> Option<Self> {
        if !sig.quantifiers().is_empty() {
            return None;
        }
        let result = NativeShape::of(sig.body().result())?;
        let params: Vec<_> = sig
            .params()
            .iter()
            .map(NativeShape::of)
            .collect::<Option<_>>()?;
        (result != NativeShape::Word || params.iter().any(|s| *s != NativeShape::Word))
            .then_some(Self { params, result })
    }
}
