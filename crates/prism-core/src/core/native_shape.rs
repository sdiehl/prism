//! Logical aggregate structure retained for native calls only. Register
//! placement and target support are decisions of the shared native emitter.
use std::fmt::Write;

use prism_common::worklist;
use serde::ser::Error;
use serde::{Serialize, Serializer};
use serde_json::value::RawValue;

use super::{CoreFnSig, CoreType};
use crate::types::repr::{copy_product_tree, release_product_tree, same_product_tree, ProductTree};
use crate::types::{Type, F32X4, F64X2, I32X4, I64X2};

const NAME: &str = "NativeShape";
const WORD: &str = "Word";
const PRODUCT: &str = "Product";
const VECTOR: &str = "Vector";
const WORD_INDEX: u32 = 0;
const VECTOR_INDEX: u32 = 2;

#[derive(Debug, Eq)]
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

impl ProductTree for NativeShape {
    fn product(&self) -> Option<&Vec<Self>> {
        match self {
            Self::Product(fields) => Some(fields),
            Self::Word | Self::Vector => None,
        }
    }

    fn product_mut(&mut self) -> Option<&mut Vec<Self>> {
        match self {
            Self::Product(fields) => Some(fields),
            Self::Word | Self::Vector => None,
        }
    }

    fn shell(&self) -> Self {
        match self {
            Self::Word => Self::Word,
            Self::Product(fields) => Self::Product(Vec::with_capacity(fields.len())),
            Self::Vector => Self::Vector,
        }
    }
}

impl Clone for NativeShape {
    fn clone(&self) -> Self {
        copy_product_tree(self)
    }
}

impl PartialEq for NativeShape {
    fn eq(&self, other: &Self) -> bool {
        same_product_tree(self, other)
    }
}

impl Drop for NativeShape {
    fn drop(&mut self) {
        release_product_tree(self);
    }
}

enum Json<'a> {
    Shape(&'a NativeShape),
    Text(&'static str),
}

// The externally tagged form: a leaf is its name, a product is a one-entry
// map from `Product` to its fields. A product is written as JSON text from a
// heap work stack and handed over verbatim, so its nesting costs no native
// stack; the only serializer these shapes meet is the JSON one.
impl Serialize for NativeShape {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Word => serializer.serialize_unit_variant(NAME, WORD_INDEX, WORD),
            Self::Vector => serializer.serialize_unit_variant(NAME, VECTOR_INDEX, VECTOR),
            Self::Product(_) => {
                let mut text = String::new();
                worklist::visit(Json::Shape(self), |part, pending| match part {
                    Json::Text(part) => text.push_str(part),
                    Json::Shape(Self::Word) => {
                        let _ = write!(text, "{WORD:?}");
                    }
                    Json::Shape(Self::Vector) => {
                        let _ = write!(text, "{VECTOR:?}");
                    }
                    Json::Shape(Self::Product(fields)) => {
                        let _ = write!(text, "{{{PRODUCT:?}:[");
                        pending.push(Json::Text("]}"));
                        for (index, field) in fields.iter().enumerate().rev() {
                            pending.push(Json::Shape(field));
                            if index > 0 {
                                pending.push(Json::Text(","));
                            }
                        }
                    }
                });
                RawValue::from_string(text)
                    .map_err(S::Error::custom)?
                    .serialize(serializer)
            }
        }
    }
}

enum Task<'a> {
    Field(&'a Type),
    Product(usize),
}

impl NativeShape {
    fn leaf(t: &Type) -> Option<Self> {
        match t {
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

    fn source(t: &Type) -> Option<Self> {
        if !matches!(t, Type::UnboxedTuple(_) | Type::UnboxedRecord(_)) {
            return Self::leaf(t);
        }
        let mut shapes = worklist::try_run(Task::Field(t), |task, pending, shapes| {
            match task {
                Task::Field(Type::UnboxedTuple(ts)) => {
                    pending.push(Task::Product(shapes.len()));
                    pending.extend(ts.iter().rev().map(Task::Field));
                }
                Task::Field(Type::UnboxedRecord(fs)) => {
                    pending.push(Task::Product(shapes.len()));
                    pending.extend(fs.iter().rev().map(|(_, t)| Task::Field(t)));
                }
                Task::Field(t) => shapes.push(Self::leaf(t).ok_or(())?),
                Task::Product(start) => {
                    let product = Self::Product(shapes.drain(start..).collect());
                    shapes.push(product);
                }
            }
            Ok::<(), ()>(())
        })
        .ok()?;
        shapes.pop()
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
