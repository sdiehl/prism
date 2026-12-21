//! Wired-in standard-library symbols the compiler references by name.
//!
//! The `kw.rs` analogue for the standard library: the container type
//! constructors the index sugar dispatches on, and the accessor / setter
//! functions the elaborator injects for `e[k]` and `e[k] := v`. Keeping them here
//! behind an [`Indexable`] classifier means a stdlib rename and its compiler hook
//! move together, and the receiver-type knowledge lives in one match rather than
//! three stringly-typed ones scattered across typecheck and elaboration.

use crate::sym::Sym;
use crate::syntax::ast::{Core, Expr, S};
use crate::types::ty::LIST;
use crate::types::DataInfo;
use crate::types::Type;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

// Use the full resolved constructor names. Prelude and primitive names
// are unqualified, while stdlib modules own their qualified constructors.
const TY_HASHMAP: &str = "HashMap";
const TY_MATRIX: &str = "Data.Matrix.Matrix";
const TY_GRID: &str = "Data.Grid.Tensor";
const TY_DIM: &str = "Data.Grid.Dim";
const TY_STATIC_TENSOR: &str = "Data.StaticTensor.Tensor";
// A square of the largest admissible extent must fit a signed byte
// offset, including the buffer header, for an eight-byte element.
const AXIS_BITS: u32 = (i64::BITS - 1 - size_of::<f64>().ilog2()) / 2;
pub(crate) const MAX_GRID_AXIS: u64 = (1 << AXIS_BITS) - 1;
const GRID_AXES: [&str; 2] = ["y", "x"];
const TY_TENSOR: &str = "Data.Tensor.Tensor";

/// The standard library's fixed-length vector, `Data.Vec.Vec`.
///
/// A user may declare a `Vec` of their own, and the list-literal rule must not catch it.
/// Naming it here is a stepping stone — the intent is a conformance a type opts
/// into, with `Vec` as its first instance.
pub(crate) const TY_VEC: &str = "Data.Vec.Vec";

/// A role assigned when the declaration enters the type environment.
/// Primitives are assigned directly at their registration sites.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum WiredType {
    Indexed(Indexable),
    Vector,
    Dimension,
}

impl WiredType {
    pub(crate) fn standard(name: &str) -> Option<Self> {
        match name {
            LIST => Some(Self::Indexed(Indexable::List)),
            TY_HASHMAP => Some(Self::Indexed(Indexable::HashMap)),
            TY_MATRIX => Some(Self::Indexed(Indexable::Matrix)),
            TY_TENSOR => Some(Self::Indexed(Indexable::Tensor)),
            TY_GRID => Some(Self::Indexed(Indexable::Grid)),
            TY_DIM => Some(Self::Dimension),
            TY_STATIC_TENSOR => Some(Self::Indexed(Indexable::StaticTensor)),
            TY_VEC => Some(Self::Vector),
            _ => None,
        }
    }
}

/// A container the `e[k]` / `e[k] := v` index sugar supports.
///
/// Classifying a receiver type once, here, is what lets the typing rule
/// ([`Self::signature`]) and the two elaboration hooks ([`Self::getter`],
/// [`Self::setter`]) share one source of truth instead of re-matching type names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum Indexable {
    Array,
    HashMap,
    List,
    Str,
    Tensor,
    Matrix,
    FloatBuf,
    IntBuf,
    Grid,
    StaticTensor,
}

impl Indexable {
    /// Read the resolved declaration role. An ordinary type has none.
    pub(crate) fn classify(ty: &Type, data: &BTreeMap<String, DataInfo>) -> Option<Self> {
        if ty == &Type::Str {
            return Some(Self::Str);
        }
        let Type::Con(name, args) = ty else {
            return None;
        };
        let info = data.get(name.as_str())?;
        let WiredType::Indexed(kind) = info.wired? else {
            return None;
        };
        if kind == Self::Grid && Self::grid_extents(ty).is_none() {
            return None;
        }
        (args.len() == info.params.len()).then_some(kind)
    }

    /// Storage order is independent of the canonical order of row labels.
    pub(crate) fn grid_extents(ty: &Type) -> Option<[i64; 2]> {
        let Type::Con(_, args) = ty else { return None };
        let [Type::Float, Type::Row(row)] = args.as_slice() else {
            return None;
        };
        let labels = row.labels();
        let extent = |axis| {
            let label = labels.iter().find(|l| l.name.as_str() == axis)?;
            let [Type::Nat(n)] = label.args.as_slice() else {
                return None;
            };
            (*n <= MAX_GRID_AXIS)
                .then(|| i64::try_from(*n).ok())
                .flatten()
        };
        let [height, width] = GRID_AXES.map(extent);
        Some([height?, width?])
    }

    /// The key type, element type, and writability the typechecker gives `e[k]`.
    /// `ty` is the already-classified receiver; its type argument supplies the
    /// element for the polymorphic containers.
    #[must_use]
    pub(crate) fn signature(self, ty: &Type) -> (Type, Type, bool) {
        let elem = || match ty {
            Type::Con(_, args) if !args.is_empty() => args[0].clone(),
            _ => Type::Int,
        };
        match self {
            // Writable through the in-place `array_set` / functional `list_set`.
            Self::Array | Self::List => (Type::Int, elem(), true),
            Self::HashMap => (Type::Str, elem(), true),
            Self::Str => (Type::Int, Type::Int, false),
            Self::FloatBuf => (Type::Int, Type::Float, true),
            Self::IntBuf => (Type::Int, Type::I64, true),
            // Both accept a list of coordinates, including a literal index pair.
            Self::Grid | Self::StaticTensor | Self::Matrix | Self::Tensor => (
                Type::Con(Sym::from(LIST), vec![Type::Int]),
                Type::Float,
                true,
            ),
        }
    }

    /// Pruning and elaboration must agree on the called function and arity.
    /// A literal coordinate pair passes directly, in source order, without
    /// constructing the list accepted by the dynamic-key accessors.
    pub(crate) fn access(
        self,
        key: &S<Expr<Core>>,
        write: bool,
    ) -> Option<(&'static str, &[S<Expr<Core>>])> {
        if let (Self::Matrix | Self::Grid, Expr::List(coords)) = (self, &key.node) {
            if let [_, _] = coords.as_slice() {
                let name = if self == Self::Grid {
                    if write {
                        "Data.Grid@put_entry"
                    } else {
                        "Data.Grid@entry"
                    }
                } else if write {
                    "Data.Matrix.put_entry"
                } else {
                    "Data.Matrix.entry"
                };
                return Some((name, coords));
            }
        }
        let name = if write { self.setter()? } else { self.getter() };
        Some((name, std::slice::from_ref(key)))
    }

    /// The function backing a read `e[k]`. The builtin containers use bare prelude
    /// accessors; the tensor accessor is a `Data.Tensor` function, so it is named
    /// by its canonical (module-qualified) form the elaborator can call directly.
    #[must_use]
    pub(crate) const fn getter(self) -> &'static str {
        match self {
            Self::Array => "at_array",
            Self::HashMap => "at_hashmap",
            Self::List => "at_list",
            Self::Str => "at_byte",
            Self::FloatBuf => "at_float_buf",
            Self::IntBuf => "at_int_buf",
            Self::Matrix => "Data.Matrix.at_matrix",
            Self::Grid => "Data.Grid@at_grid",
            Self::StaticTensor => "Data.StaticTensor@at_static",
            Self::Tensor => "Data.Tensor.at_tensor",
        }
    }

    /// The setter backing `e[k] := v`, or `None` for a read-only container.
    #[must_use]
    pub(crate) const fn setter(self) -> Option<&'static str> {
        match self {
            Self::Array => Some("array_set"),
            Self::HashMap => Some("hm_insert"),
            Self::List => Some("list_set"),
            Self::Str => None,
            Self::FloatBuf => Some("put_float_buf"),
            Self::IntBuf => Some("put_int_buf"),
            Self::Matrix => Some("Data.Matrix.matrix_set"),
            Self::Grid => Some("Data.Grid@grid_set"),
            Self::StaticTensor => Some("Data.StaticTensor@static_set"),
            Self::Tensor => Some("Data.Tensor.tensor_set"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unrelated_modules_cannot_supply_wired_constructors() {
        for name in ["Mine.List", "Mine.Array", "Mine.HashMap"] {
            assert_eq!(WiredType::standard(name), None);
        }
        let unbound = Type::Con(Sym::new(TY_TENSOR), vec![]);
        assert_eq!(Indexable::classify(&unbound, &BTreeMap::new()), None);
        assert_eq!(
            WiredType::standard(TY_TENSOR),
            Some(WiredType::Indexed(Indexable::Tensor))
        );
    }
}
