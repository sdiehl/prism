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
use crate::types::ty::{ARRAY, FLOAT_BUF, INT_BUF, LIST};
use crate::types::Type;

// Use the full resolved constructor names. Prelude and primitive names
// are unqualified, while stdlib modules own their qualified constructors.
const TY_HASHMAP: &str = "HashMap";
const TY_MATRIX: &str = "Data.Matrix.Matrix";
const TY_TENSOR: &str = "Data.Tensor.Tensor";

/// The standard library's fixed-length vector, `Data.Vec.Vec`.
///
/// A user may declare a `Vec` of their own, and the list-literal rule must not catch it.
/// Naming it here is a stepping stone — the intent is a conformance a type opts
/// into, with `Vec` as its first instance.
pub(crate) const TY_VEC: &str = "Data.Vec.Vec";

/// A container the `e[k]` / `e[k] := v` index sugar supports.
///
/// Classifying a receiver type once, here, is what lets the typing rule
/// ([`Self::signature`]) and the two elaboration hooks ([`Self::getter`],
/// [`Self::setter`]) share one source of truth instead of re-matching type names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Indexable {
    Array,
    HashMap,
    List,
    Str,
    Tensor,
    Matrix,
    FloatBuf,
    IntBuf,
}

impl Indexable {
    /// Classify an index-sugar receiver type, or `None` if it is not indexable.
    /// The single home for the container type names.
    #[must_use]
    pub(crate) fn classify(ty: &Type) -> Option<Self> {
        match ty {
            Type::Con(n, args) if n.as_str() == ARRAY && args.len() == 1 => Some(Self::Array),
            Type::Con(n, args) if n.as_str() == TY_HASHMAP && args.len() == 1 => {
                Some(Self::HashMap)
            }
            Type::Con(n, args) if n.as_str() == LIST && args.len() == 1 => Some(Self::List),
            Type::Con(n, args) if args.is_empty() && n.as_str() == FLOAT_BUF => {
                Some(Self::FloatBuf)
            }
            Type::Con(n, args) if args.is_empty() && n.as_str() == INT_BUF => Some(Self::IntBuf),
            Type::Con(n, args) if args.is_empty() && n.as_str() == TY_MATRIX => Some(Self::Matrix),
            Type::Str => Some(Self::Str),
            Type::Con(n, args) if n.as_str() == TY_TENSOR && args.is_empty() => Some(Self::Tensor),
            _ => None,
        }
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
            Self::Matrix | Self::Tensor => (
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
        if let (Self::Matrix, Expr::List(coords)) = (self, &key.node) {
            if let [_, _] = coords.as_slice() {
                let name = if write {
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
            let ty = Type::Con(Sym::new(name), vec![Type::Int]);
            assert_eq!(Indexable::classify(&ty), None);
        }
        let tensor = |name| Indexable::classify(&Type::Con(Sym::new(name), vec![]));
        assert_eq!(tensor("Mine.Tensor"), None);
        assert_eq!(tensor(TY_TENSOR), Some(Indexable::Tensor));
    }
}
