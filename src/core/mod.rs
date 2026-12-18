//! The compiler-side Core seam.
//!
//! The IR, typed passes, hashing, and registries live in the `prism-core`
//! crate; the two checker-coupled bridges (AST elaboration into Core and the
//! capture analysis it leans on) stay here with the front end that produces
//! their inputs.

pub use prism_core::core::*;

#[cfg(feature = "native")]
use crate::{
    error::Error,
    syntax::ast::{Core as Phase, Expr, S},
    tc::infer_checked_expr,
    types::{Checked, Effects, Type},
};
#[cfg(feature = "native")]
use std::collections::BTreeMap;

pub mod captures;
pub mod elaborate;

pub use elaborate::{builtin_arities, elaborate, konst_fns};
pub use elaborate::{elaborate_typed, typed_verification_error};

/// Infer and elaborate a standalone expression with its own checked node facts.
/// # Errors
/// Returns the source type or elaboration error.
#[cfg(feature = "native")]
pub fn compile_expression(
    checked: &Checked,
    expr: &S<Expr<Phase>>,
    arity: &BTreeMap<String, usize>,
    consts: &BTreeMap<String, S<Expr<Phase>>>,
    holes: bool,
) -> Result<(Comp, Vec<CoreFn>, Type, Effects), Error> {
    let inferred = infer_checked_expr(checked, expr, holes)?;
    let (comp, defs) =
        elaborate::elaborate_expr_defs(checked, expr, arity, Some(&inferred.facts), consts)?;
    Ok((comp, defs, inferred.ty, inferred.effects))
}
