//! Allocation facts shared by certificate checking and optimizer summaries.
//!
//! Arithmetic on arbitrary-precision integers can leave the immediate range;
//! floating-point results are boxed. Comparisons return tagged booleans.

use super::{CoreOp, IoOp};
use crate::types::{scalar_plan, ScalarPlan, Type};

/// Primitives the allocation certificate admits with no witness. A native
/// measurement walks this list, so a new entry needs a loop in its fixture.
pub const ALLOCATION_FREE_PRIMITIVES: &[CoreOp] = &[
    CoreOp::Eq,
    CoreOp::Ne,
    CoreOp::Lt,
    CoreOp::Le,
    CoreOp::Gt,
    CoreOp::Ge,
    CoreOp::Eqf,
    CoreOp::Nef,
    CoreOp::Ltf,
    CoreOp::Lef,
    CoreOp::Gtf,
    CoreOp::Gef,
];

/// I/O operations admitted the same way, and measured the same way. The
/// generic integer printer is absent: it materializes a string for bignums.
pub const ALLOCATION_FREE_IO: &[IoOp] = &[IoOp::PrintF, IoOp::PrintS, IoOp::PrintNl, IoOp::Srand];

pub(crate) fn primitive_is_free(op: CoreOp) -> bool {
    ALLOCATION_FREE_PRIMITIVES.contains(&op)
}

pub(crate) fn io_is_free(op: IoOp) -> bool {
    ALLOCATION_FREE_IO.contains(&op)
}

pub(crate) fn literal_allocates(ty: Option<Type>) -> bool {
    ty.is_some_and(|ty| scalar_plan(&ty).map_or(true, ScalarPlan::owns_fresh_cell))
}
