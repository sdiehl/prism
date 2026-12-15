//! Shared effect-lowering contracts.
//!
//! These are semantic labels and checker facts consumed by the typed lowering
//! pipeline and public reporting APIs. They do not contain an executable
//! lowering implementation.

use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Serialize};

use prism_common::sym::Sym;
use prism_syntax::ast::Grade;

/// Each effect operation's declared resumption grade, keyed by its symbol.
///
/// An operation absent from the map is conservatively treated as multishot by
/// the typed variable-erasure analysis.
pub type OpGrades = BTreeMap<Sym, Grade>;

/// Whether the prepared program still required effect lowering.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum EffectStrategy {
    Pure,
    StateFusion,
}

impl EffectStrategy {
    /// Frozen diagnostic and manifest spelling.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Pure => "pure",
            Self::StateFusion => "state-fusion",
        }
    }
}

impl fmt::Display for EffectStrategy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.label())
    }
}
