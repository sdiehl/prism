//! One application of an inference rule: what a rule is given, what it yields,
//! and the single site that picks a rule from an expression's form and mode.

use std::borrow::Cow;
use std::io::Write;
use std::ops::Range;

use prism_common::worklist::Stk;
use serde_json::json;

use super::super::{Env, Tc};
use crate::error::TypeError;
use crate::syntax::ast::{Core, Expr, S};
use crate::types::ty::{EffRow, Type};

// Whether a rule produces a type, with the context's hint, or is held to one.
pub(super) enum Mode<'e> {
    Synth(Option<&'e Type>),
    Check(&'e Type),
}

pub(super) struct RuleIn<'e> {
    pub(super) env: &'e Env,
    pub(super) expr: &'e S<Expr<Core>>,
    pub(super) mode: Mode<'e>,
}

// What an application yields: the rule that fired, the node's type, and the
// stretch of the obligation queue that the rule and its premises appended.
pub(super) struct RuleOut<'e> {
    pub(super) rule: Rule,
    pub(super) ty: Cow<'e, Type>,
    pub(super) wanted: Range<usize>,
}

// Every rule, named once. Synthesis picks its rule from the expression's form
// alone, so those rules carry the form's name; the rules after the semicolon
// belong to checking and read the expected type instead.
macro_rules! rules {
    ($($form:ident)*; $($checking:ident)*) => {
        #[derive(Clone, Copy)]
        pub(super) enum Rule {
            $($form,)*
            $($checking,)*
        }

        impl Rule {
            pub(super) const fn name(self) -> &'static str {
                match self {
                    $(Self::$form => stringify!($form),)*
                    $(Self::$checking => stringify!($checking),)*
                }
            }

            pub(super) const fn synth(e: &Expr<Core>) -> Self {
                match e {
                    $(Expr::$form { .. } => Self::$form,)*
                    #[expect(
                        clippy::uninhabited_references,
                        reason = "Never is uninhabited in Core; arm is unreachable"
                    )]
                    Expr::Sugar(never) | Expr::Marker(never) => match *never {},
                }
            }
        }
    };
}

rules! {
    Int Float Char Bool Unit Str Var Hole Bin Neg If Let Lam Call Pipe Match List Tuple
    FieldAccess UnboxedTuple UnboxedRecord UnboxedField RecordCreate RecordUpdate
    RecordUpdatePath Handle Mask Inst Index IndexSet Ann;
    Forall RowForall Sub
}

impl Tc<'_> {
    // The one place a rule is applied. The node's effects are delimited, the
    // rule runs, and a synthesized type is queued as the node's span fact. A
    // trace line is written as the rule completes, so a premise precedes the
    // conclusion it supports; its row is the enclosing scope's ambient effect
    // row as solved so far.
    pub(super) async fn apply_rule<'e>(
        &mut self,
        stk: &mut Stk,
        at: RuleIn<'e>,
    ) -> Result<RuleOut<'e>, TypeError> {
        let (e, start) = (at.expr, self.decl.wanted.len());
        let (rule, ty) = self
            .with_tooltip_row(e.id, e.span, async |tc| match at.mode {
                Mode::Check(ty) => {
                    let rule = tc.check_node(stk, at.env, e, ty).await?;
                    Ok((rule, Cow::Borrowed(ty)))
                }
                Mode::Synth(hint) => {
                    let ty = tc.synth_node(stk, at.env, e, hint).await?;
                    Ok((Rule::synth(&e.node), Cow::Owned(ty)))
                }
            })
            .await?;
        if let Cow::Owned(ty) = &ty {
            self.decl.pending.push((e.id, ty.clone()));
        }
        let wanted = start..self.decl.wanted.len();
        let out = RuleOut { rule, ty, wanted };
        self.trace_rule(e, &out);
        Ok(out)
    }

    pub(super) fn trace_rule(&mut self, e: &S<Expr<Core>>, out: &RuleOut<'_>) {
        if self.trace.is_some() {
            let row = self.expr.cur_row.as_ref().map(|scope| scope.tail);
            let line = json!({
                "node": e.id.0,
                "rule": out.rule.name(),
                "mode": if matches!(out.ty, Cow::Owned(_)) { "synth" } else { "check" },
                "type": self.apply(&out.ty).show(),
                "row": row.map(|tail| self.apply_row(&EffRow::Exist(tail)).show()),
                "wanted": [out.wanted.start, out.wanted.end],
            });
            // A trace that cannot be written must not change the judgment.
            let _ = self.trace.as_mut().map(|sink| writeln!(sink, "{line}"));
        }
    }
}
