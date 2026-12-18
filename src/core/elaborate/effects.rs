//! Handler scopes and effect routing for checked expressions.

use std::iter;

use prism_syntax::names;

use super::{
    Checked, CheckedHandler, Comp, CorePhase, Elab, Error, Expr, HandleOp, HandlerArm, Locals, Sym,
    Type, S,
};
use crate::core::builtins::PRINT;

/// The replay surface changes the checked print scheme from IO to Output.
/// A prelude-free program can still use the direct printer.
pub(super) fn routes_output(checked: &Checked) -> bool {
    if !checked.defs.eff_ops.contains_key(names::OUTPUT_PRINT_OP) {
        return false;
    }
    let Some(mut ty) = checked.interface.env.get(&Sym::from(PRINT)) else {
        return false;
    };
    while let Type::Forall(_, body) | Type::RowForall(_, body) = ty {
        ty = body;
    }
    matches!(ty, Type::Fun(_, row, _) if row.labels().into_iter().any(|label| label.name.as_str() == names::OUTPUT_EFFECT))
}

impl Elab<'_> {
    /// The same names extend local scope and hide polymorphic expansions.
    fn elab_clause(
        &mut self,
        body: &S<Expr<CorePhase>>,
        locals: &Locals,
        params: &[String],
        binder: &str,
    ) -> Result<Comp, Error> {
        let names = params.iter().map(String::as_str).chain(iter::once(binder));
        let mut inner = locals.clone();
        inner.extend(names.clone().map(|name| (name.to_owned(), None)));
        self.shadowing(names, |elab| elab.elab(body, &inner))
    }

    pub(super) fn elab_handler(
        &mut self,
        body: &S<Expr<CorePhase>>,
        arms: &[HandlerArm<CorePhase>],
        locals: &Locals,
    ) -> Result<Comp, Error> {
        let body = Box::new(self.elab(body, locals)?);
        let mut ops = Vec::new();
        let mut return_var = None;
        let mut return_body = None;
        let mut finally_body = None;
        for arm in arms {
            match arm {
                // Cleanup runs outside the handler and inherits no arm binders.
                HandlerArm::Finally(cleanup) => {
                    finally_body = Some(Box::new(self.elab(cleanup, locals)?));
                }
                HandlerArm::Return(name, clause) => {
                    return_var = Some(Sym::from(name));
                    return_body = Some(Box::new(self.elab_clause(clause, locals, &[], name)?));
                }
                HandlerArm::Op(name, params, resume, clause) => {
                    let params = super::binder_names(params);
                    let body = self.elab_clause(clause, locals, &params, resume)?;
                    ops.push(HandleOp {
                        name: Sym::from(name),
                        params: params.iter().map(Sym::from).collect(),
                        resume: Sym::from(resume),
                        body,
                    });
                }
                #[expect(
                    clippy::uninhabited_references,
                    reason = "Core has no surface handler sugar"
                )]
                HandlerArm::Sugar(never) => match *never {},
            }
        }
        let ops = CheckedHandler::new(ops).map_err(|name| {
            Error::InternalInvariant(format!(
                "duplicate handler operation `{name}` after checking"
            ))
        })?;
        Ok(Comp::Handle {
            body,
            return_var,
            return_body,
            finally_body,
            ops,
        })
    }

    pub(super) fn elab_mask(
        &mut self,
        effect: &str,
        body: &S<Expr<CorePhase>>,
        locals: &Locals,
    ) -> Result<Comp, Error> {
        let ops = self
            .checked
            .defs
            .eff_ops
            .iter()
            .filter(|(_, info)| info.effect_name.as_str() == effect)
            .map(|(name, _)| Sym::from(name))
            .collect();
        Ok(Comp::Mask(ops, Box::new(self.elab(body, locals)?)))
    }
}
