//! Source-level ownership keeps handlers visible to allocation checks and dumps.
use super::{
    rc, reuse, verify, CompSig, CoreInstantiation, CoreViolation, Elaborated, TypedBinder,
    TypedComp, TypedCompKind, TypedCore, TypedForward, TypedHandleOp, TypedHandler, VerifyEnv,
};
use crate::core::{fbip::Sigs, Core};
use prism_common::sym::Sym;

pub(super) struct SourceOwned;
pub(super) struct SourceReused;

/// Apply the native ownership algorithms before effect lowering.
///
/// # Errors
/// Returns verifier findings at either ownership boundary.
pub fn source_ownership(
    core: TypedCore<Elaborated>,
    sigs: &Sigs,
    env: &VerifyEnv,
) -> Result<Core, Vec<CoreViolation>> {
    let owned = verify::<SourceOwned>(rc::insert_source(core, sigs), env)?;
    Ok(verify(reuse::reuse_source(owned), env)?.erase())
}

pub(super) struct HandlerFrame {
    sig: CompSig,
    return_binder: Option<TypedBinder>,
    has_return: bool,
    has_finally: bool,
    metadata: Vec<HandleMetadata>,
    forwarded: Vec<TypedForward>,
}

struct HandleMetadata {
    name: Sym,
    instantiation: Vec<CoreInstantiation>,
    params: Vec<TypedBinder>,
    resume: TypedBinder,
}

impl HandlerFrame {
    // Both worklists visit clauses in source order. Only operation parameters
    // and the return binder are owned. A resumption is in scope but never owned.
    pub(super) fn split<T>(
        sig: CompSig,
        body: TypedComp,
        return_binder: Option<TypedBinder>,
        return_body: Option<Box<TypedComp>>,
        finally_body: Option<Box<TypedComp>>,
        ops: TypedHandler,
        mut task: impl FnMut(TypedComp, &[TypedBinder], Option<&TypedBinder>) -> T,
    ) -> (Box<Self>, Vec<T>) {
        let has_return = return_body.is_some();
        let has_finally = finally_body.is_some();
        let mut tasks = vec![task(body, &[], None)];
        if let Some(body) = return_body {
            tasks.push(task(*body, return_binder.as_slice(), None));
        }
        if let Some(body) = finally_body {
            tasks.push(task(*body, &[], None));
        }
        let TypedHandler { arms, forwarded } = ops;
        let metadata = arms
            .into_iter()
            .map(|arm| {
                tasks.push(task(arm.body, &arm.params, Some(&arm.resume)));
                HandleMetadata {
                    name: arm.name,
                    instantiation: arm.instantiation,
                    params: arm.params,
                    resume: arm.resume,
                }
            })
            .collect();
        (
            Box::new(Self {
                sig,
                return_binder,
                has_return,
                has_finally,
                metadata,
                forwarded,
            }),
            tasks,
        )
    }

    pub(super) fn finish(self, results: &mut Vec<TypedComp>) {
        let Self {
            sig,
            return_binder,
            has_return,
            has_finally,
            metadata,
            forwarded,
        } = self;
        let body_count = 1 + usize::from(has_return) + usize::from(has_finally) + metadata.len();
        let start = results
            .len()
            .checked_sub(body_count)
            .expect("each handler clause has a rewritten body");
        let (body, return_body, finally_body, arms) = {
            let mut bodies = results.drain(start..);
            let body = Box::new(bodies.next().expect("a handled body exists"));
            let return_body =
                has_return.then(|| Box::new(bodies.next().expect("a return-clause body exists")));
            let finally_body =
                has_finally.then(|| Box::new(bodies.next().expect("a cleanup-clause body exists")));
            let arms = metadata
                .into_iter()
                .map(|arm| TypedHandleOp {
                    name: arm.name,
                    instantiation: arm.instantiation,
                    params: arm.params,
                    resume: arm.resume,
                    body: bodies.next().expect("an operation-clause body exists"),
                })
                .collect();
            let extra_body = bodies.next();
            debug_assert!(extra_body.is_none());
            (body, return_body, finally_body, arms)
        };
        results.push(TypedComp::new(
            sig,
            TypedCompKind::Handle {
                body,
                return_binder,
                return_body,
                finally_body,
                ops: TypedHandler { arms, forwarded },
            },
        ));
    }
}
