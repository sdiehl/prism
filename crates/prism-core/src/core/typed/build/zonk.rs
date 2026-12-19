//! Final substitution and zonking after witness constraints are solved.

use crate::types::ty::{EffRow, Label};
use crate::types::Type;

use super::super::{
    CompSig, CoreFnSig, CoreInstantiation, CoreType, LoweredType, TypedBinder, TypedComp,
    TypedCompKind, TypedPattern, TypedValue, TypedValueKind,
};
use super::env::{lower_value_type, source_type};
use super::solve::{is_scalar, Solver};
use crate::core::typed::{run_native, Depth};
use prism_common::worklist;
use std::mem;

enum Site<'a> {
    Comp(&'a mut TypedComp),
    Value(&'a mut TypedValue),
}

impl Solver {
    fn final_core(&self, ty: &CoreType) -> CoreType {
        // A scalar source type is final as written.
        if let CoreType::Source(source) = ty {
            if is_scalar(source) {
                return lower_value_type(source);
            }
        }
        run_native(self.final_core_step(&mut Depth::native(), ty))
    }

    async fn final_core_step(&self, depth: &mut Depth<'_>, ty: &CoreType) -> CoreType {
        if let CoreType::Source(Type::Exist(id)) = ty {
            if !self.core.contains_key(id)
                && !self.types.contains_key(id)
                && self.int_defaults.contains(id)
            {
                return CoreType::Source(Type::Int);
            }
        }
        // Only a source head can change shape during resolution. Rebuilding
        // a whole function here would resolve every nested witness again
        // when final_sig descends into its parameters and result.
        match ty {
            CoreType::Source(Type::Exist(id)) if self.core.contains_key(id) => {
                depth
                    .descend(async |depth| self.final_core_step(depth, &self.core[id]).await)
                    .await
            }
            CoreType::Source(Type::Exist(id)) if self.types.contains_key(id) => {
                let resolved = CoreType::Source(self.resolve_type(&self.types[id]));
                depth
                    .descend(async |depth| self.final_core_step(depth, &resolved).await)
                    .await
            }
            CoreType::Source(ty) => lower_value_type(&self.final_type_child(depth, ty).await),
            CoreType::Thunk(sig) => {
                CoreType::Thunk(Box::new(self.final_sig_step(depth, sig).await))
            }
            CoreType::Function(sig) => {
                CoreType::Function(Box::new(self.final_fn_sig_step(depth, sig).await))
            }
            CoreType::Ref(inner) => CoreType::Ref(Box::new(
                depth
                    .descend(async |depth| self.final_core_step(depth, inner).await)
                    .await,
            )),
            CoreType::ReuseToken(inner) => CoreType::ReuseToken(Box::new(
                depth
                    .descend(async |depth| self.final_core_step(depth, inner).await)
                    .await,
            )),
            CoreType::Lowered(kind) => CoreType::Lowered(match kind {
                LoweredType::Word => LoweredType::Word,
                LoweredType::Eff(row) => LoweredType::Eff(self.final_row_step(depth, row).await),
                LoweredType::Queue(row) => {
                    LoweredType::Queue(self.final_row_step(depth, row).await)
                }
                LoweredType::QueueView(row) => {
                    LoweredType::QueueView(self.final_row_step(depth, row).await)
                }
            }),
        }
    }

    fn final_sig(&self, sig: &CompSig) -> CompSig {
        CompSig::new(self.final_core(sig.result()), self.final_row(sig.effects()))
    }

    async fn final_sig_step(&self, depth: &mut Depth<'_>, sig: &CompSig) -> CompSig {
        CompSig::new(
            depth
                .descend(async |depth| self.final_core_step(depth, sig.result()).await)
                .await,
            self.final_row_step(depth, sig.effects()).await,
        )
    }

    pub(super) fn final_fn_sig(&self, sig: &CoreFnSig) -> CoreFnSig {
        run_native(self.final_fn_sig_step(&mut Depth::native(), sig))
    }

    async fn final_fn_sig_step(&self, depth: &mut Depth<'_>, sig: &CoreFnSig) -> CoreFnSig {
        let params = worklist::map(sig.params(), async |ty| {
            depth
                .descend(async |depth| self.final_core_step(depth, ty).await)
                .await
        })
        .await;
        let body = self.final_sig_step(depth, sig.body()).await;
        CoreFnSig::new(sig.quantifiers().to_vec(), params, body)
    }

    pub(super) fn final_type(&self, ty: &Type) -> Type {
        if is_scalar(ty) {
            return ty.clone();
        }
        run_native(self.final_type_step(&mut Depth::native(), ty))
    }

    async fn final_type_child(&self, depth: &mut Depth<'_>, ty: &Type) -> Type {
        if is_scalar(ty) {
            return ty.clone();
        }
        depth
            .descend(async |depth| self.final_type_step(depth, ty).await)
            .await
    }

    async fn final_types(&self, depth: &mut Depth<'_>, types: &[Type]) -> Vec<Type> {
        worklist::map(types, async |ty| self.final_type_child(depth, ty).await).await
    }

    async fn final_type_step(&self, depth: &mut Depth<'_>, ty: &Type) -> Type {
        match ty {
            Type::Exist(id) if self.types.contains_key(id) => {
                self.final_type_child(depth, &self.types[id]).await
            }
            Type::Exist(id) if self.core.contains_key(id) => {
                // Keep an impossible source/Core crossing visible to the
                // independent checker; it will become a coded E9997 violation
                // instead of being silently rewritten to Unit.
                let core = depth
                    .descend(async |depth| self.final_core_step(depth, &self.core[id]).await)
                    .await;
                source_type(&core).unwrap_or(Type::Exist(*id))
            }
            Type::Exist(id) if self.int_defaults.contains(id) => Type::Int,
            Type::Exist(_) => Type::Unit,
            Type::Forall(name, body) => {
                Type::Forall(*name, Box::new(self.final_type_child(depth, body).await))
            }
            Type::RowForall(name, body) => {
                Type::RowForall(*name, Box::new(self.final_type_child(depth, body).await))
            }
            Type::Fun(params, effects, result) => Type::Fun(
                self.final_types(depth, params).await,
                self.final_row_step(depth, effects).await,
                Box::new(self.final_type_child(depth, result).await),
            ),
            Type::Con(name, args) => Type::Con(*name, self.final_types(depth, args).await),
            Type::App(head, arg) => Type::app(
                self.final_type_child(depth, head).await,
                self.final_type_child(depth, arg).await,
            ),
            Type::Tuple(fields) => Type::Tuple(self.final_types(depth, fields).await),
            Type::UnboxedTuple(fields) => Type::UnboxedTuple(self.final_types(depth, fields).await),
            Type::UnboxedRecord(fields) => Type::UnboxedRecord(
                worklist::map(fields, async |(name, ty)| {
                    (*name, self.final_type_child(depth, ty).await)
                })
                .await,
            ),
            Type::OrNull(inner) => {
                Type::OrNull(Box::new(self.final_type_child(depth, inner).await))
            }
            Type::Row(row) => Type::Row(self.final_row_step(depth, row).await),
            Type::Coeffect(inner, row) => Type::Coeffect(
                Box::new(self.final_type_child(depth, inner).await),
                row.clone(),
            ),
            other => other.clone(),
        }
    }

    pub(super) fn final_row(&self, row: &EffRow) -> EffRow {
        if matches!(row, EffRow::Empty) {
            return EffRow::Empty;
        }
        run_native(self.final_row_step(&mut Depth::native(), row))
    }

    async fn final_row_step(&self, depth: &mut Depth<'_>, row: &EffRow) -> EffRow {
        if matches!(row, EffRow::Empty) {
            return EffRow::Empty;
        }
        let row = self.resolve_row(row);
        let tail = match row.tail() {
            EffRow::Exist(_) => EffRow::Empty,
            other => other.clone(),
        };
        let mut labels = Vec::new();
        for label in row.labels() {
            labels.push(Label {
                name: label.name,
                args: self.final_types(depth, &label.args).await,
            });
        }
        EffRow::canonical(labels, tail)
    }

    fn final_instantiation(&self, instantiation: Vec<CoreInstantiation>) -> Vec<CoreInstantiation> {
        self.zonk_instantiation(instantiation)
            .into_iter()
            .map(|argument| match argument {
                CoreInstantiation::Type(ty) => CoreInstantiation::Type(self.final_type(&ty)),
                CoreInstantiation::Row(row) => CoreInstantiation::Row(self.final_row(&row)),
            })
            .collect()
    }

    pub(super) fn zonk_binder(&self, binder: &TypedBinder) -> TypedBinder {
        TypedBinder::new(binder.name, self.final_core(&binder.ty))
    }

    fn zonk_pattern(&self, pattern: TypedPattern) -> TypedPattern {
        match pattern {
            TypedPattern::Wild => TypedPattern::Wild,
            TypedPattern::Var(binder) => TypedPattern::Var(self.zonk_binder(&binder)),
            TypedPattern::Ctor {
                name,
                instantiation,
                fields,
            } => TypedPattern::Ctor {
                name,
                instantiation: self.final_instantiation(instantiation),
                fields: fields
                    .into_iter()
                    .map(|binder| binder.map(|binder| self.zonk_binder(&binder)))
                    .collect(),
            },
            TypedPattern::Tuple(fields) => TypedPattern::Tuple(
                fields
                    .into_iter()
                    .map(|binder| binder.map(|binder| self.zonk_binder(&binder)))
                    .collect(),
            ),
        }
    }

    // All constraints are solved. Updating a witness no longer depends
    // on child results, so keep the boxes and mutate each site once.
    pub(super) fn zonk_comp(&self, mut comp: TypedComp) -> TypedComp {
        worklist::visit(Site::Comp(&mut comp), |site, pending| match site {
            Site::Value(value) => self.zonk_value(value, pending),
            Site::Comp(term) => self.zonk_term(term, pending),
        });
        comp
    }

    fn zonk_args(&self, args: &mut Vec<CoreInstantiation>) {
        *args = self.final_instantiation(mem::take(args));
    }

    fn zonk_value<'a>(&self, value: &'a mut TypedValue, pending: &mut Vec<Site<'a>>) {
        value.ty = self.final_core(&value.ty);
        match &mut value.kind {
            TypedValueKind::Var { instantiation, .. } => self.zonk_args(instantiation),
            TypedValueKind::Int(_)
            | TypedValueKind::I64(_)
            | TypedValueKind::U64(_)
            | TypedValueKind::Float(_)
            | TypedValueKind::Bool(_)
            | TypedValueKind::Unit
            | TypedValueKind::Str(_) => {}
            TypedValueKind::Reinterpret(child) => pending.push(Site::Value(child)),
            TypedValueKind::LoweredRepr { .. } | TypedValueKind::NewtypeRepr { .. } => {
                unreachable!("representation node reached typed elaboration zonker")
            }
            TypedValueKind::Thunk(body) => pending.push(Site::Comp(body)),
            TypedValueKind::Ctor {
                instantiation,
                fields,
                ..
            } => {
                self.zonk_args(instantiation);
                pending.extend(fields.iter_mut().map(Site::Value));
            }
            TypedValueKind::Tuple(fields) | TypedValueKind::UnboxedTuple(fields) => {
                pending.extend(fields.iter_mut().map(Site::Value));
            }
            TypedValueKind::UnboxedRecord(fields) => {
                pending.extend(fields.iter_mut().map(|(_, v)| Site::Value(v)));
            }
        }
    }

    fn zonk_term<'a>(&self, term: &'a mut TypedComp, pending: &mut Vec<Site<'a>>) {
        term.sig = self.final_sig(&term.sig);
        match &mut term.kind {
            TypedCompKind::Return(v)
            | TypedCompKind::Force(v)
            | TypedCompKind::Error(v)
            | TypedCompKind::FloatBuiltin(_, v)
            | TypedCompKind::Neg(_, v)
            | TypedCompKind::UnboxedProject(v, _) => pending.push(Site::Value(v)),
            TypedCompKind::Bind(first, binder, rest) => {
                *binder = self.zonk_binder(binder);
                pending.extend([Site::Comp(rest), Site::Comp(first)]);
            }
            TypedCompKind::Lam(params, body) => {
                for p in params {
                    *p = self.zonk_binder(p);
                }
                pending.push(Site::Comp(body));
            }
            TypedCompKind::App {
                callee,
                instantiation,
                args,
            } => {
                self.zonk_args(instantiation);
                pending.extend(args.iter_mut().map(Site::Value));
                pending.push(Site::Comp(callee));
            }
            TypedCompKind::If(condition, yes, no) => {
                pending.extend([Site::Comp(no), Site::Comp(yes), Site::Value(condition)]);
            }
            TypedCompKind::Prim(_, lhs, rhs) => {
                pending.extend([Site::Value(rhs), Site::Value(lhs)]);
            }
            TypedCompKind::Call {
                instantiation,
                args,
                ..
            }
            | TypedCompKind::Do {
                instantiation,
                args,
                ..
            }
            | TypedCompKind::StrBuiltin {
                instantiation,
                args,
                ..
            } => {
                self.zonk_args(instantiation);
                pending.extend(args.iter_mut().map(Site::Value));
            }
            TypedCompKind::Io(_, args) => pending.extend(args.iter_mut().map(Site::Value)),
            TypedCompKind::Case(scrutinee, arms) => {
                for (pat, body) in arms {
                    *pat = self.zonk_pattern(mem::replace(pat, TypedPattern::Wild));
                    pending.push(Site::Comp(body));
                }
                pending.push(Site::Value(scrutinee));
            }
            TypedCompKind::Handle {
                body,
                return_binder,
                return_body,
                finally_body,
                ops,
            } => {
                if let Some(b) = return_binder {
                    *b = self.zonk_binder(b);
                }
                for child in return_body.iter_mut().chain(finally_body) {
                    pending.push(Site::Comp(child));
                }
                for arm in &mut ops.arms {
                    self.zonk_args(&mut arm.instantiation);
                    for p in &mut arm.params {
                        *p = self.zonk_binder(p);
                    }
                    arm.resume = self.zonk_binder(&arm.resume);
                    pending.push(Site::Comp(&mut arm.body));
                }
                for forward in &mut ops.forwarded {
                    for ty in &mut forward.effect.args {
                        *ty = self.resolve_type(ty);
                    }
                }
                pending.push(Site::Comp(body));
            }
            TypedCompKind::Mask(_, body) => pending.push(Site::Comp(body)),
            TypedCompKind::Dup(_)
            | TypedCompKind::Drop(_)
            | TypedCompKind::WithReuse { .. }
            | TypedCompKind::Reuse(..)
            | TypedCompKind::InitAt(..)
            | TypedCompKind::RefNew(_)
            | TypedCompKind::RefGet(_)
            | TypedCompKind::RefSet(..) => {
                unreachable!("runtime node reached typed elaboration zonker")
            }
        }
    }
}
