//! Witness-preserving erasure of source `newtype` boxes.
//!
//! The legacy pass removes a constructor or an irrefutable constructor match.
//! Typed Core keeps that same rewrite explicit as [`TypedValueKind::NewtypeRepr`]:
//! the inner and outer value witnesses both survive until semantic erasure, and
//! the independent verifier checks the coercion against the declared constructor.

use std::collections::BTreeSet;

use crate::types::ty::EffRow;
use prism_common::sym::Sym;

use super::traverse::{transform_function, Rewrite};
use super::{
    instantiate_constructor, CompSig, TypedBinder, TypedComp, TypedCompKind, TypedPattern,
    TypedValue, TypedValueKind, UncheckedTypedCore, VerifyEnv,
};

/// Rewrite counts for typed newtype erasure.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NewtypeEraseStats {
    ticks: u64,
}

impl NewtypeEraseStats {
    /// Number of constructor boxes and irrefutable matches removed.
    pub const fn ticks(self) -> u64 {
        self.ticks
    }
}

/// Erase newtype representation nodes without erasing their type witnesses.
///
/// This is total on arbitrary typed trees. A marked constructor whose declared
/// shape is not the required one-field newtype shape is left untouched; the
/// independent verifier remains responsible for rejecting an invalid input.
#[must_use]
pub fn erase_newtypes<P>(
    core: UncheckedTypedCore<P>,
    constructors: &BTreeSet<Sym>,
    env: &VerifyEnv,
) -> (UncheckedTypedCore<P>, NewtypeEraseStats) {
    if constructors.is_empty() {
        return (core, NewtypeEraseStats::default());
    }
    let mut pass = Erase {
        constructors,
        env,
        ticks: 0,
    };
    let functions = core
        .into_functions()
        .into_iter()
        .map(|function| transform_function(&mut pass, &function))
        .collect();
    (
        UncheckedTypedCore::new(functions),
        NewtypeEraseStats { ticks: pass.ticks },
    )
}

struct Erase<'a> {
    constructors: &'a BTreeSet<Sym>,
    env: &'a VerifyEnv,
    ticks: u64,
}

impl Rewrite for Erase<'_> {
    type Ctx = ();

    fn after_value(&mut self, value: TypedValue, (): &()) -> TypedValue {
        let (ty, kind) = value.into_parts();
        match kind {
            TypedValueKind::Ctor {
                name,
                instantiation,
                mut fields,
                ..
            } if self.constructors.contains(&name)
                && fields.len() == 1
                && self.newtype_shape(name, &instantiation).is_some() =>
            {
                self.ticks += 1;
                TypedValue::new(
                    ty,
                    TypedValueKind::NewtypeRepr {
                        constructor: name,
                        instantiation,
                        value: Box::new(fields.pop().expect("checked newtype field")),
                    },
                )
            }
            other => TypedValue::new(ty, other),
        }
    }

    fn after_comp(&mut self, _original: &TypedComp, comp: TypedComp, (): &()) -> TypedComp {
        let TypedCompKind::Case(_, arms) = comp.kind() else {
            return comp;
        };
        // Match compilation can leave a fallback after the newtype arm.
        // The outer constructor always matches. Tests on its field and
        // their fallbacks live inside that first arm.
        let [(
            TypedPattern::Ctor {
                name,
                instantiation,
                fields,
            },
            _,
        ), ..] = arms.as_slice()
        else {
            return comp;
        };
        if !self.constructors.contains(name) || fields.len() != 1 {
            return comp;
        }
        let Some(field_ty) = self.newtype_shape(*name, instantiation) else {
            return comp;
        };
        let binder = fields[0]
            .clone()
            .unwrap_or_else(|| TypedBinder::new(Sym::from("_"), field_ty.clone()));
        let constructor = *name;
        let instantiation = instantiation.clone();
        let (sig, TypedCompKind::Case(scrutinee, mut arms)) = comp.into_parts() else {
            unreachable!("checked case")
        };
        let (_, body) = arms.swap_remove(0);
        let projected = TypedValue::new(
            field_ty.clone(),
            TypedValueKind::NewtypeRepr {
                constructor,
                instantiation,
                value: Box::new(scrutinee),
            },
        );
        let first = TypedComp::new(
            CompSig::new(field_ty, EffRow::Empty),
            TypedCompKind::Return(projected),
        );
        self.ticks += 1;
        TypedComp::new(
            sig,
            TypedCompKind::Bind(Box::new(first), binder, Box::new(body)),
        )
    }
}

impl Erase<'_> {
    fn newtype_shape(
        &self,
        name: Sym,
        instantiation: &[super::CoreInstantiation],
    ) -> Option<super::CoreType> {
        let signature = self.env.constructor(name)?;
        let instantiated = instantiate_constructor(signature, instantiation).ok()?;
        let [field] = instantiated.fields.as_slice() else {
            return None;
        };
        Some(field.clone())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use crate::core::pretty::pp_core;
    use crate::types::Type;

    use super::*;
    use crate::core::typed::violation::Violation;
    use crate::core::typed::{
        verify, ConstructorSig, CoreFnSig, CoreType, Elaborated, TypedCoreFn, UncheckedTypedCore,
    };

    fn fixture(mark_newtype: bool) -> (UncheckedTypedCore<Elaborated>, VerifyEnv, BTreeSet<Sym>) {
        let constructor = Sym::new("UserId");
        let newtype = CoreType::Source(Type::Con(Sym::new("Id"), Vec::new()));
        let field = CoreType::Source(Type::Int);
        let pure_int = CompSig::new(field.clone(), EffRow::Empty);
        let inner = TypedValue::new(field.clone(), TypedValueKind::Int(42));
        let wrapped = TypedValue::new(
            newtype.clone(),
            TypedValueKind::Ctor {
                name: constructor,
                tag: 0,
                instantiation: Vec::new(),
                fields: vec![inner],
            },
        );
        let binder = TypedBinder::new(Sym::new("id"), field.clone());
        let body = TypedComp::new(
            pure_int.clone(),
            TypedCompKind::Case(
                wrapped,
                vec![(
                    TypedPattern::Ctor {
                        name: constructor,
                        instantiation: Vec::new(),
                        fields: vec![Some(binder.clone())],
                    },
                    TypedComp::new(
                        pure_int.clone(),
                        TypedCompKind::Return(TypedValue::new(
                            field.clone(),
                            TypedValueKind::Var {
                                name: binder.name(),
                                instantiation: Vec::new(),
                            },
                        )),
                    ),
                )],
            ),
        );
        let typed = UncheckedTypedCore::new(vec![TypedCoreFn::new(
            Sym::new("main"),
            Vec::new(),
            body,
            CoreFnSig::new(Vec::new(), Vec::new(), pure_int),
            0,
        )]);
        let mut env = VerifyEnv::new();
        env.insert_constructor(
            constructor,
            ConstructorSig::new(Vec::new(), 0, vec![field], newtype),
        );
        if mark_newtype {
            env.mark_newtype_constructor(constructor);
        }
        (typed, env, BTreeSet::from([constructor]))
    }

    #[test]
    fn typed_erasure_removes_the_constructor_box_and_the_irrefutable_match() {
        let (typed, env, constructors) = fixture(true);
        let checked = verify(typed.clone(), &env).expect("fixture is valid before newtype erasure");
        assert!(
            pp_core(&checked.erase()).contains("UserId"),
            "the fixture must start with the newtype constructor present"
        );

        let (rewritten, stats) = erase_newtypes(typed, &constructors, &env);
        let rewritten =
            verify(rewritten, &env).expect("newtype witnesses verify after the typed pass");
        let erased = rewritten.erase();

        // Both the constructor box and the irrefutable constructor match are
        // rewritten, and each `NewtypeRepr` erases transparently to its inner
        // witness, so no `UserId` constructor survives semantic erasure.
        assert_eq!(stats.ticks(), 2);
        assert!(
            !pp_core(&erased).contains("UserId"),
            "the erased result must carry no newtype constructor node"
        );
    }

    #[test]
    fn verifier_rejects_one_field_data_forged_as_newtype_evidence() {
        let (typed, env, constructors) = fixture(false);
        verify(typed.clone(), &env)
            .expect("ordinary one-field constructor is valid before coercion");

        let (forged, _) = erase_newtypes(typed, &constructors, &env);
        let violations = verify(forged, &env)
            .expect_err("ordinary one-field data must not prove a newtype coercion");
        assert!(violations
            .iter()
            .any(|violation| matches!(violation.kind(), Violation::NotANewtype { .. })));
    }
}
