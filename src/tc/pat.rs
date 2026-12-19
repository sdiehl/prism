// Pattern checks borrow a thread-local work stack.
#![allow(clippy::future_not_send)]
use marginalia::Span;
use prism_common::worklist::{Descend, Stack, Stk};

use super::{Env, Tc};
use crate::error::{suggest, ErrKind, TypeError};
use crate::kw;
use crate::names;
use std::collections::BTreeSet;

use crate::sym::Sym;
use crate::syntax::ast::{self, Pattern, S};
use crate::types::ty::{EffRow, Kind, Type};

// A constructor opened at a use site: its applied head `Con(T, ..)`, the
// type-variable substitutions, and the row-variable substitutions to apply to
// its field types.
type OpenedCtor = (Type, Vec<(Sym, Type)>, Vec<(Sym, EffRow)>);

impl Tc<'_> {
    // Open a constructor's parameters with a fresh existential of the right sort
    // per parameter (a row existential for a `Row`-kinded one), returning the
    // applied head `Con(T, ..)` and the substitutions to apply to field types.
    pub(super) fn open_ctor(&mut self, info: &super::CtorInfo) -> OpenedCtor {
        let mut head = Vec::with_capacity(info.params.len());
        let mut tsubs = Vec::new();
        let mut rsubs = Vec::new();
        for (pn, k) in info.params.iter().zip(&info.param_kinds) {
            if *k == Kind::Row {
                let r = EffRow::Exist(self.push_ex_row());
                head.push(Type::Row(r.clone()));
                rsubs.push((*pn, r));
            } else {
                let t = Type::Exist(self.push_ex());
                head.push(t.clone());
                tsubs.push((*pn, t));
            }
        }
        (Type::Con(info.type_name, head), tsubs, rsubs)
    }

    pub(super) fn check_pat(
        &mut self,
        env: &Env,
        p: &S<Pattern>,
        ty: &Type,
    ) -> Result<Env, TypeError> {
        Stack::new()
            .enter(|stk| self.check_pat_step(stk, env, p, ty))
            .finish()
    }
    async fn check_pat_step(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        p: &S<Pattern>,
        ty: &Type,
    ) -> Result<Env, TypeError> {
        let span = p.span;
        match &p.node {
            Pattern::Wild => Ok(env.clone()),
            Pattern::Var(x) => {
                // The binding site's own type, for the same span table an
                // expression's goes in. `ty` here is often still an existential
                // opened from the constructor; `flush_spans` zonks the table once
                // the declaration's solutions are in hand, so what lands is the
                // solved field type rather than what was known at this moment.
                self.decl.pending.push((p.id, ty.clone()));
                // Rendered through the same canonical printer an expression uses,
                // rather than left to the raw `Type::show` fallback: otherwise a
                // binder reports a signature's variable under the spelling the
                // author wrote while every use of it reports the canonical letter.
                // A binding site evaluates nothing, so its row is empty.
                if self.session.track_tooltips {
                    self.decl.pending_tooltip_rows.push((p.id, EffRow::Empty));
                }
                let mut e2 = env.clone();
                e2.insert_local(Sym::from(x), ty.clone());
                Ok(e2)
            }
            Pattern::Int(lit) => {
                if lit.suffix != ast::Suffix::None {
                    return Err(ErrKind::SuffixedLiteralPattern.at(span));
                }
                self.equate(ty, &Type::Int).map_err(|e| e.at(span))?;
                Ok(env.clone())
            }
            Pattern::Float(_) => {
                self.equate(ty, &Type::Float).map_err(|e| e.at(span))?;
                Ok(env.clone())
            }
            Pattern::Char(_) => {
                self.equate(ty, &Type::Char).map_err(|e| e.at(span))?;
                Ok(env.clone())
            }
            Pattern::Bool(_) => {
                self.equate(ty, &Type::Bool).map_err(|e| e.at(span))?;
                Ok(env.clone())
            }
            Pattern::Tuple(pats) => {
                let exs: Vec<u32> = pats.iter().map(|_| self.push_ex()).collect();
                let tup_ty = Type::Tuple(exs.iter().map(|e| Type::Exist(*e)).collect());
                self.equate(ty, &tup_ty).map_err(|e| e.at(span))?;
                let mut env2 = env.clone();
                for (pat, ex) in pats.iter().zip(&exs) {
                    let t = self.apply(&Type::Exist(*ex));
                    env2 = stk
                        .descend(|stk| self.check_pat_step(stk, &env2, pat, &t))
                        .await?;
                }
                Ok(env2)
            }
            // Unreachable after desugaring, which splits an alternation into one
            // arm per alternative. Every alternative is checked against the same
            // scrutinee type and binds the same names, so the first one's
            // environment stands for all of them.
            Pattern::Or(alts) => {
                let mut out = None;
                for alt in alts {
                    let e2 = stk
                        .descend(|stk| self.check_pat_step(stk, env, alt, ty))
                        .await?;
                    out.get_or_insert(e2);
                }
                Ok(out.unwrap_or_else(|| env.clone()))
            }
            Pattern::Record(ctor_name, field_pats, spread) => {
                let info = self.session.ctors.get(ctor_name).cloned().ok_or_else(|| {
                    ErrKind::UnknownRecordConstructor {
                        ctor_name: ctor_name.clone(),
                    }
                    .at(span)
                    .maybe_help(suggest::suggestion(
                        ctor_name,
                        self.session.ctors.keys().map(|k| names::bare_name(k)),
                    ))
                })?;
                // Without `..`, a record pattern must bind every field: the `..`
                // spread is what licenses omitting the rest. Enforcing this
                // makes the spread meaningful (it was previously parsed and
                // dropped) and turns a forgotten field into a pointed error
                // rather than a silent wildcard.
                if !*spread {
                    let mentioned: BTreeSet<&str> =
                        field_pats.iter().map(|(f, _)| f.as_str()).collect();
                    let missing: Vec<&str> = info
                        .fields
                        .iter()
                        .map(|s| s.as_str())
                        .filter(|f| !mentioned.contains(f))
                        .collect();
                    if !missing.is_empty() {
                        return Err(ErrKind::IncompleteRecordPattern {
                            ctor_name: ctor_name.clone(),
                            missing: missing.join(", "),
                        }
                        .at(span));
                    }
                }
                let (result, tsubs, rsubs) = self.open_ctor(&info);
                self.equate(ty, &result).map_err(|e| e.at(span))?;
                let mut env2 = env.clone();
                for (fname, fpat) in field_pats {
                    let fi = info
                        .fields
                        .iter()
                        .position(|f| f.as_str() == fname)
                        .ok_or_else(|| {
                            ErrKind::UnknownField {
                                field: fname.clone(),
                                ctor: ctor_name.clone(),
                            }
                            .at(span)
                            .maybe_help(suggest::suggestion(
                                fname,
                                info.fields.iter().map(|f| f.as_str()),
                            ))
                        })?;
                    let ft = info.args[fi].instantiate(&tsubs, &rsubs);
                    let ft = self.apply(&ft);
                    env2 = stk
                        .descend(|stk| self.check_pat_step(stk, &env2, fpat, &ft))
                        .await?;
                }
                Ok(env2)
            }
            // `Null` / `This(x)` match a nullable. The scrutinee is unified with
            // `OrNull(?a)`; `This(x)` binds `x` to the element, `Null` binds
            // nothing. The element's non-null soundness was already fixed where the
            // nullable was built, so the pattern does not re-check it.
            Pattern::Ctor(name, subs) if name == kw::CTOR_NULL || name == kw::CTOR_THIS => {
                let elem_ex = self.push_ex();
                self.equate(ty, &Type::OrNull(Box::new(Type::Exist(elem_ex))))
                    .map_err(|e| e.at(span))?;
                let arity = usize::from(name == kw::CTOR_THIS);
                if subs.len() != arity {
                    return Err(ErrKind::CtorArity {
                        name: name.clone(),
                        expected: arity,
                        got: subs.len(),
                    }
                    .at(span));
                }
                if let [sub] = subs.as_slice() {
                    let elem = self.apply(&Type::Exist(elem_ex));
                    stk.descend(|stk| self.check_pat_step(stk, env, sub, &elem))
                        .await
                } else {
                    Ok(env.clone())
                }
            }
            Pattern::Ctor(name, subs) => {
                let info = self.session.ctors.get(name).cloned().ok_or_else(|| {
                    ErrKind::UnknownConstructor { name: name.clone() }
                        .at(span)
                        .maybe_help(suggest::suggestion(
                            name,
                            self.session.ctors.keys().map(|k| names::bare_name(k)),
                        ))
                })?;
                let (result, tsubs, rsubs) = self.open_ctor(&info);
                self.equate(ty, &result).map_err(|e| e.at(span))?;
                if subs.len() != info.args.len() {
                    return Err(ErrKind::CtorArity {
                        name: name.clone(),
                        expected: info.args.len(),
                        got: subs.len(),
                    }
                    .at(span));
                }
                let mut env2 = env.clone();
                for (sub, arg) in subs.iter().zip(&info.args) {
                    let at = arg.instantiate(&tsubs, &rsubs);
                    let at = self.apply(&at);
                    env2 = stk
                        .descend(|stk| self.check_pat_step(stk, &env2, sub, &at))
                        .await?;
                }
                Ok(env2)
            }
        }
    }

    fn field_type(&self, info: &super::CtorInfo, fi: usize, ty: &Type) -> Type {
        let ft = match ty {
            Type::Con(_, args) => info.instantiate_field(fi, args),
            _ => info.args[fi].clone(),
        };
        self.apply(&ft)
    }

    pub(super) fn find_field_projection(
        &self,
        span: Span,
        type_name: &str,
        field: &str,
        ty: &Type,
    ) -> Result<(String, Type, usize, usize), TypeError> {
        let constructors: Vec<_> = self
            .session
            .ctors
            .iter()
            .filter(|(_, info)| info.type_name.as_str() == type_name)
            .collect();
        let found = constructors.iter().find_map(|(name, info)| {
            info.fields
                .iter()
                .position(|candidate| candidate.as_str() == field)
                .map(|fi| (*name, *info, fi))
        });
        let Some((ctor_name, info, fi)) = found else {
            return Err(ErrKind::NoFieldOnType {
                field: field.to_string(),
                ctor_name: type_name.to_string(),
            }
            .at(span));
        };
        if constructors.len() != 1 {
            return Err(ErrKind::PartialFieldProjection {
                field: field.to_string(),
                ty: type_name.to_string(),
                constructors: constructors.len(),
            }
            .at(span));
        }
        Ok((
            ctor_name.clone(),
            self.field_type(info, fi, ty),
            fi,
            info.args.len(),
        ))
    }

    pub(super) fn find_update_field(
        &self,
        span: Span,
        type_name: &str,
        field: &str,
        ty: &Type,
    ) -> Result<(String, Type, usize, usize), TypeError> {
        let mut constructors: Vec<_> = self
            .session
            .ctors
            .iter()
            .filter(|(_, info)| info.type_name.as_str() == type_name)
            .collect();
        let constructor_count = constructors.len();
        let Some((ctor_name, info)) = constructors.pop().filter(|_| constructors.is_empty()) else {
            return Err(ErrKind::UpdatePathMultiCtor {
                ty: type_name.to_string(),
                n: constructor_count,
            }
            .at(span));
        };
        let fi = info
            .fields
            .iter()
            .position(|candidate| candidate.as_str() == field)
            .ok_or_else(|| {
                ErrKind::NoFieldOnType {
                    field: field.to_string(),
                    ctor_name: type_name.to_string(),
                }
                .at(span)
            })?;
        Ok((
            ctor_name.clone(),
            self.field_type(info, fi, ty),
            fi,
            info.args.len(),
        ))
    }
}
