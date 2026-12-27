//! Branches share a lexical environment. Check the condition before either
//! arm, carrying the first arm's synthesized type into the second.
use prism_common::worklist::Stk;
use std::borrow::Cow;
use std::rc::Rc;

use super::rule::{Rule, RuleOut};

use super::{Core, Env, Expr, RowScope, Tc, Type, TypeError, S};

type Term = S<Expr<Core>>;
enum Step<'a> {
    Check(&'a Term, Rc<Type>),
    Synth(&'a Term),
    Expect(&'a Term),
    Apply,
    Trace(&'a Term, Option<Rc<Type>>, usize),
    Leave(&'a Term, bool),
}

impl Tc<'_> {
    pub(super) async fn branches(
        &mut self,
        stk: &mut Stk,
        env: &Env,
        condition: &Term,
        yes: &Term,
        no: &Term,
        expected: Option<&Type>,
    ) -> Result<Option<Type>, TypeError> {
        let boolean = Rc::new(Type::Bool);
        let mut scopes: Vec<(u32, Option<RowScope>)> = Vec::new();
        let mut steps = Vec::new();
        let mut types = Vec::new();
        if let Some(ty) = expected {
            let ty = Rc::new(ty.clone());
            steps.push(Step::Check(no, Rc::clone(&ty)));
            steps.push(Step::Check(yes, ty));
        } else {
            steps.push(Step::Apply);
            steps.push(Step::Expect(no));
            steps.push(Step::Synth(yes));
        }
        steps.push(Step::Check(condition, Rc::clone(&boolean)));
        let result = async {
            while let Some(step) = steps.pop() {
                match step {
                    Step::Check(node, ty) => {
                        if let Expr::If(c, t, f) = &node.node {
                            if !matches!(&*ty, Type::Forall(..) | Type::RowForall(..)) {
                                if self.session.track_tooltips {
                                    scopes.push(self.start_tooltip());
                                    steps.push(Step::Leave(node, false));
                                }
                                if self.trace.is_some() {
                                    steps.push(Step::Trace(
                                        node,
                                        Some(Rc::clone(&ty)),
                                        self.decl.wanted.len(),
                                    ));
                                }
                                steps.push(Step::Check(f, Rc::clone(&ty)));
                                steps.push(Step::Check(t, ty));
                                steps.push(Step::Check(c, Rc::clone(&boolean)));
                                continue;
                            }
                        }
                        self.check_child(stk, env, node, &ty).await?;
                    }
                    Step::Synth(node) => {
                        if let Expr::If(c, t, f) = &node.node {
                            if self.session.track_tooltips {
                                scopes.push(self.start_tooltip());
                            }
                            steps.push(Step::Leave(node, true));
                            if self.trace.is_some() {
                                steps.push(Step::Trace(node, None, self.decl.wanted.len()));
                            }
                            steps.push(Step::Apply);
                            steps.push(Step::Expect(f));
                            steps.push(Step::Synth(t));
                            steps.push(Step::Check(c, Rc::clone(&boolean)));
                        } else {
                            let mut ty = self.synth_child(stk, env, node).await?;
                            // A bare nullary constructor is polymorphic. The
                            // sibling must constrain its fresh arguments, not
                            // check against a universally quantified result.
                            if let Expr::Var(name) = &node.node {
                                if let Some(info) = self.session.ctors.get(name).cloned() {
                                    if info.args.is_empty() && !info.params.is_empty() {
                                        ty = self.open_ctor(&info).0;
                                    }
                                }
                            }
                            types.push(ty);
                        }
                    }
                    Step::Expect(node) => {
                        let ty = types.last_mut().expect("first arm");
                        *ty = self.apply(ty);
                        steps.push(Step::Check(node, Rc::new(ty.clone())));
                    }
                    Step::Apply => {
                        let ty = types.last_mut().expect("branch result");
                        *ty = self.apply(ty);
                    }
                    Step::Trace(node, expected, start) => {
                        let ty = expected.as_deref().map_or_else(
                            || Cow::Owned(types.last().expect("synthesized branch").clone()),
                            Cow::Borrowed,
                        );
                        self.trace_rule(
                            node,
                            &RuleOut {
                                rule: Rule::If,
                                ty,
                                wanted: start..self.decl.wanted.len(),
                            },
                        );
                    }
                    Step::Leave(node, synthesized) => {
                        if self.session.track_tooltips {
                            let (row, saved) = scopes.pop().expect("branch scope");
                            self.end_tooltip(node.id, node.span, row, saved)?;
                        }
                        if synthesized {
                            self.decl
                                .pending
                                .push((node.id, types.last().expect("synthesized branch").clone()));
                        }
                    }
                }
            }
            Ok(types.pop())
        }
        .await;
        if let Some((_, saved)) = scopes.into_iter().next() {
            self.expr.cur_row = saved;
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use marginalia::Span;

    use crate::core::elaborate::elaborate_expr;
    use crate::core::Comp;
    use crate::stack_gate::{run, DEPTH};
    use crate::syntax::ast::{sp, Arm, Expr, Pattern, Spanned};
    use crate::syntax::desugar::desugar_expr;
    use crate::types::{infer_expr, Type};

    #[test]
    fn deep_branch_inference_and_elaboration() {
        run(|| {
            let checked = crate::check("fn f() = true").unwrap();
            let span = Span::empty(0);
            let leaf = || Box::new(sp(Expr::Bool(true), span));
            for infer in [true, false] {
                let mut tree = leaf();
                for _ in 0..DEPTH {
                    let (yes, no) = if infer {
                        (tree, leaf())
                    } else {
                        (leaf(), tree)
                    };
                    tree = Box::new(sp(Expr::If(leaf(), yes, no), span));
                }
                let expr = desugar_expr(&tree).unwrap();
                assert_eq!(infer_expr(&checked, &expr).unwrap().0, Type::Bool);
                let term =
                    elaborate_expr(&checked, &expr, &BTreeMap::new(), None, &BTreeMap::new())
                        .unwrap();
                assert!(matches!(term, Comp::Bind(..)));
            }
        });
    }

    #[test]
    fn deep_product_pattern() {
        run(|| {
            let checked =
                crate::check("type Nest = Wrap(Nest)\nfn nest() : Nest = nest()").unwrap();
            let span = Span::empty(0);
            let mut pat = Spanned::new(Pattern::Wild, span);
            for _ in 0..DEPTH {
                pat = Spanned::new(Pattern::Ctor("Wrap".into(), vec![pat]), span);
            }
            let arm = Arm {
                pat,
                guard: None,
                body: sp(Expr::Unit, span),
                alt: false,
            };
            let value = sp(
                Expr::Call(Box::new(sp(Expr::Var("nest".into()), span)), vec![]),
                span,
            );
            let term = sp(Expr::Match(Box::new(value), vec![arm]), span);
            let expr = desugar_expr(&term).unwrap();
            assert_eq!(infer_expr(&checked, &expr).unwrap().0, Type::Unit);
            let body =
                elaborate_expr(&checked, &expr, &BTreeMap::new(), None, &BTreeMap::new()).unwrap();
            assert!(matches!(body, Comp::Bind(..) | Comp::Case(..)));
        });
    }
}
