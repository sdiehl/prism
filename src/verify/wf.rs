// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

//! The independent well-formedness verifier for internal Logic IR. It proves an
//! [`Obligation`] is well-sorted: every variable and function reference resolves,
//! every builtin is applied at its arity and argument sorts, and every assumption
//! and the goal are `Bool`. It performs no inference and repairs nothing; it only
//! checks. Since the internal IR has no surface syntax, a failure here means a compiler bug
//! built an ill-formed obligation, so the error carries the canonical code rather
//! than surfacing as an opaque panic downstream.

use crate::error::{ErrorCode, SMT_LOGIC_WELLFORMED};
use crate::verify::logic::{Contract, FuncDecl, FuncId, LogicExpr, LogicSort, Obligation, VarId};
use crate::verify::registry::LogicBuiltin::{
    Add, And, Eq, Ge, Gt, Implies, Ite, Le, Lt, Neg, Not, Or, Sub,
};
use crate::verify::registry::{Arity, LogicBuiltin};
use prism_common::worklist::{Descend, Stack, Stk};

/// A well-formedness failure. All variants carry [`SMT_LOGIC_WELLFORMED`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum WfError {
    UnknownVar(VarId),
    UnknownFunc(FuncId),
    BuiltinArity {
        symbol: &'static str,
        got: usize,
    },
    FuncArity {
        func: FuncId,
        expected: usize,
        got: usize,
    },
    Sort {
        context: &'static str,
        expected: LogicSort,
        got: LogicSort,
    },
    AssumptionNotBool(LogicSort),
    GoalNotBool(LogicSort),
    RequiresNotBool(LogicSort),
    EnsuresNotBool(LogicSort),
}

impl WfError {
    // Every variant shares one code, so `self` is unused. Keeping `&self` matches
    // every other error type's `.code()` accessor and permits distinct per-variant
    // codes without changing call sites.
    #[allow(clippy::unused_self)]
    pub(crate) const fn code(&self) -> ErrorCode {
        SMT_LOGIC_WELLFORMED
    }
}

/// The declaration context a term is sorted against: the free variables in scope
/// and the uninterpreted functions it may apply. Both an obligation and a contract
/// clause reduce to sorting their terms over one of these.
struct Env<'a> {
    vars: &'a [LogicSort],
    funcs: &'a [FuncDecl],
}

/// Prove `ob` well-formed: every assumption and the goal are `Bool` over a
/// well-sorted term tree.
pub(crate) fn check(ob: &Obligation) -> Result<(), WfError> {
    let env = Env {
        vars: &ob.vars,
        funcs: &ob.funcs,
    };
    for a in &ob.assumptions {
        let s = sort_of(&env, a)?;
        if s != LogicSort::Bool {
            return Err(WfError::AssumptionNotBool(s));
        }
    }
    let g = sort_of(&env, &ob.goal)?;
    if g != LogicSort::Bool {
        return Err(WfError::GoalNotBool(g));
    }
    Ok(())
}

/// Prove a [`Contract`] well-formed: every `requires` clause is `Bool` over the
/// parameters, and every `ensures` clause is `Bool` over the parameters plus the
/// result binder. Contracts declare no uninterpreted functions, so a
/// clause that applies one is rejected as an unknown function.
pub(crate) fn check_contract(c: &Contract) -> Result<(), WfError> {
    let req_env = Env {
        vars: &c.params,
        funcs: &[],
    };
    for r in &c.requires {
        let s = sort_of(&req_env, r)?;
        if s != LogicSort::Bool {
            return Err(WfError::RequiresNotBool(s));
        }
    }
    let mut ens_vars = c.params.clone();
    ens_vars.push(c.result);
    let ens_env = Env {
        vars: &ens_vars,
        funcs: &[],
    };
    for e in &c.ensures {
        let s = sort_of(&ens_env, e)?;
        if s != LogicSort::Bool {
            return Err(WfError::EnsuresNotBool(s));
        }
    }
    Ok(())
}

/// Infer the sort of a well-formed term, or report the first offending node.
fn sort_of(env: &Env<'_>, e: &LogicExpr) -> Result<LogicSort, WfError> {
    Stack::new().enter(|stk| sort_at(stk, env, e)).finish()
}

// Subterms are sorted through `stk`, so a deep term nests on the heap.
async fn sort_at(stk: &mut Stk, env: &Env<'_>, e: &LogicExpr) -> Result<LogicSort, WfError> {
    match e {
        LogicExpr::Var(v) => env
            .vars
            .get(v.0 as usize)
            .copied()
            .ok_or(WfError::UnknownVar(*v)),
        LogicExpr::Bool(_) => Ok(LogicSort::Bool),
        LogicExpr::Int(_) => Ok(LogicSort::Int),
        LogicExpr::Builtin(b, args) => builtin_sort(stk, env, *b, args).await,
        LogicExpr::App(f, args) => {
            let decl = env
                .funcs
                .get(f.0 as usize)
                .ok_or(WfError::UnknownFunc(*f))?;
            if args.len() != decl.params.len() {
                return Err(WfError::FuncArity {
                    func: *f,
                    expected: decl.params.len(),
                    got: args.len(),
                });
            }
            for (arg, &want) in args.iter().zip(&decl.params) {
                expect(stk, env, arg, want, "function argument").await?;
            }
            Ok(decl.result)
        }
    }
}

/// Check `e` has exactly sort `want`.
async fn expect(
    stk: &mut Stk,
    env: &Env<'_>,
    e: &LogicExpr,
    want: LogicSort,
    context: &'static str,
) -> Result<(), WfError> {
    let got = stk.descend(|stk| sort_at(stk, env, e)).await?;
    if got == want {
        Ok(())
    } else {
        Err(WfError::Sort {
            context,
            expected: want,
            got,
        })
    }
}

const fn check_arity(b: LogicBuiltin, n: usize) -> Result<(), WfError> {
    let ok = match b.arity() {
        Arity::Exactly(k) => n == k,
        Arity::AtLeast(k) => n >= k,
    };
    if ok {
        Ok(())
    } else {
        Err(WfError::BuiltinArity {
            symbol: b.symbol(),
            got: n,
        })
    }
}

/// The sort rules for the builtin operators. This is the canonical home for
/// "which arguments must be what sort, and what does the result become"; the
/// registry owns tags/symbols/arity, this owns sorts.
async fn builtin_sort(
    stk: &mut Stk,
    env: &Env<'_>,
    b: LogicBuiltin,
    args: &[LogicExpr],
) -> Result<LogicSort, WfError> {
    check_arity(b, args.len())?;
    match b {
        Not => {
            expect(stk, env, &args[0], LogicSort::Bool, "not").await?;
            Ok(LogicSort::Bool)
        }
        And | Or => {
            for a in args {
                expect(stk, env, a, LogicSort::Bool, b.symbol()).await?;
            }
            Ok(LogicSort::Bool)
        }
        Implies => {
            expect(stk, env, &args[0], LogicSort::Bool, "=>").await?;
            expect(stk, env, &args[1], LogicSort::Bool, "=>").await?;
            Ok(LogicSort::Bool)
        }
        Ite => {
            expect(stk, env, &args[0], LogicSort::Bool, "ite condition").await?;
            let t = stk.descend(|stk| sort_at(stk, env, &args[1])).await?;
            expect(stk, env, &args[2], t, "ite branches").await?;
            Ok(t)
        }
        Eq => {
            let l = stk.descend(|stk| sort_at(stk, env, &args[0])).await?;
            expect(stk, env, &args[1], l, "=").await?;
            Ok(LogicSort::Bool)
        }
        Lt | Le | Gt | Ge => {
            expect(stk, env, &args[0], LogicSort::Int, b.symbol()).await?;
            expect(stk, env, &args[1], LogicSort::Int, b.symbol()).await?;
            Ok(LogicSort::Bool)
        }
        Add => {
            for a in args {
                expect(stk, env, a, LogicSort::Int, "+").await?;
            }
            Ok(LogicSort::Int)
        }
        Sub => {
            expect(stk, env, &args[0], LogicSort::Int, "-").await?;
            expect(stk, env, &args[1], LogicSort::Int, "-").await?;
            Ok(LogicSort::Int)
        }
        Neg => {
            expect(stk, env, &args[0], LogicSort::Int, "-").await?;
            Ok(LogicSort::Int)
        }
    }
}
