//! Termination ranking obligations: from a `total fn`'s `decreases`
//! measure, its preconditions, and the path conditions of each recursive call,
//! generate the nonnegative-integer ranking obligations whose `unsat` discharges
//! termination, reusing the SMT substrate that partial-correctness contracts use.
//!
//! For a self-recursive `total fn f` with measure `m` over its parameters and
//! preconditions `R`, and for each recursive-call edge under path condition `P`
//! with measure `m'` (the measure evaluated at the recursive arguments):
//!
//! ```text
//! entry:  R        =>  m  >= 0
//! edge:   R and P  =>  m' >= 0
//! edge:   R and P  =>  m' <  m
//! ```
//!
//! A separate obligation `R and P => Rg[args]` discharges a callee `g`'s
//! precondition where the body calls a contracted function, so a totality proof
//! that consumes `g` also shows the call stays inside `g`'s domain.
//!
//! Generation is solver-free and deterministic: an ineligible measure, parameter,
//! path condition, or argument leaves the function *pending* with a precise reason,
//! never "non-total". The obligations are the same `Obligation`/`SmtQuery` artifacts
//! contracts use, so `smtlib`/`normalize`/`query` carry them and the `solver`
//! adapter discharges them from [`crate::verify::run`]. Termination stays a
//! certificate family distinct from partial correctness: the two only combine into
//! total correctness when both close.

use super::locals::{self, ProofProgram};
use std::collections::{BTreeMap, BTreeSet};

use crate::syntax::ast::{Decl, Expr, Program, Total, S};
use crate::verify::check::{self, Checker};
use crate::verify::logic::{LogicExpr, LogicSort, Obligation};
use crate::verify::query::SmtQuery;
use crate::verify::totality::{self, Status};
use crate::verify::wf;
use prism_common::scc::tarjan_scc;

/// The role of one ranking obligation, for diagnostics and the SMT dump banner.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum RankKind {
    /// `R => m >= 0`: the measure is nonnegative on entry.
    EntryNonneg,
    /// `R and P => m' >= 0`: the measure stays nonnegative at recursive edge `i`.
    EdgeNonneg(usize),
    /// `R and P => m' < m`: the measure strictly decreases at recursive edge `i`.
    EdgeDecrease(usize),
    /// `R and P => Rg[args]`: callee `g`'s precondition holds at a call site.
    CallPrecondition(String),
}

impl RankKind {
    /// The one-line label for the `dump smt` banner and the failed-ranking report.
    pub(crate) fn label(&self) -> String {
        match self {
            Self::EntryNonneg => "entry: measure >= 0".to_string(),
            Self::EdgeNonneg(i) => format!("edge #{i}: measure >= 0"),
            Self::EdgeDecrease(i) => format!("edge #{i}: measure decreases"),
            Self::CallPrecondition(callee) => format!("call `{callee}`: precondition"),
        }
    }
}

/// One well-formed ranking obligation: its role and the SMT obligation to discharge.
pub(crate) struct RankObligation {
    pub(crate) kind: RankKind,
    pub(crate) ob: Obligation,
}

/// The ranking analysis of one measured `total fn`.
pub(crate) struct FnRanking {
    pub(crate) name: String,
    pub(crate) status: RankStatus,
}

pub(crate) enum RankStatus {
    /// The measure is well-formed; one obligation per role, ready to discharge.
    /// `edges` is the number of recursive-call edges the obligations cover.
    Obligations {
        edges: usize,
        obligations: Vec<RankObligation>,
    },
    /// The measure or an edge is outside the ranking fragment; a precise reason.
    Pending(String),
}

/// Analyze every `total fn` (not `assume total`) carrying a `decreases` measure.
/// Solver-free: a function never becomes a source error here, only obligations or a
/// pending reason.
pub(crate) fn generate(prog: &Program) -> Vec<FnRanking> {
    if !prog.fns.iter().any(measured) {
        return Vec::new();
    }
    let proof = locals::resolve(prog);
    generate_with(&proof, &totality::static_verdicts(&proof))
}

pub(super) fn generate_with(
    proof: &ProofProgram,
    verdicts: &BTreeMap<String, Status>,
) -> Vec<FnRanking> {
    let prog = &proof.program;
    // A malformed logical declaration is reported by the contract checker; here it
    // just means ranking cannot run, so every measured function is pending.
    let Ok(checker) = Checker::build(prog) else {
        return prog
            .fns
            .iter()
            .filter(|d| measured(d))
            .map(|d| FnRanking {
                name: d.name.clone(),
                status: RankStatus::Pending(
                    "the module's logical declarations did not check".to_string(),
                ),
            })
            .collect();
    };
    let index: BTreeMap<&str, usize> = prog
        .fns
        .iter()
        .enumerate()
        .map(|(i, d)| (d.name.as_str(), i))
        .collect();
    let by_name: BTreeMap<&str, &Decl> = prog.fns.iter().map(|d| (d.name.as_str(), d)).collect();
    // Direct-call graph over top-level functions, for mutual-recursion detection: a
    // measured function in a multi-member SCC is mutual recursion, which needs one
    // SCC-wide measure and stays pending (admitting each member alone is unsound).
    let adj: Vec<Vec<usize>> = prog
        .fns
        .iter()
        .map(|d| direct_callees(&d.body, &index))
        .collect();
    let mutual: BTreeSet<usize> = tarjan_scc(&adj)
        .into_iter()
        .filter(|scc| scc.len() > 1)
        .flatten()
        .collect();

    prog.fns
        .iter()
        .enumerate()
        .filter(|(_, d)| measured(d))
        .map(|(i, d)| {
            let status = if mutual.contains(&i) {
                RankStatus::Pending("mutual recursion is not supported yet".to_string())
            } else if let Some(reason) = proof.indirect_call(i) {
                RankStatus::Pending(reason)
            } else {
                let measure = d
                    .decreases
                    .as_ref()
                    .expect("measured filter guarantees a measure");
                analyze(&checker, &by_name, d, measure, verdicts)
            };
            FnRanking {
                name: d.name.clone(),
                status,
            }
        })
        .collect()
}

/// A `total fn` (proof obligation, not a trusted assumption) with a ranking measure.
fn measured(d: &Decl) -> bool {
    d.total == Total::Prove && d.decreases.is_some()
}

/// The indices of the top-level functions `body` directly calls, in increasing
/// order. A call whose head is not a named function (a constructor, primitive, or
/// higher-order value) is not an edge here.
fn direct_callees(body: &S<Expr>, index: &BTreeMap<&str, usize>) -> Vec<usize> {
    let mut sites = Vec::new();
    collect_sites(body, &mut Vec::new(), &mut sites);
    sites
        .iter()
        .filter_map(|s| index.get(s.callee.as_str()).copied())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

fn analyze(
    checker: &Checker,
    by_name: &BTreeMap<&str, &Decl>,
    d: &Decl,
    measure_expr: &S<Expr>,
    verdicts: &BTreeMap<String, Status>,
) -> RankStatus {
    // A lambda, an indirect call, or a call to a higher-order parameter could hide a
    // recursive call from the direct-call model, so a function whose recursion runs
    // through a closure would show zero edges and be unsoundly "verified". Reject
    // such a body as pending before generating any obligation.
    if let Err(reason) = first_order_body(&d.body) {
        return RankStatus::Pending(reason);
    }
    let Some(params) = check::logical_param_sorts(d) else {
        return RankStatus::Pending(
            "a parameter is not `Int`/`Bool`, outside the ranking fragment".to_string(),
        );
    };
    let requires = match elab_clauses(checker, d, &params, &d.requires) {
        Ok(r) => r,
        Err(reason) => return RankStatus::Pending(reason),
    };
    let Ok((measure, msort)) = checker.elab_expr(d, &params, measure_expr) else {
        return RankStatus::Pending(
            "the measure is outside the linear-integer ranking fragment".to_string(),
        );
    };
    if msort != LogicSort::Int {
        return RankStatus::Pending("the measure is not an integer".to_string());
    }

    let mut sites = Vec::new();
    collect_sites(&d.body, &mut Vec::new(), &mut sites);

    let mut obligations = Vec::new();
    // Entry: R => m >= 0.
    obligations.push(RankObligation {
        kind: RankKind::EntryNonneg,
        ob: implication(&params, &requires, &[], nonneg(measure.clone())),
    });

    let mut edge = 0usize;
    for site in &sites {
        let self_call = site.callee == d.name;
        let callee = by_name.get(site.callee.as_str());
        if !self_call {
            let Some(decl) = callee else {
                return RankStatus::Pending(format!(
                    "call to `{}` has no termination proof",
                    site.callee
                ));
            };
            if !matches!(
                verdicts.get(&site.callee),
                Some(Status::Assumed | Status::Trivial | Status::Structural(_))
            ) {
                return RankStatus::Pending(format!(
                    "calls `{}`, which is not certified total",
                    site.callee
                ));
            }
            if decl.requires.is_empty() {
                continue;
            }
        }
        let path = match elab_path(checker, d, &params, &site.conds) {
            Ok(p) => p,
            Err(reason) => return RankStatus::Pending(reason),
        };
        if self_call {
            if site.args.len() != params.len() {
                return RankStatus::Pending("a recursive call is partially applied".to_string());
            }
            let args = match elab_args(checker, d, &params, &site.args, &params) {
                Ok(a) => a,
                Err(reason) => return RankStatus::Pending(reason),
            };
            let m_prime = check::subst(&measure, &args);
            obligations.push(RankObligation {
                kind: RankKind::EdgeNonneg(edge),
                ob: implication(&params, &requires, &path, nonneg(m_prime.clone())),
            });
            obligations.push(RankObligation {
                kind: RankKind::EdgeDecrease(edge),
                ob: implication(
                    &params,
                    &requires,
                    &path,
                    LogicExpr::lt(m_prime, measure.clone()),
                ),
            });
            edge += 1;
        } else {
            // Call-site precondition: discharge the callee's `requires` at the
            // instantiated arguments, so consuming the callee's totality is sound.
            let callee = callee.expect("checked is_none_or above");
            let goals = match instantiated_requires(checker, d, &params, site, callee) {
                Ok(goals) => goals,
                Err(reason) => return RankStatus::Pending(reason),
            };
            for goal in goals {
                obligations.push(RankObligation {
                    kind: RankKind::CallPrecondition(site.callee.clone()),
                    ob: implication(&params, &requires, &path, goal),
                });
            }
        }
    }

    // Every generated obligation is re-verified well-sorted (reusing the same
    // independent checker contracts use); a failure is a compiler bug, not a source
    // error, and is surfaced as a precise pending reason rather than a panic.
    for ro in &obligations {
        if let Err(e) = wf::check(&ro.ob) {
            return RankStatus::Pending(format!(
                "internal: generated an ill-sorted ranking obligation ({}): {e:?}",
                ro.kind.label()
            ));
        }
    }
    RankStatus::Obligations {
        edges: edge,
        obligations,
    }
}

fn instantiated_requires(
    checker: &Checker,
    owner: &Decl,
    params: &[LogicSort],
    site: &Site,
    callee: &Decl,
) -> Result<Vec<LogicExpr>, String> {
    let expected = check::logical_param_sorts(callee)
        .ok_or_else(|| format!("non-scalar parameters of `{}`", site.callee))?;
    if site.args.len() != expected.len() {
        return Err(format!("partial or defaulted call to `{}`", site.callee));
    }
    let args = elab_args(checker, owner, params, &site.args, &expected)?;
    let requires = elab_clauses(checker, callee, &expected, &callee.requires)?;
    Ok(requires
        .iter()
        .map(|req| check::subst(req, &args))
        .collect())
}

/// Every use of a constrained function must be a direct, fully supplied
/// application. A first-class escape has no statically known arguments.
pub(super) fn call_preconditions(
    checker: &Checker,
    d: &Decl,
    callees: &BTreeMap<&str, &Decl>,
) -> Result<Vec<Obligation>, String> {
    let references = |e: &S<Expr>| {
        Expr::walk(e)
            .filter(
                |node| matches!(&node.node, Expr::Var(name) if callees.contains_key(name.as_str())),
            )
            .count()
    };
    if d.params
        .iter()
        .filter_map(|p| p.default.as_ref())
        .any(|e| references(e) != 0)
    {
        return Err("a parameter default references a constrained function".into());
    }
    let uses = references(&d.body);
    if uses == 0 {
        return Ok(Vec::new());
    }
    first_order_body(&d.body)?;
    let mut sites = Vec::new();
    collect_sites(&d.body, &mut Vec::new(), &mut sites);
    sites.retain(|site| callees.contains_key(site.callee.as_str()));
    if sites.len() != uses {
        return Err("a constrained function escapes as a value".into());
    }
    let params =
        check::logical_param_sorts(d).ok_or("caller parameters are outside the scalar fragment")?;
    let requires = elab_clauses(checker, d, &params, &d.requires)?;
    let mut out = Vec::new();
    for site in sites {
        let path = elab_path(checker, d, &params, &site.conds)?;
        let callee = callees[site.callee.as_str()];
        for goal in instantiated_requires(checker, d, &params, &site, callee)? {
            let ob = implication(&params, &requires, &path, goal);
            wf::check(&ob).map_err(|e| format!("ill-sorted call precondition: {e:?}"))?;
            out.push(ob);
        }
    }
    Ok(out)
}

/// Lexical resolution already identified named local calls. Also reject
/// dynamic callees and unsupported constructs that can hide recursion.
fn first_order_body(e: &S<Expr>) -> Result<(), String> {
    for e in Expr::walk(e) {
        match &e.node {
            Expr::Sugar(_) | Expr::Handle(..) => {
                return Err("the body contains unsupported binding or control flow".into());
            }
            Expr::Lam(..) => {
                return Err(
                    "the body contains a lambda; hidden recursion is not supported".to_string(),
                )
            }
            Expr::Call(f, _) if !matches!(f.node, Expr::Var(_)) => {
                return Err(
                    "the body has an indirect call; hidden recursion is not supported".to_string(),
                );
            }
            _ => {}
        }
    }
    Ok(())
}

/// `m >= 0`.
fn nonneg(m: LogicExpr) -> LogicExpr {
    LogicExpr::ge(m, LogicExpr::int(0))
}

/// Assemble `assumptions ++ path => goal` over the parameter sorts, with no
/// uninterpreted functions (the fragment inlines logical declarations).
fn implication(
    params: &[LogicSort],
    requires: &[LogicExpr],
    path: &[LogicExpr],
    goal: LogicExpr,
) -> Obligation {
    let mut assumptions = Vec::with_capacity(requires.len() + path.len());
    assumptions.extend(requires.iter().cloned());
    assumptions.extend(path.iter().cloned());
    Obligation {
        vars: params.to_vec(),
        funcs: Vec::new(),
        assumptions,
        goal,
    }
}

/// Elaborate a list of `Bool` clauses (a function's `requires`) over `d`'s params.
fn elab_clauses(
    checker: &Checker,
    d: &Decl,
    params: &[LogicSort],
    clauses: &[S<Expr>],
) -> Result<Vec<LogicExpr>, String> {
    let mut out = Vec::with_capacity(clauses.len());
    for c in clauses {
        let (logic, sort) = checker
            .elab_expr(d, params, c)
            .map_err(|_| "a precondition is outside the ranking fragment".to_string())?;
        if sort != LogicSort::Bool {
            return Err("a precondition is not a Bool".to_string());
        }
        out.push(logic);
    }
    Ok(out)
}

/// Elaborate the `(condition, negated)` path conditions of a recursive edge.
fn elab_path(
    checker: &Checker,
    d: &Decl,
    params: &[LogicSort],
    conds: &[(S<Expr>, bool)],
) -> Result<Vec<LogicExpr>, String> {
    let mut out = Vec::with_capacity(conds.len());
    for (cond, negated) in conds {
        let (logic, sort) = checker
            .elab_expr(d, params, cond)
            .map_err(|_| "a branch condition is outside the ranking fragment".to_string())?;
        if sort != LogicSort::Bool {
            return Err("a branch condition is not a Bool".to_string());
        }
        out.push(if *negated {
            LogicExpr::not(logic)
        } else {
            logic
        });
    }
    Ok(out)
}

/// Elaborate the arguments of a call, requiring each to match the expected sort at
/// its position (the callee's parameter sort) so the substitution stays well-sorted.
fn elab_args(
    checker: &Checker,
    d: &Decl,
    params: &[LogicSort],
    args: &[S<Expr>],
    expected: &[LogicSort],
) -> Result<Vec<LogicExpr>, String> {
    let mut out = Vec::with_capacity(args.len());
    for (arg, &want) in args.iter().zip(expected) {
        let (logic, sort) = checker
            .elab_expr(d, params, arg)
            .map_err(|_| "a call argument is outside the ranking fragment".to_string())?;
        if sort != want {
            return Err("a call argument has the wrong sort for its position".to_string());
        }
        out.push(logic);
    }
    Ok(out)
}

/// One call in a function body: the callee name, the `(condition, negated)` path
/// conditions guarding it, and its arguments. Both conditions and arguments are
/// cloned so the walk owns them, independent of the source tree's lifetime.
struct Site {
    callee: String,
    conds: Vec<(S<Expr>, bool)>,
    args: Vec<S<Expr>>,
}

/// Collect every directly-named call in `e` with its guarding path conditions.
/// `if` splits the path (the condition in the then-branch, its negation in the
/// else-branch). `match` arms are walked without a path condition: a constructor
/// discriminator is not in the linear-integer fragment, and dropping it only
/// weakens the antecedent, which keeps an unprovable obligation *pending* rather
/// than falsely discharged.
fn collect_sites(e: &S<Expr>, path: &mut Vec<(S<Expr>, bool)>, out: &mut Vec<Site>) {
    let mut pending = vec![Step::Visit(e)];
    while let Some(step) = pending.pop() {
        let e = match step {
            Step::Visit(e) => e,
            Step::Assume(cond, negated) => {
                path.push((cond.clone(), negated));
                continue;
            }
            Step::Forget => {
                path.pop();
                continue;
            }
        };
        let start = pending.len();
        match &e.node {
            Expr::If(c, t, els) => pending.extend([
                Step::Visit(c),
                Step::Assume(c, false),
                Step::Visit(t),
                Step::Forget,
                Step::Assume(c, true),
                Step::Visit(els),
                Step::Forget,
            ]),
            Expr::Call(f, args) => {
                if let Expr::Var(callee) = &f.node {
                    out.push(Site {
                        callee: callee.clone(),
                        conds: path.clone(),
                        args: args.clone(),
                    });
                }
                pending.extend(args.iter().map(Step::Visit));
                pending.push(Step::Visit(f));
            }
            Expr::Match(scrut, arms) => {
                pending.push(Step::Visit(scrut));
                for arm in arms {
                    pending.extend(arm.guard.as_ref().map(Step::Visit));
                    pending.push(Step::Visit(&arm.body));
                }
            }
            Expr::Let(_, v, b) => pending.extend([Step::Visit(v), Step::Visit(b)]),
            other => other.each_child(&mut |c| pending.push(Step::Visit(c))),
        }
        pending[start..].reverse();
    }
}

// One step of the call-site walk: visit a subtree, or enter or leave the branch
// of a conditional by pushing or popping its path condition.
enum Step<'a> {
    Visit(&'a S<Expr>),
    Assume(&'a S<Expr>, bool),
    Forget,
}

/// The `dump smt` termination section: one canonical query artifact per ranking
/// obligation under a `-- name termination #i (role) --` banner, and a `pending`
/// line for a measure outside the fragment. Deterministic; no paths or timestamps.
/// Distinct from the partial-correctness obligations so the two certificate
/// families never blur.
pub(crate) fn render_smt(prog: &Program) -> String {
    let mut out = String::new();
    for f in generate(prog) {
        match &f.status {
            RankStatus::Pending(reason) => {
                out.push_str("-- ");
                out.push_str(&f.name);
                out.push_str(" termination: pending (");
                out.push_str(reason);
                out.push_str(") --\n\n");
            }
            RankStatus::Obligations { obligations, .. } => {
                for (i, ro) in obligations.iter().enumerate() {
                    out.push_str("-- ");
                    out.push_str(&f.name);
                    out.push_str(" termination #");
                    out.push_str(&i.to_string());
                    out.push_str(" (");
                    out.push_str(&ro.kind.label());
                    out.push_str(") --\n");
                    out.push_str(&SmtQuery::build(&ro.ob).render());
                    out.push('\n');
                }
            }
        }
    }
    out
}
