//! Totality checking: the acyclic trivial checker and the direct
//! structural-recursion checker.
//!
//! It consumes the resolved surface program. A claim it cannot establish is
//! reported *pending* with a precise reason, never "non-total": a restriction
//! means the checker cannot prove the claim, not that the function diverges. It is
//! a verify-time analysis: it never gates ordinary compilation, and the `total`
//! claim is erased before Core regardless of the outcome.
//!
//! `Trivial`: an acyclic function whose body stays in a total fragment and
//! every directly called function is itself certified total (a constructor and a
//! total scalar primitive count; a plain uncertified helper does not, one false
//! leaf must not certify a whole call graph). `Structural`: a single
//! self-recursive function where every recursive call consumes a strict
//! constructor subterm of one matched parameter. Mutual recursion, higher-order
//! calls, effects, mutation, division, and holes stay pending.

use super::locals::{self, ProofProgram};
use std::collections::{BTreeMap, BTreeSet};

use crate::syntax::ast::{Arm, BinOp, Expr, Pattern, Program, Total, S};
use crate::verify::ranking::{self, RankStatus};
use prism_common::scc::tarjan_scc;

/// The totality verdict for one claimed function.
pub(crate) enum Status {
    /// Checked total: acyclic, total fragment, certified callees.
    Trivial,
    /// Checked total by structural recursion on the named parameter.
    Structural(String),
    /// Trusted source assumption (`assume total fn`).
    Assumed,
    /// A `decreases` measure produced well-formed ranking obligations. Solver-free,
    /// so this dump makes no proof claim: it reports how many obligations over how
    /// many recursive edges await discharge by an SMT solver (`prism verify`). Kept
    /// distinct from the checked and trusted verdicts.
    Ranking { edges: usize, obligations: usize },
    /// Well-formed but unproven, with a precise reason.
    Pending(String),
}

pub(crate) struct FnTotality {
    pub(crate) name: String,
    pub(crate) status: Status,
}

impl Status {
    /// The honest one-line badge for `dump totality` and `:info`. Every
    /// successful-looking status stays distinct; nothing collapses to "verified".
    pub(crate) fn badge(&self) -> String {
        match self {
            Self::Trivial => "checked (acyclic)".to_string(),
            Self::Structural(param) => format!("checked (structural on {param})"),
            Self::Assumed => "trusted (source assumption)".to_string(),
            Self::Ranking { edges, obligations } => format!(
                "ranking: {obligations} obligation(s) over {edges} recursive edge(s); \
                 discharge with prism verify"
            ),
            Self::Pending(reason) => format!("pending: {reason}"),
        }
    }
}

/// The `dump totality` rendering: one line per claimed function, honest badge.
pub(crate) fn render(prog: &Program) -> String {
    let results = check(prog);
    if results.is_empty() {
        return "no totality claims\n".to_string();
    }
    let mut out = String::new();
    for f in &results {
        out.push_str("  ");
        out.push_str(&f.name);
        out.push_str(": ");
        out.push_str(&f.status.badge());
        out.push('\n');
    }
    out
}

/// Check every `total`/`assume total` function in `prog`, in callee-first order.
pub(crate) fn check(prog: &Program) -> Vec<FnTotality> {
    if !prog.fns.iter().any(|d| d.total != Total::No) {
        return Vec::new();
    }
    let proof = locals::resolve(prog);
    let mut verdicts = static_verdicts(&proof);
    for result in ranking::generate_with(&proof, &verdicts) {
        verdicts.insert(result.name, ranking_status(result.status));
    }
    prog.fns
        .iter()
        .zip(&proof.program.fns)
        .filter_map(|(d, resolved)| {
            let mut status = verdicts.remove(&d.name)?;
            if let Status::Structural(name) = &mut status {
                if let Some(index) = resolved.params.iter().position(|p| &p.name == name) {
                    name.clone_from(&d.params[index].name);
                }
            }
            Some(FnTotality {
                name: d.name.clone(),
                status,
            })
        })
        .collect()
}

// Only solver-independent proofs and explicit assumptions can justify a
// call from a ranking proof. Generated obligations alone certify nothing.
pub(super) fn static_verdicts(proof: &ProofProgram) -> BTreeMap<String, Status> {
    let prog = &proof.program;
    let ctx = Ctx::new(prog);
    let sccs = tarjan_scc(&ctx.adj);
    // Certified-total function indices, filled callee-first so a caller sees its
    // callees' verdicts. A constructor is total by construction and lives outside
    // this set (handled in the body walk).
    let mut certified: BTreeSet<usize> = BTreeSet::new();
    let mut verdicts = BTreeMap::new();

    for scc in &sccs {
        let mutual = scc.len() > 1;
        for &i in scc {
            let d = &prog.fns[i];
            let claim = d.total;
            if claim == Total::No {
                continue;
            }
            if claim == Total::Assume {
                certified.insert(i);
                verdicts.insert(d.name.clone(), Status::Assumed);
                continue;
            }
            let self_rec = ctx.adj[i].contains(&i);
            let status = if mutual {
                // Mutual recursion needs one SCC-wide measure; a per-member ranking
                // would be unsound, so it stays pending even with a `decreases`.
                Status::Pending("mutual recursion is not supported yet".into())
            } else if d.decreases.is_some() {
                continue;
            } else if let Some(reason) = proof.indirect_call(i) {
                Status::Pending(reason)
            } else if self_rec {
                ctx.structural(prog, i, &certified)
            } else {
                ctx.trivial(prog, i, &certified)
            };
            if matches!(status, Status::Trivial | Status::Structural(_)) {
                certified.insert(i);
            }
            verdicts.insert(d.name.clone(), status);
        }
    }

    verdicts
}

fn ranking_status(status: RankStatus) -> Status {
    match status {
        RankStatus::Obligations { edges, obligations } => Status::Ranking {
            edges,
            obligations: obligations.len(),
        },
        RankStatus::Pending(reason) => Status::Pending(reason),
    }
}

struct Ctx<'a> {
    ctors: BTreeSet<&'a str>,
    effect_ops: BTreeSet<&'a str>,
    fn_index: BTreeMap<&'a str, usize>,
    // Call graph over top-level functions, successors in increasing index order.
    adj: Vec<Vec<usize>>,
}

impl<'a> Ctx<'a> {
    fn new(prog: &'a Program) -> Self {
        let ctors = prog
            .types
            .iter()
            .flat_map(|t| t.ctors.iter().map(|c| c.name.as_str()))
            .collect();
        let effect_ops = prog
            .effects
            .iter()
            .flat_map(|e| e.ops.iter().map(|o| o.name.as_str()))
            .collect();
        let fn_index: BTreeMap<&str, usize> = prog
            .fns
            .iter()
            .enumerate()
            .map(|(i, d)| (d.name.as_str(), i))
            .collect();
        let mut adj = vec![Vec::new(); prog.fns.len()];
        for (i, d) in prog.fns.iter().enumerate() {
            let mut names = BTreeSet::new();
            collect_fn_calls(&d.body, &fn_index, &mut names);
            adj[i] = names
                .iter()
                .filter_map(|n| fn_index.get(n.as_str()).copied())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
        }
        Self {
            ctors,
            effect_ops,
            fn_index,
            adj,
        }
    }

    /// Acyclic function, total-fragment body, every called function certified.
    fn trivial(&self, prog: &Program, i: usize, certified: &BTreeSet<usize>) -> Status {
        let d = &prog.fns[i];
        let mut callees = BTreeSet::new();
        if let Err(reason) = self.body_ok(&d.body, &mut callees) {
            return Status::Pending(reason);
        }
        for callee in &callees {
            let idx = self.fn_index[callee.as_str()];
            if !certified.contains(&idx) {
                return Status::Pending(format!("calls `{callee}`, which is not certified total"));
            }
        }
        Status::Trivial
    }

    /// Single self-recursive function; every recursive call must pass a strict
    /// subterm of one matched parameter in that parameter's position.
    fn structural(&self, prog: &Program, i: usize, certified: &BTreeSet<usize>) -> Status {
        let d = &prog.fns[i];
        // Non-recursive callees must still be certified total (the recursive call
        // to self is allowed within the SCC).
        let mut callees = BTreeSet::new();
        if let Err(reason) = self.body_ok(&d.body, &mut callees) {
            return Status::Pending(reason);
        }
        for callee in &callees {
            if callee == &d.name {
                continue;
            }
            let idx = self.fn_index[callee.as_str()];
            if !certified.contains(&idx) {
                return Status::Pending(format!("calls `{callee}`, which is not certified total"));
            }
        }
        // Try each parameter position as the structural argument.
        for (p, param) in d.params.iter().enumerate() {
            let mut ok = true;
            let mut saw_recursive = false;
            let subterms = BTreeSet::new();
            check_descent(
                &d.body,
                &d.name,
                p,
                &param.name,
                &subterms,
                &mut ok,
                &mut saw_recursive,
            );
            if ok && saw_recursive {
                return Status::Structural(param.name.clone());
            }
        }
        Status::Pending(
            "a recursive call does not consume a strict subterm of any matched parameter".into(),
        )
    }

    /// Walk a body for the total fragment, collecting the top-level functions it
    /// calls. Returns the first unsupported construct as a pending reason.
    fn body_ok(&self, e: &S<Expr>, callees: &mut BTreeSet<String>) -> Result<(), String> {
        let mut root = Some(e);
        let mut pending = Vec::new();
        while let Some(e) = root.take().or_else(|| pending.pop()) {
            let start = pending.len();
            match &e.node {
                Expr::Int(_)
                | Expr::Bool(_)
                | Expr::Unit
                | Expr::Var(_)
                | Expr::Float(_)
                | Expr::Char(_)
                | Expr::Str(_) => {}
                Expr::Bin(op, l, r) => {
                    total_binop(*op)?;
                    pending.extend([&**l, &**r]);
                }
                Expr::If(c, t, e2) => pending.extend([&**c, &**t, &**e2]),
                Expr::Let(_, v, b) => pending.extend([&**v, &**b]),
                Expr::Match(scrut, arms) => {
                    pending.push(scrut);
                    for arm in arms {
                        // A guard runs before its arm is selected, so it is part of the
                        // body: an unsupported construct or an uncertified call inside a
                        // guard is exactly as fatal to the claim as one in the arm.
                        pending.extend(&arm.guard);
                        pending.push(&arm.body);
                    }
                }
                Expr::Tuple(xs) | Expr::List(xs) | Expr::UnboxedTuple(xs) => pending.extend(xs),
                Expr::RecordCreate(_, fs) | Expr::UnboxedRecord(fs) => {
                    pending.extend(fs.iter().map(|(_, x)| x));
                }
                Expr::Neg(x)
                | Expr::FieldAccess(x, _)
                | Expr::UnboxedField(x, _)
                | Expr::Inst(x, _)
                | Expr::Ann(x, _) => pending.push(x),
                Expr::Call(f, args) => {
                    let Expr::Var(name) = &f.node else {
                        return Err("performs a higher-order or indirect call".into());
                    };
                    if self.effect_ops.contains(name.as_str()) {
                        return Err(format!("performs the effect operation `{name}`"));
                    }
                    if self.fn_index.contains_key(name.as_str()) {
                        callees.insert(name.clone());
                    } else if !self.ctors.contains(name.as_str()) {
                        return Err(format!("calls `{name}`, which has no known totality"));
                    }
                    pending.extend(args);
                }
                Expr::Lam(..) => return Err("contains a lambda".into()),
                Expr::Handle(..) => return Err("installs an effect handler".into()),
                Expr::Mask(..) => return Err("masks an effect".into()),
                Expr::Hole(_) => return Err("contains a typed hole".into()),
                Expr::Index(..) | Expr::IndexSet(..) => {
                    return Err("performs a partial index".into());
                }
                Expr::Pipe(..) => {
                    return Err("uses a pipeline (unsupported in the first fragment)".into());
                }
                Expr::RecordUpdate(..) | Expr::RecordUpdatePath(..) => {
                    return Err(
                        "performs a functional update (unsupported in the first fragment)".into(),
                    );
                }
                Expr::Sugar(_) | Expr::Marker(_) => {
                    return Err("uses mutable state or unlowered sugar".into());
                }
            }
            pending[start..].reverse();
        }
        Ok(())
    }
}

/// Collect the names of top-level functions called anywhere in `e` (constructors
/// and effect ops are not functions and are skipped). Used to build the call
/// graph; eligibility is a separate, stricter walk.
fn collect_fn_calls(e: &S<Expr>, fns: &BTreeMap<&str, usize>, out: &mut BTreeSet<String>) {
    for e in Expr::walk(e) {
        if let Expr::Var(name) = &e.node {
            if fns.contains_key(name.as_str()) {
                out.insert(name.clone());
            }
        }
    }
}

/// The arithmetic/logic operators that always terminate without a fault. Division
/// and remainder are partial (fault on a zero divisor) and exponentiation is left
/// for review, so they stay pending in the first fragment.
fn total_binop(op: BinOp) -> Result<(), String> {
    match op {
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Eq
        | BinOp::Ne
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge
        | BinOp::And
        | BinOp::Or => Ok(()),
        BinOp::Div | BinOp::Rem => {
            Err("uses `/` or `%`, a partial primitive (needs a definedness proof)".into())
        }
        BinOp::Pow => Err("uses `^`, whose totality is not yet established".into()),
    }
}

/// Structural-descent check for parameter `p` (name `param`) of self-recursive
/// `name`. `subterms` are binders known to be strict subterms of `param` in the
/// current scope. Clears `ok` if any recursive call fails to pass a subterm in
/// position `p`; sets `saw_recursive` if a recursive call was seen at all.
fn check_descent(
    e: &S<Expr>,
    name: &str,
    p: usize,
    param: &str,
    subterms: &BTreeSet<String>,
    ok: &mut bool,
    saw_recursive: &mut bool,
) {
    // The strict-subterm facts of every match arm the walk is inside, innermost
    // last; outside any arm the caller's facts apply.
    let mut scopes: Vec<BTreeSet<String>> = Vec::new();
    let mut pending = vec![Descent::Expr(e)];
    while let Some(task) = pending.pop() {
        let subterms = scopes.last().unwrap_or(subterms);
        let e = match task {
            Descent::Expr(e) => e,
            Descent::Arm(arm, on_param) => {
                let mut inner = subterms.clone();
                if on_param {
                    add_pattern_subterms(&arm.pat, &mut inner);
                }
                scopes.push(inner);
                // The guard is evaluated in the arm's pattern scope, so it descends
                // under the same strict-subterm facts as the arm body. It is part of
                // the same analysis: a recursive call in a guard that consumes a
                // subterm is fine, one that does not breaks the claim, exactly as in
                // the body. Skipping it would certify a function that loops in a guard.
                pending.push(Descent::Leave);
                pending.push(Descent::Expr(&arm.body));
                pending.extend(arm.guard.as_ref().map(Descent::Expr));
                continue;
            }
            Descent::Leave => {
                scopes.pop();
                continue;
            }
        };
        match &e.node {
            Expr::Call(f, args) => {
                if let Expr::Var(callee) = &f.node {
                    if callee == name {
                        *saw_recursive = true;
                        match args.get(p).map(|a| &a.node) {
                            Some(Expr::Var(arg)) if subterms.contains(arg) => {}
                            _ => *ok = false,
                        }
                    }
                }
                pending.push(Descent::Expr(f));
                pending.extend(args.iter().map(Descent::Expr));
            }
            Expr::Match(scrut, arms) => {
                // Matching the parameter (or a known subterm of it) binds the matched
                // constructor's fields as strict subterms within each arm.
                let on_param =
                    matches!(&scrut.node, Expr::Var(v) if v == param || subterms.contains(v));
                pending.extend(arms.iter().map(|arm| Descent::Arm(arm, on_param)));
                pending.push(Descent::Expr(scrut));
            }
            other => other.each_child(&mut |c| pending.push(Descent::Expr(c))),
        }
    }
}

// One step of the descent walk. The walk only ever clears `ok` and sets
// `saw_recursive`, so the order siblings are visited in is not observable.
enum Descent<'a> {
    Expr(&'a S<Expr>),
    Arm(&'a Arm, bool),
    Leave,
}

/// Add the binders introduced *inside* a constructor/tuple/record pattern as
/// strict subterms. A bare `Var` pattern binds the whole scrutinee, not a strict
/// subterm, so it is deliberately not added.
fn add_pattern_subterms(pat: &S<Pattern>, out: &mut BTreeSet<String>) {
    // A name is a strict subterm of the scrutinee only if it is one under
    // every alternative: `Cons(x, xs) | y` binds `xs` under a constructor in
    // one alternative and not at all in the other, so trusting it would
    // certify a non-descending recursion. Intersecting keeps that sound, and
    // nested alternations intersect as one flat list of alternatives.
    let mut common: Option<BTreeSet<String>> = None;
    let mut root = Some(pat);
    let mut pending = Vec::new();
    while let Some(pat) = root.take().or_else(|| pending.pop()) {
        let mut here = BTreeSet::new();
        match &pat.node {
            Pattern::Ctor(_, fields) | Pattern::Tuple(fields) => {
                for f in fields {
                    add_binders(f, &mut here);
                }
            }
            Pattern::Record(_, fields, _) => {
                for (_, f) in fields {
                    add_binders(f, &mut here);
                }
            }
            Pattern::Or(alts) if !alts.is_empty() => {
                pending.extend(alts);
                continue;
            }
            _ => {}
        }
        common = Some(match common {
            None => here,
            Some(prev) => prev.intersection(&here).cloned().collect(),
        });
    }
    out.extend(common.unwrap_or_default());
}

/// Every `Var` binder anywhere within `pat` (already known to sit under a
/// constructor), so nested destructuring still yields strict subterms. Under a
/// constructor every alternative's binders are strict subterms too.
fn add_binders(pat: &S<Pattern>, out: &mut BTreeSet<String>) {
    for pat in Pattern::walk(pat) {
        if let Pattern::Var(v) = &pat.node {
            out.insert(v.clone());
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::dump;
    use crate::DumpPhase;

    // A recursive call certifies structural only when it consumes a strict subterm
    // of a matched parameter. A binder that reuses a tracked subterm's name but
    // rebinds it to the whole parameter must not be trusted as a subterm: the
    // recursion does not shrink and the function does not terminate.
    #[test]
    fn shadowed_match_binder_is_not_structural() {
        // `S(m)` binds `m` as a strict subterm of `n`; the inner match rebinds `m`
        // to `n` itself (the field of `S(n)`), so `loops(m)` recurs on the whole
        // parameter.
        let src = include_str!("../../tests/fixtures/programs/unformatted/totality/shadowed_match_binder_is_not_structural.pr");
        let out = dump(DumpPhase::Totality, src).expect("dump totality");
        assert!(
            out.contains("loops: pending:"),
            "a shadowed subterm must not certify structural:\n{out}"
        );
        assert!(
            !out.contains("loops: checked"),
            "non-terminating recursion must never be checked total:\n{out}"
        );
    }

    // The same hazard through a `let` binder: `let m = n` shadows the subterm `m`
    // and rebinds it to the whole parameter.
    #[test]
    fn a_local_function_value_cannot_borrow_a_globals_proof() {
        let src = r"total fn helper(n: Int): Int = n
fn spin(n: Int): Int = spin(n)
total fn bad(n: Int): Int =
  let helper = spin
  helper(n)
";
        let out = dump(DumpPhase::Totality, src).expect("dump totality");
        assert!(
            out.contains("bad: pending:") && out.contains("local `helper`"),
            "{out}"
        );
    }

    #[test]
    fn shadowed_parameter_is_not_a_descent_root() {
        let src = r"type Nat = Z | S(Nat)

total fn loops(n: Nat): Int =
  let n = S(n)
  match n of
    Z => 0
    S(m) => loops(m)
";
        let out = dump(DumpPhase::Totality, src).expect("dump totality");
        assert!(out.contains("loops: pending:"), "{out}");
    }

    #[test]
    fn shadowed_let_binder_is_not_structural() {
        let src = r"type Nat = Z | S(Nat)

total fn loops(n: Nat): Int =
  match n of
    Z => 0
    S(m) =>
      let m = n
      loops(m)
";
        let out = dump(DumpPhase::Totality, src).expect("dump totality");
        assert!(
            out.contains("loops: pending:"),
            "a shadowing let must not certify structural:\n{out}"
        );
        assert!(
            !out.contains("loops: checked"),
            "non-terminating recursion must never be checked total:\n{out}"
        );
    }

    // A match-arm guard runs before its arm is selected, so a recursive call there
    // decides termination just as one in the body does. A call on the whole
    // parameter from a guard diverges and must not be certified, even when every
    // arm body recurs on a strict subterm.
    #[test]
    fn non_descending_call_in_a_guard_is_not_structural() {
        let src = r"type Nat = Z | S(Nat)

total fn loops(n: Nat): Int =
  match n of
    Z => 0
    S(m) if loops(n) > 0 => 1
    S(m) => 1 + loops(m)
";
        let out = dump(DumpPhase::Totality, src).expect("dump totality");
        assert!(
            out.contains("loops: pending:"),
            "a non-descending recursive call in a guard must not certify:\n{out}"
        );
        assert!(
            !out.contains("loops: checked"),
            "non-terminating recursion must never be checked total:\n{out}"
        );
    }

    // The eligibility walk covers guards too: a call into an uncertified function
    // from a guard is as disqualifying as one from an arm body.
    #[test]
    fn uncertified_call_in_a_guard_is_not_trivial() {
        let src = r"fn helper(x: Int): Int = x + 1

total fn pick(n: Int): Int =
  match n of
    k if helper(k) > 0 => 1
    _ => 0
";
        let out = dump(DumpPhase::Totality, src).expect("dump totality");
        assert!(
            out.contains("pick: pending:") && out.contains("helper"),
            "an uncertified call in a guard must not certify:\n{out}"
        );
    }

    // Guards are ordinary expressions, so a guard whose recursive call consumes a
    // strict subterm still certifies: the fix folds guards into the same analysis
    // rather than rejecting them.
    #[test]
    fn descending_call_in_a_guard_still_certifies() {
        let src = r"type Nat = Z | S(Nat)

total fn depth(n: Nat): Int =
  match n of
    Z => 0
    S(m) if depth(m) > 0 => 1
    S(m) => 1 + depth(m)
";
        let out = dump(DumpPhase::Totality, src).expect("dump totality");
        assert!(
            out.contains("depth: checked (structural on n)"),
            "a descending guard call must still certify:\n{out}"
        );
    }

    // A genuine structural recursion (no shadowing) still certifies total, so the
    // shadowing guard did not over-restrict the checker.
    #[test]
    fn genuine_structural_recursion_still_certifies() {
        let src = r"type Nat = Z | S(Nat)

total fn depth(n: Nat): Int =
  match n of
    Z => 0
    S(m) => 1 + depth(m)
";
        let out = dump(DumpPhase::Totality, src).expect("dump totality");
        assert!(
            out.contains("depth: checked (structural on n)"),
            "structural recursion must still certify:\n{out}"
        );
    }
}
