//! Surface lints: unused local bindings, shadowed names, and deprecated uses.
//!
//! A read-only scope walk over the resolved surface program, run regardless of
//! whether name canonicalization fired (it only does for multi-module builds).
//! It warns when a local binding is never used, or shadows one already in scope,
//! and when a use references a definition carrying the surface `deprecated "..."`
//! annotation.
//!
//! Two filters keep the output signal: a binding whose name starts with `_` is
//! exempt (the conventional "intentionally unused" marker), and only bindings and
//! uses in the user's own source are reported. The prelude is prepended, so its
//! spans fall before `user_start` and its many internal bindings never surface as
//! noise. Handler-arm binders (the continuation and op parameters, frequently
//! and legitimately unused) are walked for their uses but not themselves linted.

use prism_common::worklist::{Descend, Stack, Stk};
use std::collections::BTreeMap;

use marginalia::Span;

use crate::error::ErrKind;
use crate::syntax::ast::{
    CatchArm, Decl, Expr, HandlerArm, Param, Pattern, PreludeCapture, Program, Qualifier, Sugar,
    SugarArm, Surface, S,
};
use crate::tc::{Warning, WarningOrigin};

struct Local {
    name: String,
    span: Span,
    uses: u32,
}

struct Lints {
    warn_shadowing: bool,
    scope: Vec<Local>,
    warnings: Vec<Warning>,
    user_start: usize,
    // Surface `deprecated "..."` suggestions, keyed by definition name. A use of
    // one of these names in the user's source warns with the author's suggestion.
    deprecated: BTreeMap<String, String>,
}

/// Collect unused-binding and shadowed-name warnings for the user's own source.
///
/// `user_start` is the byte offset where user code begins (past any prepended
/// prelude); bindings before it are the prelude's and are not reported.
#[must_use]
pub fn lint_bindings(prog: &Program, user_start: usize) -> Vec<Warning> {
    lint_bindings_with_shadowing(prog, user_start, true)
}

pub(crate) fn lint_bindings_with_shadowing(
    prog: &Program,
    user_start: usize,
    warn_shadowing: bool,
) -> Vec<Warning> {
    let mut l = Lints {
        warn_shadowing,
        scope: Vec::new(),
        warnings: Vec::new(),
        user_start,
        deprecated: prog.deprecated.clone(),
    };
    if warn_shadowing {
        for binding in prog.bindings.get("").into_iter().flatten() {
            if let Some(global) = &binding.shadowed_global {
                if binding.span.start >= user_start {
                    l.warnings.push(Warning {
                        span: binding.span,
                        msg: format!("`{}` shadows global `{global}`", binding.name),
                        origin: WarningOrigin::Surface,
                    });
                }
            }
        }
    }
    for d in &prog.fns {
        if d.span.start >= user_start {
            l.decl(d);
        }
    }
    for inst in &prog.instances {
        for m in &inst.methods {
            if m.span.start >= user_start {
                l.decl(m);
            }
        }
    }
    l.warnings
}

/// The diagnostic for one prelude capture: the definition that took the name,
/// and the library binding the prelude had opened under it.
///
/// Both origins are named. The span is the user's own definition; the canonical
/// symbol carries the module that exported the captured name, so the reader can
/// see which library binding stopped being reachable unqualified.
#[must_use]
pub fn prelude_capture(name: &str, capture: &PreludeCapture) -> ErrKind {
    ErrKind::PreludeCapture {
        name: name.to_string(),
        opened: capture.opened.clone(),
    }
}

/// One finding per top-level definition whose name the prelude had already
/// opened into scope, in name order.
///
/// The resolver records the captures ([`crate::syntax::ast::Program`]); this
/// renders them. The caller decides severity, so the same finding can be a
/// warning or a hard error without the two wording themselves differently.
#[must_use]
pub fn lint_prelude_captures(prog: &Program) -> Vec<Warning> {
    prog.prelude_captures
        .iter()
        .map(|(name, capture)| Warning {
            span: capture.span,
            msg: prelude_capture(name, capture).to_string(),
            origin: WarningOrigin::Surface,
        })
        .collect()
}

impl Lints {
    const fn in_user(&self, span: Span) -> bool {
        span.start >= self.user_start
    }

    // Bind `name` at `span`. With `check_shadow`, warn first if it shadows an
    // enclosing binding (sibling scopes are already popped, so an in-scope match
    // is a true shadow). A rebind whose RHS consumes the shadowed binding
    // (`let s = f(s)`) passes `check_shadow = false`, since that is intentional.
    fn bind(&mut self, name: &str, span: Span, check_shadow: bool) {
        if self.warn_shadowing
            && check_shadow
            && !name.starts_with('_')
            && self.in_user(span)
            && self.scope.iter().any(|b| b.name == name)
        {
            self.warnings.push(Warning {
                span,
                msg: format!("`{name}` shadows an existing binding"),
                origin: WarningOrigin::Surface,
            });
        }
        self.scope.push(Local {
            name: name.to_string(),
            span,
            uses: 0,
        });
    }

    fn use_name(&mut self, name: &str) {
        if let Some(b) = self.scope.iter_mut().rev().find(|b| b.name == name) {
            b.uses += 1;
        }
    }

    // Warn when `name` names a definition carrying the surface `deprecated "..."`
    // annotation. A local binding shadows the deprecation (it is a different
    // definition), so only free names are checked.
    fn dep_name(&mut self, name: &str, span: Span) {
        if !self.in_user(span) || self.scope.iter().any(|b| b.name == name) {
            return;
        }
        if let Some(msg) = self.deprecated.get(name) {
            let msg = format!("`{name}` is deprecated: {msg}");
            self.warnings.push(Warning {
                span,
                msg,
                origin: WarningOrigin::Surface,
            });
        }
    }

    // Use count of the innermost binding of `name`, or 0 if none is in scope.
    // Compared across a RHS walk to tell a rebind from a fresh shadow.
    fn uses_of(&self, name: &str) -> u32 {
        self.scope
            .iter()
            .rev()
            .find(|b| b.name == name)
            .map_or(0, |b| b.uses)
    }

    // Pop bindings back to `base`, warning on any unused user binding.
    fn pop_to(&mut self, base: usize) {
        for b in self.scope.drain(base..) {
            if b.uses == 0 && !b.name.starts_with('_') && self.user_start <= b.span.start {
                self.warnings.push(Warning {
                    span: b.span,
                    msg: format!("unused binding `{}`", b.name),
                    origin: WarningOrigin::Surface,
                });
            }
        }
    }

    fn decl(&mut self, d: &Decl) {
        let base = self.scope.len();
        for p in &d.params {
            self.param(p, d.span);
        }
        // `where` bindings are let*-style: each RHS sees the ones before it.
        for (name, rhs) in &d.wheres {
            self.rebindable(name, d.span, rhs);
        }
        self.expr(&d.body);
        self.pop_to(base);
    }

    // Bind `name` for a `let`/`var`/`where` after walking its RHS, treating it as
    // a rebind (no shadow warning) when the RHS used the binding it shadows.
    fn rebindable(&mut self, name: &str, span: Span, rhs: &S<Expr>) {
        Stack::new()
            .enter(|stk| self.rebindable_step(stk, name, span, rhs))
            .finish();
    }
    async fn rebindable_step(&mut self, stk: &mut Stk, name: &str, span: Span, rhs: &S<Expr>) {
        let before = self.uses_of(name);
        stk.descend(|stk| self.expr_step(stk, rhs)).await;
        let rebind = self.uses_of(name) > before;
        self.bind(name, span, !rebind);
    }

    // A parameter written as a pattern binds the pattern's names. Its own name is
    // the compiler's, synthesized from its position, and no source text can read
    // it, so linting it as unused would report a binding the author never wrote.
    fn param(&mut self, p: &Param, span: Span) {
        match &p.pat {
            Some(pat) => self.pat(pat),
            None => self.bind(&p.name, span, true),
        }
    }

    fn pat(&mut self, p: &S<Pattern>) {
        Stack::new().enter(|stk| self.pat_step(stk, p)).finish();
    }
    async fn pat_step(&mut self, stk: &mut Stk, p: &S<Pattern>) {
        match &p.node {
            Pattern::Var(x) => self.bind(x, p.span, true),
            Pattern::Ctor(_, ps) | Pattern::Tuple(ps) => {
                for q in ps {
                    stk.descend(|stk| self.pat_step(stk, q)).await;
                }
            }
            Pattern::Record(_, fs, _) => {
                for (_, q) in fs {
                    stk.descend(|stk| self.pat_step(stk, q)).await;
                }
            }
            // Alternatives bind the same names; binding them once (from the
            // first) keeps the unused/shadowed lints seeing one binder per name.
            Pattern::Or(alts) => {
                if let Some(first) = alts.first() {
                    stk.descend(|stk| self.pat_step(stk, first)).await;
                }
            }
            Pattern::Wild
            | Pattern::Int(_)
            | Pattern::Float(_)
            | Pattern::Char(_)
            | Pattern::Bool(_) => {}
        }
    }

    // A handler arm's body, walked for uses; its binders are not linted.
    async fn arm_body_step(&mut self, stk: &mut Stk, a: &HandlerArm) {
        let body = match a {
            HandlerArm::Return(_, b)
            | HandlerArm::Op(_, _, _, b)
            | HandlerArm::Finally(b)
            | HandlerArm::Sugar(
                SugarArm::Once(_, _, b) | SugarArm::Never(_, _, b) | SugarArm::Val(_, b),
            ) => b,
        };
        stk.descend(|stk| self.expr_step(stk, body)).await;
    }

    async fn catch_arm_step(&mut self, stk: &mut Stk, a: &CatchArm) {
        let base = self.scope.len();
        for b in &a.binders {
            self.bind(b, a.span, true);
        }
        stk.descend(|stk| self.expr_step(stk, &a.body)).await;
        self.pop_to(base);
    }

    async fn quals_step(&mut self, stk: &mut Stk, quals: &[Qualifier]) {
        for q in quals {
            match q {
                Qualifier::Guard(g) => stk.descend(|stk| self.expr_step(stk, g)).await,
                Qualifier::Bind(y, e) => {
                    stk.descend(|stk| self.expr_step(stk, e)).await;
                    self.bind(y, e.span, true);
                }
            }
        }
    }

    async fn sugar_step(&mut self, stk: &mut Stk, s: &Sugar<Surface>, span: Span) {
        match s {
            Sugar::VarDecl(x, init, rest) => {
                let base = self.scope.len();
                stk.descend(|stk| self.rebindable_step(stk, x, span, init))
                    .await;
                stk.descend(|stk| self.expr_step(stk, rest)).await;
                self.pop_to(base);
            }
            // Assigning a var counts as using it (a write-only var is not flagged).
            Sugar::Assign(x, v) => {
                self.use_name(x);
                stk.descend(|stk| self.expr_step(stk, v)).await;
            }
            Sugar::IndexAssign(recv, key, v) => {
                stk.descend(|stk| self.expr_step(stk, recv)).await;
                stk.descend(|stk| self.expr_step(stk, key)).await;
                stk.descend(|stk| self.expr_step(stk, v)).await;
            }
            Sugar::ReadPath(b, steps) => {
                stk.descend(|stk| self.expr_step(stk, b)).await;
                for s in steps {
                    if let Some(e) = s.sub_expr() {
                        stk.descend(|stk| self.expr_step(stk, e)).await;
                    }
                }
            }
            Sugar::Throw(_, args) => {
                for a in args {
                    stk.descend(|stk| self.expr_step(stk, a)).await;
                }
            }
            Sugar::TryCatch(body, arms) => {
                stk.descend(|stk| self.expr_step(stk, body)).await;
                for a in arms {
                    stk.descend(|stk| self.catch_arm_step(stk, a)).await;
                }
            }
            Sugar::For(x, src, quals, body) => {
                stk.descend(|stk| self.expr_step(stk, src)).await;
                let base = self.scope.len();
                self.bind(x, span, true);
                stk.descend(|stk| self.quals_step(stk, quals)).await;
                stk.descend(|stk| self.expr_step(stk, body)).await;
                self.pop_to(base);
            }
            Sugar::Comp(head, x, src, quals) => {
                stk.descend(|stk| self.expr_step(stk, src)).await;
                let base = self.scope.len();
                self.bind(x, span, true);
                stk.descend(|stk| self.quals_step(stk, quals)).await;
                stk.descend(|stk| self.expr_step(stk, head)).await;
                self.pop_to(base);
            }
            Sugar::NamedHandle(name, body, arms) => {
                let base = self.scope.len();
                self.bind(name, span, true);
                stk.descend(|stk| self.expr_step(stk, body)).await;
                self.pop_to(base);
                for a in arms {
                    stk.descend(|stk| self.arm_body_step(stk, a)).await;
                }
            }
            Sugar::Default(a, b)
            | Sugar::Transact(a, b)
            | Sugar::Compose(_, a, b)
            | Sugar::Cons(a, b)
            | Sugar::PathJoin(a, b) => {
                stk.descend(|stk| self.expr_step(stk, a)).await;
                stk.descend(|stk| self.expr_step(stk, b)).await;
            }
            Sugar::Probe(_, body) => stk.descend(|stk| self.expr_step(stk, body)).await,
            Sugar::OptChain(e, _) | Sugar::Return(e) => {
                stk.descend(|stk| self.expr_step(stk, e)).await;
            }
            Sugar::Range(pre, hi) => {
                for x in pre {
                    stk.descend(|stk| self.expr_step(stk, x)).await;
                }
                stk.descend(|stk| self.expr_step(stk, hi)).await;
            }
            Sugar::While(cond, body) => {
                if let Some(c) = cond {
                    stk.descend(|stk| self.expr_step(stk, c)).await;
                }
                stk.descend(|stk| self.expr_step(stk, body)).await;
            }
            // A quotation is already a string literal by the time lints run, and
            // the string is what counts as the use of its target: the splice
            // happens against the unit's own text, before resolution.
            Sugar::Break | Sugar::Continue | Sugar::Reflect(..) => {}
        }
    }

    fn expr(&mut self, e: &S<Expr>) {
        Stack::new().enter(|stk| self.expr_step(stk, e)).finish();
    }
    async fn expr_step(&mut self, stk: &mut Stk, e: &S<Expr>) {
        match &e.node {
            Expr::Var(x) => {
                self.use_name(x);
                self.dep_name(x, e.span);
            }
            Expr::Sugar(s) => stk.descend(|stk| self.sugar_step(stk, s, e.span)).await,
            Expr::Let(x, v, b) => {
                let base = self.scope.len();
                stk.descend(|stk| self.rebindable_step(stk, x, e.span, v))
                    .await;
                stk.descend(|stk| self.expr_step(stk, b)).await;
                self.pop_to(base);
            }
            Expr::Lam(ps, b) => {
                let base = self.scope.len();
                for p in ps {
                    self.param(p, e.span);
                }
                stk.descend(|stk| self.expr_step(stk, b)).await;
                self.pop_to(base);
            }
            Expr::Match(scrut, arms) => {
                stk.descend(|stk| self.expr_step(stk, scrut)).await;
                for a in arms {
                    let base = self.scope.len();
                    stk.descend(|stk| self.pat_step(stk, &a.pat)).await;
                    if let Some(g) = &a.guard {
                        stk.descend(|stk| self.expr_step(stk, g)).await;
                    }
                    stk.descend(|stk| self.expr_step(stk, &a.body)).await;
                    self.pop_to(base);
                }
            }
            Expr::Bin(_, a, b) | Expr::Pipe(a, b) => {
                stk.descend(|stk| self.expr_step(stk, a)).await;
                stk.descend(|stk| self.expr_step(stk, b)).await;
            }
            Expr::If(c, t, f) => {
                stk.descend(|stk| self.expr_step(stk, c)).await;
                stk.descend(|stk| self.expr_step(stk, t)).await;
                stk.descend(|stk| self.expr_step(stk, f)).await;
            }
            Expr::Call(f, args) => {
                stk.descend(|stk| self.expr_step(stk, f)).await;
                for a in args {
                    stk.descend(|stk| self.expr_step(stk, a)).await;
                }
            }
            Expr::List(es) | Expr::Tuple(es) | Expr::UnboxedTuple(es) => {
                for x in es {
                    stk.descend(|stk| self.expr_step(stk, x)).await;
                }
            }
            Expr::FieldAccess(b, _)
            | Expr::UnboxedField(b, _)
            | Expr::Inst(b, _)
            | Expr::Ann(b, _)
            | Expr::Mask(_, b)
            | Expr::Neg(b) => {
                stk.descend(|stk| self.expr_step(stk, b)).await;
            }
            Expr::Index(recv, key) => {
                stk.descend(|stk| self.expr_step(stk, recv)).await;
                stk.descend(|stk| self.expr_step(stk, key)).await;
            }
            Expr::IndexSet(recv, key, val) => {
                stk.descend(|stk| self.expr_step(stk, recv)).await;
                stk.descend(|stk| self.expr_step(stk, key)).await;
                stk.descend(|stk| self.expr_step(stk, val)).await;
            }
            Expr::RecordCreate(_, fs) | Expr::UnboxedRecord(fs) => {
                for (_, v) in fs {
                    stk.descend(|stk| self.expr_step(stk, v)).await;
                }
            }
            Expr::RecordUpdate(b, _, fs) => {
                stk.descend(|stk| self.expr_step(stk, b)).await;
                for (_, v) in fs {
                    stk.descend(|stk| self.expr_step(stk, v)).await;
                }
            }
            Expr::RecordUpdatePath(b, ups) => {
                stk.descend(|stk| self.expr_step(stk, b)).await;
                for (steps, op) in ups {
                    for s in steps {
                        if let Some(e) = s.sub_expr() {
                            stk.descend(|stk| self.expr_step(stk, e)).await;
                        }
                    }
                    stk.descend(|stk| self.expr_step(stk, op.expr())).await;
                }
            }
            Expr::Handle(b, arms, _) => {
                stk.descend(|stk| self.expr_step(stk, b)).await;
                for a in arms {
                    stk.descend(|stk| self.arm_body_step(stk, a)).await;
                }
            }
            Expr::Int(_)
            | Expr::Float(_)
            | Expr::Char(_)
            | Expr::Bool(_)
            | Expr::Unit
            | Expr::Str(_)
            | Expr::Hole(_)
            | Expr::Marker(_) => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::lint_bindings;
    use crate::parse::parse;

    // Lint a bare program (no prelude prefix, so `user_start` is 0).
    fn lints(src: &str) -> Vec<String> {
        let prog = parse(src).expect("parses").program;
        lint_bindings(&prog, 0).into_iter().map(|w| w.msg).collect()
    }

    #[test]
    fn flags_unused_param_let_and_shadow() {
        let ws = lints(
            r"fn f(x : Int, y : Int) : Int =
  let z = 10
  let x = 5
  x + 1
",
        );
        assert!(
            ws.iter().any(|w| w.contains("unused binding `y`")),
            "{ws:?}"
        );
        assert!(
            ws.iter().any(|w| w.contains("unused binding `z`")),
            "{ws:?}"
        );
        assert!(ws.iter().any(|w| w.contains("`x` shadows")), "{ws:?}");
    }

    #[test]
    fn quiet_on_rebind_and_underscore() {
        // `let s = s + 1` consumes the shadowed `s` (a rebind, not a fresh
        // shadow), and `_x` is the intentionally-unused marker.
        let ws = lints(
            r"fn g(s : Int, _x : Int) : Int =
  let s = s + 1
  s
",
        );
        assert!(ws.is_empty(), "{ws:?}");
    }

    #[test]
    fn flags_unused_pattern_binding() {
        let ws = lints(
            r"fn h(p : (Int, Int)) : Int =
  match p of
    (a, b) => a
",
        );
        assert!(
            ws.iter().any(|w| w.contains("unused binding `b`")),
            "{ws:?}"
        );
        assert!(!ws.iter().any(|w| w.contains("`a`")), "{ws:?}");
    }
}
