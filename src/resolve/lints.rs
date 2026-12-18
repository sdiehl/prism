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
    let mut l = Lints {
        scope: Vec::new(),
        warnings: Vec::new(),
        user_start,
        deprecated: prog.deprecated.clone(),
    };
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
        if check_shadow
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
        let before = self.uses_of(name);
        self.expr(rhs);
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
        match &p.node {
            Pattern::Var(x) => self.bind(x, p.span, true),
            Pattern::Ctor(_, ps) | Pattern::Tuple(ps) => {
                for q in ps {
                    self.pat(q);
                }
            }
            Pattern::Record(_, fs, _) => {
                for (_, q) in fs {
                    self.pat(q);
                }
            }
            // Alternatives bind the same names; binding them once (from the
            // first) keeps the unused/shadowed lints seeing one binder per name.
            Pattern::Or(alts) => {
                if let Some(first) = alts.first() {
                    self.pat(first);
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
    fn arm_body(&mut self, a: &HandlerArm) {
        let body = match a {
            HandlerArm::Return(_, b)
            | HandlerArm::Op(_, _, _, b)
            | HandlerArm::Finally(b)
            | HandlerArm::Sugar(
                SugarArm::Once(_, _, b) | SugarArm::Never(_, _, b) | SugarArm::Val(_, b),
            ) => b,
        };
        self.expr(body);
    }

    fn catch_arm(&mut self, a: &CatchArm) {
        let base = self.scope.len();
        for b in &a.binders {
            self.bind(b, a.span, true);
        }
        self.expr(&a.body);
        self.pop_to(base);
    }

    fn quals(&mut self, quals: &[Qualifier]) {
        for q in quals {
            match q {
                Qualifier::Guard(g) => self.expr(g),
                Qualifier::Bind(y, e) => {
                    self.expr(e);
                    self.bind(y, e.span, true);
                }
            }
        }
    }

    fn sugar(&mut self, s: &Sugar<Surface>, span: Span) {
        match s {
            Sugar::VarDecl(x, init, rest) => {
                let base = self.scope.len();
                self.rebindable(x, span, init);
                self.expr(rest);
                self.pop_to(base);
            }
            // Assigning a var counts as using it (a write-only var is not flagged).
            Sugar::Assign(x, v) => {
                self.use_name(x);
                self.expr(v);
            }
            Sugar::IndexAssign(recv, key, v) => {
                self.expr(recv);
                self.expr(key);
                self.expr(v);
            }
            Sugar::ReadPath(b, steps) => {
                self.expr(b);
                for s in steps {
                    if let Some(e) = s.sub_expr() {
                        self.expr(e);
                    }
                }
            }
            Sugar::Throw(_, args) => {
                for a in args {
                    self.expr(a);
                }
            }
            Sugar::TryCatch(body, arms) => {
                self.expr(body);
                for a in arms {
                    self.catch_arm(a);
                }
            }
            Sugar::For(x, src, quals, body) => {
                self.expr(src);
                let base = self.scope.len();
                self.bind(x, span, true);
                self.quals(quals);
                self.expr(body);
                self.pop_to(base);
            }
            Sugar::Comp(head, x, src, quals) => {
                self.expr(src);
                let base = self.scope.len();
                self.bind(x, span, true);
                self.quals(quals);
                self.expr(head);
                self.pop_to(base);
            }
            Sugar::NamedHandle(name, body, arms) => {
                let base = self.scope.len();
                self.bind(name, span, true);
                self.expr(body);
                self.pop_to(base);
                for a in arms {
                    self.arm_body(a);
                }
            }
            Sugar::Default(a, b)
            | Sugar::Transact(a, b)
            | Sugar::Compose(_, a, b)
            | Sugar::Cons(a, b)
            | Sugar::PathJoin(a, b) => {
                self.expr(a);
                self.expr(b);
            }
            Sugar::Probe(_, body) => self.expr(body),
            Sugar::OptChain(e, _) | Sugar::Return(e) => self.expr(e),
            Sugar::Range(pre, hi) => {
                for x in pre {
                    self.expr(x);
                }
                self.expr(hi);
            }
            Sugar::While(cond, body) => {
                if let Some(c) = cond {
                    self.expr(c);
                }
                self.expr(body);
            }
            // A quotation is already a string literal by the time lints run, and
            // the string is what counts as the use of its target: the splice
            // happens against the unit's own text, before resolution.
            Sugar::Break | Sugar::Continue | Sugar::Reflect(..) => {}
        }
    }

    fn expr(&mut self, e: &S<Expr>) {
        match &e.node {
            Expr::Var(x) => {
                self.use_name(x);
                self.dep_name(x, e.span);
            }
            Expr::Sugar(s) => self.sugar(s, e.span),
            Expr::Let(x, v, b) => {
                let base = self.scope.len();
                self.rebindable(x, e.span, v);
                self.expr(b);
                self.pop_to(base);
            }
            Expr::Lam(ps, b) => {
                let base = self.scope.len();
                for p in ps {
                    self.param(p, e.span);
                }
                self.expr(b);
                self.pop_to(base);
            }
            Expr::Match(scrut, arms) => {
                self.expr(scrut);
                for a in arms {
                    let base = self.scope.len();
                    self.pat(&a.pat);
                    if let Some(g) = &a.guard {
                        self.expr(g);
                    }
                    self.expr(&a.body);
                    self.pop_to(base);
                }
            }
            Expr::Bin(_, a, b) | Expr::Pipe(a, b) => {
                self.expr(a);
                self.expr(b);
            }
            Expr::If(c, t, f) => {
                self.expr(c);
                self.expr(t);
                self.expr(f);
            }
            Expr::Call(f, args) => {
                self.expr(f);
                for a in args {
                    self.expr(a);
                }
            }
            Expr::List(es) | Expr::Tuple(es) | Expr::UnboxedTuple(es) => {
                for x in es {
                    self.expr(x);
                }
            }
            Expr::FieldAccess(b, _)
            | Expr::UnboxedField(b, _)
            | Expr::Inst(b, _)
            | Expr::Ann(b, _)
            | Expr::Mask(_, b)
            | Expr::Neg(b) => {
                self.expr(b);
            }
            Expr::Index(recv, key) => {
                self.expr(recv);
                self.expr(key);
            }
            Expr::IndexSet(recv, key, val) => {
                self.expr(recv);
                self.expr(key);
                self.expr(val);
            }
            Expr::RecordCreate(_, fs) | Expr::UnboxedRecord(fs) => {
                for (_, v) in fs {
                    self.expr(v);
                }
            }
            Expr::RecordUpdate(b, _, fs) => {
                self.expr(b);
                for (_, v) in fs {
                    self.expr(v);
                }
            }
            Expr::RecordUpdatePath(b, ups) => {
                self.expr(b);
                for (steps, op) in ups {
                    for s in steps {
                        if let Some(e) = s.sub_expr() {
                            self.expr(e);
                        }
                    }
                    self.expr(op.expr());
                }
            }
            Expr::Handle(b, arms, _) => {
                self.expr(b);
                for a in arms {
                    self.arm_body(a);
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
