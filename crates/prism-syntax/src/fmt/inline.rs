use prism_common::worklist::{self, Descend, Stack, Stk};
use std::fmt::Write;

use super::call::{
    call_shape, callee_parens, dot_recv_parens, is_with_call, paren_if, state_assign_parts,
    CallShape,
};
use super::decl::fmt_ty;
use super::lit::{escape_str, fmt_char, fmt_float};
use super::ops::{
    binop_prec, cons_operand_needs_paren, needs_left_paren, needs_paren_at, needs_right_paren,
    neg_operand_needs_paren, path_operand_needs_paren, Level,
};
use super::pat::fmt_pat_inline;
use super::{
    tuple_parens, BinOp, Expr, Fmt, Marker, Mode, PathOp, PathStep, Qualifier, Sugar, Surface, S,
};
use crate::kw;
use crate::names;

// The shared shape of `as_compound_assign`/`as_index_compound`: a synth
// `Bin(op, lhs, rhs)` with a compound-eligible op whose `lhs` matches the
// caller's target predicate. Returns the op and right operand, so the formatter
// restores `x <op>= rhs`; a hand-written `x := x + e` (non-synth `Bin`) returns
// `None` and keeps its explicit `:=` form.
fn as_compound(v: &S<Expr>, lhs_ok: impl Fn(&Expr) -> bool) -> Option<(BinOp, &S<Expr>)> {
    if !v.synth {
        return None;
    }
    let Expr::Bin(op, lhs, rhs) = &v.node else {
        return None;
    };
    (matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Rem) && lhs_ok(&lhs.node))
        .then_some((*op, rhs))
}

pub(super) fn as_compound_assign<'a>(x: &str, v: &'a S<Expr>) -> Option<(BinOp, &'a S<Expr>)> {
    as_compound(v, |lhs| matches!(lhs, Expr::Var(n) if n == x))
}

// The index analogue of `as_compound_assign`: an `IndexAssign` whose value is a
// synth `Bin(op, Index(..), rhs)` (the shape `compound_stmt` builds), so the
// formatter restores `a[i] <op>= rhs`. A hand-written `a[i] := a[i] + e` (a
// non-synth `Bin`) keeps its explicit `:=` form.
fn as_index_compound(v: &S<Expr>) -> Option<(BinOp, &S<Expr>)> {
    as_compound(v, |lhs| matches!(lhs, Expr::Index(..)))
}

// The path analogue of `as_compound_assign`: the synth `\(focus@) -> focus@ <op> rhs`
// modifier that `compound_path_op` builds, so the formatter restores `p <op>= rhs`.
// A hand-written modifier lambda (non-synth) keeps its explicit `~` form.
fn as_path_compound(v: &S<Expr>) -> Option<(BinOp, &S<Expr>)> {
    if !v.synth {
        return None;
    }
    let Expr::Lam(ps, body) = &v.node else {
        return None;
    };
    if ps.len() != 1 || ps[0].name != names::PATH_FOCUS {
        return None;
    }
    as_compound(
        body,
        |lhs| matches!(lhs, Expr::Var(n) if n == names::PATH_FOCUS),
    )
}

// A synth `x := { x | steps op }` built from a statement path lvalue; decoded
// so the statement surface (`x.a[i].b := e` / `x.a[i].b <op>= e`) is restored.
// A hand-written `x := { x | ... }` brace is non-synth and keeps its form.
fn as_path_assign<'a>(x: &str, v: &'a S<Expr>) -> Option<(&'a [PathStep], &'a PathOp)> {
    if !v.synth {
        return None;
    }
    let Expr::RecordUpdatePath(base, ups) = &v.node else {
        return None;
    };
    if !matches!(&base.node, Expr::Var(n) if n == x) {
        return None;
    }
    let [(steps, op)] = ups.as_slice() else {
        return None;
    };
    Some((steps, op))
}

// The statement spelling of a restored path terminal: `<op>=` for the synth
// read-then-set a statement compound builds (a synth `Bin` whose left side is
// the lvalue re-read, the same shape `a[i] += e` restores from), `:=` for any
// other set. A synth modifier that is not compound-shaped has no statement
// surface (nothing builds one), so the caller falls back.
fn stmt_op_surface(op: &PathOp) -> Option<(String, &S<Expr>)> {
    match op {
        PathOp::Set(e) => {
            let compound = as_compound(e, |lhs| {
                matches!(lhs, Expr::FieldAccess(..) | Expr::Index(..))
            });
            Some(match compound {
                Some((op, rhs)) => (format!("{}=", op.spelling()), rhs),
                None => (kw::COLON_EQ.to_string(), e),
            })
        }
        PathOp::Modify(e) => {
            as_path_compound(e).map(|(op, rhs)| (format!("{}=", op.spelling()), rhs))
        }
    }
}

// The surface spelling of a path update's terminal: `=`, `~`, or the restored
// compound `<op>=`, paired with the expression printed after it.
pub(super) fn path_op_surface(op: &PathOp) -> (String, &S<Expr>) {
    match op {
        PathOp::Set(e) => (kw::EQ.to_string(), e),
        PathOp::Modify(e) => match as_path_compound(e) {
            Some((op, rhs)) => (format!("{}=", op.spelling()), rhs),
            None => (kw::TILDE.to_string(), e),
        },
    }
}

impl Fmt<'_> {
    // `Interp` marker calls round-trip back to the literal: even args are segments,
    // odd args are holes printed inline between braces.
    pub(super) async fn fmt_interp_child(
        &self,
        stk: &mut Stk,
        f: &S<Expr>,
        args: &[S<Expr>],
    ) -> Option<String> {
        stk.descend(|stk| self.fmt_interp_step(stk, f, args)).await
    }
    pub(super) async fn fmt_interp_step(
        &self,
        stk: &mut Stk,
        f: &S<Expr>,
        args: &[S<Expr>],
    ) -> Option<String> {
        if !matches!(&f.node, Expr::Marker(Marker::Interp)) {
            return None;
        }
        let mut out = String::from("\"");
        for (i, a) in args.iter().enumerate() {
            if i % 2 == 0 {
                let Expr::Str(s) = &a.node else {
                    return None;
                };
                out.push_str(&escape_str(s));
            } else {
                let h = match self.fmt_expr_inline_child(stk, a, Mode::Flat).await {
                    Some(formatted) => formatted,
                    None => {
                        // Flatten a broken rendering to one line, collapsing only the
                        // newline indentation. Never touch spacing inside a token:
                        // `split_whitespace` here would rewrite a nested string literal
                        // "a   b" to "a b" and change the program's meaning.
                        self.fmt_expr_break_child(stk, a, 0, Mode::Flat)
                            .await
                            .lines()
                            .map(str::trim)
                            .filter(|line| !line.is_empty())
                            .collect::<Vec<_>>()
                            .join(" ")
                    }
                };
                out.push('{');
                out.push_str(&h);
                out.push('}');
            }
        }
        out.push('"');
        Some(out)
    }

    // A path-update path. `Field`/`each`/`?Ctor` join with dots; an `[i]` index
    // attaches to the preceding step with no dot; a `where p` filter wraps the
    // step it follows as `(step where p)`, the form it parses from.
    pub(super) async fn fmt_path_step(&self, stk: &mut Stk, steps: &[PathStep]) -> Option<String> {
        // Each segment is (joins_with_dot, text). Index segments attach.
        let mut segs: Vec<(bool, String)> = Vec::new();
        let mut i = 0;
        while i < steps.len() {
            match &steps[i] {
                PathStep::Index(e) => {
                    segs.push((
                        false,
                        format!(
                            "[{}]",
                            self.fmt_expr_inline_child(stk, e, Mode::Flat).await?
                        ),
                    ));
                    i += 1;
                }
                // A bare `where` not preceded by a step never parses; skip defensively.
                PathStep::Where(_) => i += 1,
                step => {
                    let base = match step {
                        PathStep::Field(f) => f.clone(),
                        PathStep::Each => kw::EACH.to_string(),
                        PathStep::Case(c) => format!("{}{c}", kw::QUESTION),
                        _ => unreachable!("index/where handled above"),
                    };
                    if let Some(PathStep::Where(p)) = steps.get(i + 1) {
                        let ps = self.fmt_expr_inline_child(stk, p, Mode::Flat).await?;
                        segs.push((true, format!("({base} {} {ps})", kw::WHERE)));
                        i += 2;
                    } else {
                        segs.push((true, base));
                        i += 1;
                    }
                }
            }
        }
        let mut out = String::new();
        for (k, (dot, text)) in segs.iter().enumerate() {
            if k > 0 && *dot {
                out.push('.');
            }
            out.push_str(text);
        }
        Some(out)
    }

    // The restored statement form of a synth path assignment
    // (`x.a[i].b := e` / `x.a[i].b <op>= e`), or `None` when the value is not
    // one; the caller then falls back to the plain `:=` print.
    // In an expression, indexing binds tighter than field projection.
    // Preserve the grouping in `(r.field)[key]` when restoring statements.
    async fn statement_target(
        &self,
        stk: &mut Stk,
        mut base: String,
        steps: &[PathStep],
    ) -> Option<String> {
        let mut projected = false;
        for step in steps {
            match step {
                PathStep::Field(field) => {
                    base.push_str(kw::DOT);
                    base.push_str(field);
                    projected = true;
                }
                PathStep::Index(key) => {
                    if projected {
                        base = format!("({base})");
                    }
                    base.push('[');
                    base.push_str(&self.index_key_inline_step(stk, key).await?);
                    base.push(']');
                    projected = false;
                }
                _ => return None,
            }
        }
        Some(base)
    }

    pub(super) async fn fmt_path_assign_step(
        &self,
        stk: &mut Stk,
        x: &str,
        v: &S<Expr>,
    ) -> Option<String> {
        let (steps, op) = as_path_assign(x, v)?;
        let path = self.statement_target(stk, x.to_owned(), steps).await?;
        let (sigil, rhs) = stmt_op_surface(op)?;
        let rhs_s = self.fmt_expr_inline_child(stk, rhs, Mode::Flat).await?;
        Some(format!("{path} {sigil} {rhs_s}"))
    }

    // The restored ambient-state statement `get().a.b := e` / `<op>= e` from
    // the synth `put({ get() | ... })` it parses to; `None` for any other call.
    pub(super) async fn fmt_state_stmt_step(
        &self,
        stk: &mut Stk,
        f: &S<Expr>,
        args: &[S<Expr>],
    ) -> Option<String> {
        let (steps, op) = state_assign_parts(f, args)?;
        let path = self
            .statement_target(stk, format!("{}()", names::STATE_GET), steps)
            .await?;
        let (sigil, rhs) = stmt_op_surface(op)?;
        let rhs_s = self.fmt_expr_inline_child(stk, rhs, Mode::Flat).await?;
        Some(format!("{path} {sigil} {rhs_s}"))
    }

    // The bracket-key text of an index expression. A multi-index bracket
    // `t[i, j]` parses as an `Index` whose key is a synthetic list literal (the
    // grammar marks it `synth`), so the formatter restores the written surface
    // by joining the elements rather than printing the list's own brackets; a
    // user-written list key `a[[1, 2]]` is not synthetic and keeps them.
    pub(super) async fn index_key_inline_step(
        &self,
        stk: &mut Stk,
        key: &S<Expr>,
    ) -> Option<String> {
        if key.synth {
            if let Expr::List(es) = &key.node {
                let parts: Option<Vec<_>> = worklist::collect_some(es.iter(), async |e| {
                    self.fmt_expr_inline_child(stk, e, Mode::Flat).await
                })
                .await;
                return Some(parts?.join(", "));
            }
        }
        self.fmt_expr_inline_child(stk, key, Mode::Flat).await
    }

    pub(super) fn fmt_expr_inline(&self, e: &S<Expr>, mode: Mode) -> Option<String> {
        Stack::new()
            .enter(|stk| self.fmt_expr_inline_step(stk, e, mode))
            .finish()
    }
    pub(super) async fn fmt_expr_inline_child(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        mode: Mode,
    ) -> Option<String> {
        stk.descend(|stk| self.fmt_expr_inline_step(stk, e, mode))
            .await
    }
    pub(super) async fn fmt_expr_inline_step(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        mode: Mode,
    ) -> Option<String> {
        match &e.node {
            Expr::Int(n) => Some(self.lit_text(e.span, || n.to_string())),
            Expr::Float(f) => Some(self.lit_text(e.span, || fmt_float(*f))),
            Expr::Neg(inner) => self.neg_inline(stk, inner, mode).await,
            Expr::Char(c) => Some(fmt_char(*c)),
            Expr::Bool(b) => Some(b.to_string()),
            Expr::Unit => Some("()".into()),
            Expr::Str(s) => Some(self.str_text(e.span, s)),
            Expr::Var(x) => Some(x.clone()),
            Expr::Hole(name) => Some(format!("?{name}")),
            // A delimited list collapses onto one line only when nothing inside
            // carries a comment; an interior `--` line comment cannot survive a
            // flat join, so refuse and let the break path emit it verbatim.
            Expr::Tuple(elems) => {
                if self.has_comments(e.span.start, e.span.end) {
                    return None;
                }
                let parts: Option<Vec<_>> = worklist::collect_some(elems.iter(), async |x| {
                    self.fmt_expr_inline_child(stk, x, Mode::Flat).await
                })
                .await;
                parts.map(|p| tuple_parens(&p))
            }
            Expr::List(elems) if elems.is_empty() => Some("[]".into()),
            Expr::List(elems) => {
                if self.has_comments(e.span.start, e.span.end) {
                    return None;
                }
                let parts: Option<Vec<_>> = worklist::collect_some(elems.iter(), async |x| {
                    self.fmt_expr_inline_child(stk, x, Mode::Flat).await
                })
                .await;
                parts.map(|p| format!("[{}]", p.join(", ")))
            }
            Expr::Bin(op, a, b) => {
                let p = binop_prec(*op);
                let a_paren = needs_left_paren(&a.node, *op, p);
                let b_paren = needs_right_paren(&b.node, *op, p);
                let a_s = self
                    .fmt_expr_inline_child(stk, a, if a_paren { Mode::Flat } else { mode })
                    .await?;
                let b_s = self
                    .fmt_expr_inline_child(stk, b, if b_paren { Mode::Flat } else { mode })
                    .await?;
                let a_s = paren_if(a_paren, a_s);
                let b_s = paren_if(b_paren, b_s);
                Some(format!("{a_s} {} {b_s}", op.spelling()))
            }
            Expr::If(..) => {
                let mut parts = Vec::new();
                let mut cur = e;
                while let Expr::If(c, t, el) = &cur.node {
                    let key = if parts.is_empty() { kw::IF } else { kw::ELIF };
                    let c = self.fmt_expr_inline_child(stk, c, mode).await?;
                    let t = self.fmt_expr_inline_child(stk, t, mode).await?;
                    parts.push(format!("{key} {c} {} {t}", kw::THEN));
                    cur = el;
                }
                parts.push(format!(
                    "{} {}",
                    kw::ELSE,
                    self.fmt_expr_inline_child(stk, cur, mode).await?
                ));
                Some(parts.join(" "))
            }
            Expr::Call(f, args) => {
                if let Some(s) = self.fmt_interp_child(stk, f, args).await {
                    return Some(s);
                }
                if is_with_call(args) {
                    return None;
                }
                // A comment between the arguments would be dropped by the flat
                // join below; refuse so the break path preserves it verbatim.
                if self.has_comments(f.span.end, e.span.end) {
                    return None;
                }
                if let Some(s) = self.fmt_state_stmt_step(stk, f, args).await {
                    return Some(s);
                }
                let flat_args = async |stk: &mut Stk, xs: &[S<Expr>]| -> Option<Vec<String>> {
                    worklist::collect_some(xs.iter(), async |a| {
                        self.fmt_expr_inline_child(stk, a, Mode::Flat).await
                    })
                    .await
                };
                match call_shape(f, args) {
                    CallShape::Path(lit) => Some(lit),
                    CallShape::Recv(recv) => {
                        let recv_s = self.fmt_expr_inline_child(stk, recv, Mode::Flat).await?;
                        let recv_s = paren_if(dot_recv_parens(&recv.node), recv_s);
                        Some(format!("{recv_s}{}", kw::QUESTION))
                    }
                    CallShape::Dot((name, recv, rest)) => {
                        let recv_s = self.fmt_expr_inline_child(stk, recv, Mode::Flat).await?;
                        let recv_s = paren_if(dot_recv_parens(&recv.node), recv_s);
                        flat_args(stk, rest)
                            .await
                            .map(|a| format!("{recv_s}.{name}({})", a.join(", ")))
                    }
                    // Explicit instance selection: fold the callee's names back into
                    // a trailing `using` clause on this call.
                    CallShape::Inst(inner, names, args) => {
                        let inner_s = self.fmt_expr_inline_child(stk, inner, mode).await?;
                        let inner_s = paren_if(callee_parens(&inner.node), inner_s);
                        flat_args(stk, args).await.map(|a| {
                            let using = format!("{} {}", kw::USING, names.join(", "));
                            if a.is_empty() {
                                format!("{inner_s}({using})")
                            } else {
                                format!("{inner_s}({}, {using})", a.join(", "))
                            }
                        })
                    }
                    CallShape::Plain(f, args) => {
                        let f_s = self.fmt_expr_inline_child(stk, f, mode).await?;
                        let f_s = paren_if(callee_parens(&f.node), f_s);
                        flat_args(stk, args)
                            .await
                            .map(|a| format!("{f_s}({})", a.join(", ")))
                    }
                }
            }
            Expr::Pipe(x, f) => {
                let x_s = self.fmt_expr_inline_child(stk, x, mode).await?;
                let f_s = self.fmt_expr_inline_child(stk, f, mode).await?;
                let x_s = paren_if(needs_paren_at(&x.node, Level::Pipe), x_s);
                let f_s = paren_if(needs_paren_at(&f.node, Level::Compose), f_s);
                Some(format!("{x_s} {} {f_s}", kw::PIPE_RIGHT))
            }
            Expr::Let(x, v, b) => {
                if mode == Mode::Layout {
                    return None;
                }
                let v = self.fmt_expr_inline_child(stk, v, mode).await?;
                let b = self.fmt_expr_inline_child(stk, b, mode).await?;
                Some(format!("{} {x} = {v} {} {b}", kw::LET, kw::IN))
            }
            Expr::Lam(ps, body) => {
                if e.synth {
                    return None;
                }
                let ps: Vec<_> =
                    worklist::map(ps.iter(), async |p| self.fmt_param_child(stk, p).await).await;
                let body = self.fmt_expr_inline_child(stk, body, Mode::Flat).await?;
                Some(format!(
                    "{}({}) {} {body}",
                    kw::LAMBDA,
                    ps.join(", "),
                    kw::ARROW
                ))
            }
            Expr::Match(s, arms) => {
                // The sugar marker flags pattern-let and `?` desugars. Only the
                // block printer can restore those surfaces.
                if e.synth {
                    return None;
                }
                let s = self.fmt_expr_inline_child(stk, s, mode).await?;
                let arm_strs: Option<Vec<_>> = worklist::collect_some(arms.iter(), async |a| {
                    let p = fmt_pat_inline(self, &a.pat);
                    let g = match &a.guard {
                        Some(g) => format!(
                            " {} {}",
                            kw::IF,
                            self.fmt_expr_inline_child(stk, g, mode).await?
                        ),
                        None => String::new(),
                    };
                    let b = self.fmt_expr_inline_child(stk, &a.body, mode).await?;
                    Some(format!("{p}{g} {} {b}", kw::FAT_ARROW))
                })
                .await;
                arm_strs.map(|a| format!("{} {s} {} {{ {} }}", kw::MATCH, kw::OF, a.join(", ")))
            }
            Expr::FieldAccess(e, field) => {
                let e_s = paren_if(
                    dot_recv_parens(&e.node),
                    self.fmt_expr_inline_child(stk, e, mode).await?,
                );
                Some(format!("{e_s}.{field}"))
            }
            Expr::UnboxedField(e, field) => {
                let e_s = paren_if(
                    dot_recv_parens(&e.node),
                    self.fmt_expr_inline_child(stk, e, mode).await?,
                );
                Some(format!("{e_s}.#{field}"))
            }
            Expr::UnboxedTuple(elems) => {
                if self.has_comments(e.span.start, e.span.end) {
                    return None;
                }
                let parts: Option<Vec<_>> = worklist::collect_some(elems.iter(), async |x| {
                    self.fmt_expr_inline_child(stk, x, Mode::Flat).await
                })
                .await;
                parts.map(|p| format!("#({})", p.join(", ")))
            }
            Expr::UnboxedRecord(fields) => {
                if self.has_comments(e.span.start, e.span.end) {
                    return None;
                }
                let parts: Option<Vec<_>> =
                    worklist::collect_some(fields.iter(), async |(f, v)| {
                        Some(format!(
                            "{f} = {}",
                            self.fmt_expr_inline_child(stk, v, Mode::Flat).await?
                        ))
                    })
                    .await;
                parts.map(|p| {
                    if p.is_empty() {
                        "#{}".to_string()
                    } else {
                        format!("#{{ {} }}", p.join(", "))
                    }
                })
            }
            Expr::Index(recv, key) => {
                let recv_s = self.fmt_expr_inline_child(stk, recv, mode).await?;
                let recv_s = paren_if(callee_parens(&recv.node), recv_s);
                let key_s = self.index_key_inline_step(stk, key).await?;
                Some(format!("{recv_s}[{key_s}]"))
            }
            // Only produced by desugar, so the surface formatter never sees it;
            // a faithful fallback for completeness.
            Expr::IndexSet(recv, key, val) => {
                let recv_s = self.fmt_expr_inline_child(stk, recv, mode).await?;
                let key_s = self.fmt_expr_inline_child(stk, key, Mode::Flat).await?;
                let val_s = self.fmt_expr_inline_child(stk, val, Mode::Flat).await?;
                Some(format!("{recv_s}[{key_s}] {} {val_s}", kw::COLON_EQ))
            }
            Expr::RecordCreate(name, fields) => {
                let fs: Option<Vec<_>> = worklist::collect_some(fields.iter(), async |(f, e)| {
                    self.fmt_expr_inline_child(stk, e, Mode::Flat)
                        .await
                        .map(|e_s| format!("{f} = {e_s}"))
                })
                .await;
                fs.map(|fs| {
                    if fs.is_empty() {
                        format!("{name} {{}}")
                    } else {
                        format!("{name} {{ {} }}", fs.join(", "))
                    }
                })
            }
            Expr::RecordUpdate(base, name, fields) => {
                let base_s = self.fmt_expr_inline_child(stk, base, Mode::Flat).await?;
                let fs: Option<Vec<_>> = worklist::collect_some(fields.iter(), async |(f, e)| {
                    self.fmt_expr_inline_child(stk, e, Mode::Flat)
                        .await
                        .map(|e_s| format!("{f} = {e_s}"))
                })
                .await;
                fs.map(|fs| format!("{name} {{ ..{base_s}, {} }}", fs.join(", ")))
            }
            Expr::RecordUpdatePath(base, ups) => {
                let base_s = self.fmt_expr_inline_child(stk, base, Mode::Flat).await?;
                let us: Option<Vec<_>> = worklist::collect_some(ups.iter(), async |(p, op)| {
                    let (sigil, e) = path_op_surface(op);
                    let ps = self.fmt_path_step(stk, p).await?;
                    let e_s = self.fmt_expr_inline_child(stk, e, Mode::Flat).await?;
                    Some(format!("{ps} {sigil} {e_s}"))
                })
                .await;
                us.map(|us| format!("{{ {base_s} | {} }}", us.join(", ")))
            }
            // An `Inst` not wrapped in a call (rare): the parser only produces it
            // as a call callee, so this prints the bare zero-argument form.
            Expr::Inst(f, names) => {
                let f_s = self.fmt_expr_inline_child(stk, f, mode).await?;
                Some(format!("{f_s}({} {})", kw::USING, names.join(", ")))
            }
            Expr::Ann(inner, ty) => {
                let s = self.fmt_expr_inline_child(stk, inner, Mode::Flat).await?;
                Some(format!("({s} : {})", fmt_ty(ty)))
            }
            Expr::Mask(eff, body) => {
                let b = self.fmt_expr_inline_child(stk, body, Mode::Flat).await?;
                Some(format!("{}<{eff}>({b})", kw::MASK))
            }
            Expr::Sugar(s) => self.fmt_sugar_inline_child(stk, s, mode).await,
            // A bare marker has no inline surface of its own: `Try`/`Interp` render
            // through their enclosing call (handled above), and `With` is the
            // trailing-`with` sentinel restored by the block printer.
            Expr::Handle(..) | Expr::Marker(_) => None,
        }
    }

    async fn fmt_sugar_inline_child(
        &self,
        stk: &mut Stk,
        s: &Sugar<Surface>,
        mode: Mode,
    ) -> Option<String> {
        stk.descend(|stk| self.fmt_sugar_inline_step(stk, s, mode))
            .await
    }
    async fn fmt_sugar_inline_step(
        &self,
        stk: &mut Stk,
        s: &Sugar<Surface>,
        mode: Mode,
    ) -> Option<String> {
        match s {
            // `??` is right associative, so its left operand sits one level
            // tighter and a left-nested `a ?? b` keeps its parens.
            Sugar::Default(a, b) => {
                let a_s = self.fmt_expr_inline_child(stk, a, mode).await?;
                let b_s = self.fmt_expr_inline_child(stk, b, mode).await?;
                let a_s = paren_if(needs_paren_at(&a.node, Level::Pipe), a_s);
                let b_s = paren_if(needs_paren_at(&b.node, Level::Default), b_s);
                Some(format!("{a_s} {} {b_s}", kw::QUESTION_QUESTION))
            }
            Sugar::Cons(h, t) => {
                let h_paren = cons_operand_needs_paren(&h.node, true);
                let t_paren = cons_operand_needs_paren(&t.node, false);
                let h_s = self
                    .fmt_expr_inline_child(stk, h, if h_paren { Mode::Flat } else { mode })
                    .await?;
                let t_s = self
                    .fmt_expr_inline_child(stk, t, if t_paren { Mode::Flat } else { mode })
                    .await?;
                let h_s = paren_if(h_paren, h_s);
                let t_s = paren_if(t_paren, t_s);
                Some(format!("{h_s} {} {t_s}", kw::COLON_COLON))
            }
            Sugar::PathJoin(a, b) => {
                let a_paren = path_operand_needs_paren(&a.node, true);
                let b_paren = path_operand_needs_paren(&b.node, false);
                let a_s = self
                    .fmt_expr_inline_child(stk, a, if a_paren { Mode::Flat } else { mode })
                    .await?;
                let b_s = self
                    .fmt_expr_inline_child(stk, b, if b_paren { Mode::Flat } else { mode })
                    .await?;
                let a_s = paren_if(a_paren, a_s);
                let b_s = paren_if(b_paren, b_s);
                Some(format!("{a_s} {} {b_s}", kw::PATH_JOIN))
            }
            Sugar::Compose(forward, f, g) => {
                let f_s = self.fmt_expr_inline_child(stk, f, mode).await?;
                let g_s = self.fmt_expr_inline_child(stk, g, mode).await?;
                let f_s = paren_if(needs_paren_at(&f.node, Level::Compose), f_s);
                let g_s = paren_if(needs_paren_at(&g.node, Level::Tight), g_s);
                let op = if *forward {
                    kw::COMP_RIGHT
                } else {
                    kw::COMP_LEFT
                };
                Some(format!("{f_s} {op} {g_s}"))
            }
            Sugar::OptChain(e, field) => {
                let e_s = self.fmt_expr_inline_child(stk, e, mode).await?;
                Some(format!("{e_s}{}{field}", kw::QUESTION_DOT))
            }
            Sugar::ReadPath(base, steps) => {
                let base_s = self.fmt_expr_inline_child(stk, base, mode).await?;
                let path = self.fmt_path_step(stk, steps).await?;
                Some(format!("{base_s}.[{path}]"))
            }
            Sugar::Assign(x, v) => {
                if let Some(s) = self.fmt_path_assign_step(stk, x, v).await {
                    Some(s)
                } else if let Some((op, rhs)) = as_compound_assign(x, v) {
                    let rhs_s = self.fmt_expr_inline_child(stk, rhs, mode).await?;
                    Some(format!("{x} {}= {rhs_s}", op.spelling()))
                } else {
                    let v_s = self.fmt_expr_inline_child(stk, v, mode).await?;
                    Some(format!("{x} {} {v_s}", kw::COLON_EQ))
                }
            }
            Sugar::IndexAssign(recv, key, value) => {
                let recv_s = self.fmt_expr_inline_child(stk, recv, mode).await?;
                let recv_s = paren_if(callee_parens(&recv.node), recv_s);
                let key_s = self.index_key_inline_step(stk, key).await?;
                if let Some((op, rhs)) = as_index_compound(value) {
                    let rhs_s = self.fmt_expr_inline_child(stk, rhs, mode).await?;
                    Some(format!("{recv_s}[{key_s}] {}= {rhs_s}", op.spelling()))
                } else {
                    let v_s = self.fmt_expr_inline_child(stk, value, mode).await?;
                    Some(format!("{recv_s}[{key_s}] {} {v_s}", kw::COLON_EQ))
                }
            }
            Sugar::Throw(name, args) => {
                if args.is_empty() {
                    return Some(format!("{} {name}", kw::THROW));
                }
                let parts: Option<Vec<_>> = worklist::collect_some(args.iter(), async |x| {
                    self.fmt_expr_inline_child(stk, x, Mode::Flat).await
                })
                .await;
                parts.map(|p| format!("{} {name}({})", kw::THROW, p.join(", ")))
            }
            Sugar::TryCatch(body, arms) => {
                let b = self.fmt_expr_inline_child(stk, body, Mode::Flat).await?;
                let parts: Option<Vec<_>> = worklist::collect_some(arms.iter(), async |a| {
                    self.fmt_expr_inline_child(stk, &a.body, Mode::Flat)
                        .await
                        .map(|s| {
                            if a.binders.is_empty() {
                                format!("{} {} {s}", a.name, kw::FAT_ARROW)
                            } else {
                                format!(
                                    "{}({}) {} {s}",
                                    a.name,
                                    a.binders.join(", "),
                                    kw::FAT_ARROW
                                )
                            }
                        })
                })
                .await;
                parts.map(|p| format!("{} {b} {} {{ {} }}", kw::TRY, kw::CATCH, p.join(", ")))
            }
            Sugar::For(x, s, quals, body) => {
                let s_s = self.fmt_expr_inline_child(stk, s, Mode::Flat).await?;
                let b = self.fmt_expr_inline_child(stk, body, Mode::Flat).await?;
                Some(format!(
                    "{} {x} {} {s_s}{} {} {b}",
                    kw::FOR,
                    kw::IN,
                    self.fmt_quals_step(stk, quals).await?,
                    kw::DO
                ))
            }
            Sugar::Comp(head, x, s, quals) => {
                let h = self.fmt_expr_inline_child(stk, head, Mode::Flat).await?;
                let s_s = self.fmt_expr_inline_child(stk, s, Mode::Flat).await?;
                Some(format!(
                    "[{h} {} {x} {} {s_s}{}]",
                    kw::FOR,
                    kw::IN,
                    self.fmt_quals_step(stk, quals).await?
                ))
            }
            Sugar::Transact(body, fallback) => {
                let b = self.fmt_expr_inline_child(stk, body, Mode::Flat).await?;
                let f = self
                    .fmt_expr_inline_child(stk, fallback, Mode::Flat)
                    .await?;
                Some(format!("{} {b} {} {f}", kw::TRANSACT, kw::ELSE))
            }
            Sugar::Probe(name, body) => {
                let b = self.fmt_expr_inline_child(stk, body, Mode::Flat).await?;
                Some(format!("{} {name:?} {} {b}", kw::PROBE, kw::DO))
            }
            Sugar::Range(pre, hi) => {
                let parts: Option<Vec<_>> = worklist::collect_some(pre.iter(), async |e| {
                    self.fmt_expr_inline_child(stk, e, mode).await
                })
                .await;
                let hi_s = self.fmt_expr_inline_child(stk, hi, mode).await?;
                parts.map(|p| format!("[{}..{hi_s}]", p.join(", ")))
            }
            Sugar::While(cond, body) => {
                let b = self.fmt_expr_inline_child(stk, body, Mode::Flat).await?;
                if let Some(c) = cond {
                    let c_s = self.fmt_expr_inline_child(stk, c, Mode::Flat).await?;
                    Some(format!("{} {c_s} {} {b}", kw::WHILE, kw::DO))
                } else {
                    Some(format!("{} {b}", kw::LOOP))
                }
            }
            Sugar::Break => Some(kw::BREAK.to_string()),
            Sugar::Continue => Some(kw::CONTINUE.to_string()),
            Sugar::Reflect(kind, name) => Some(format!("{} {} {name}", kw::REFLECT, kind.as_str())),
            Sugar::Return(e) => {
                let e_s = self.fmt_expr_inline_child(stk, e, mode).await?;
                Some(format!("{} {e_s}", kw::RETURN))
            }
            Sugar::VarDecl(..) | Sugar::NamedHandle(..) => None,
        }
    }

    // A single comprehension qualifier, for the stacked layout form.
    pub(super) async fn fmt_qual_child(
        &self,
        stk: &mut Stk,
        q: &Qualifier,
        indent: usize,
    ) -> String {
        stk.descend(|stk| self.fmt_qual_step(stk, q, indent)).await
    }
    pub(super) async fn fmt_qual_step(
        &self,
        stk: &mut Stk,
        q: &Qualifier,
        indent: usize,
    ) -> String {
        match q {
            Qualifier::Guard(g) => {
                let g = match self.fmt_expr_inline_child(stk, g, Mode::Flat).await {
                    Some(formatted) => formatted,
                    None => self.fmt_expr_child(stk, g, indent, Mode::Flat).await,
                };
                format!("{} {g}", kw::IF)
            }
            Qualifier::Bind(y, e) => {
                let e = match self.fmt_expr_inline_child(stk, e, Mode::Flat).await {
                    Some(formatted) => formatted,
                    None => self.fmt_expr_child(stk, e, indent, Mode::Flat).await,
                };
                format!("{} {y} = {e}", kw::LET)
            }
        }
    }

    async fn fmt_quals_step(&self, stk: &mut Stk, quals: &[Qualifier]) -> Option<String> {
        let mut out = String::new();
        for q in quals {
            match q {
                Qualifier::Guard(g) => {
                    write!(
                        out,
                        ", {} {}",
                        kw::IF,
                        self.fmt_expr_inline_child(stk, g, Mode::Flat).await?
                    )
                    .ok()?;
                }
                Qualifier::Bind(y, e) => {
                    write!(
                        out,
                        ", {} {y} = {}",
                        kw::LET,
                        self.fmt_expr_inline_child(stk, e, Mode::Flat).await?
                    )
                    .ok()?;
                }
            }
        }
        Some(out)
    }
}

impl Fmt<'_> {
    async fn neg_inline(&self, stk: &mut Stk, inner: &S<Expr>, mode: Mode) -> Option<String> {
        let paren = neg_operand_needs_paren(&inner.node);
        let s = self
            .fmt_expr_inline_child(stk, inner, if paren { Mode::Flat } else { mode })
            .await?;
        let s = paren_if(paren, s);
        // A space keeps `- -x` (double negation) from colliding into the
        // `--` line-comment lexeme on reparse.
        let sep = if s.starts_with('-') { " " } else { "" };
        Some(format!("-{sep}{s}"))
    }
}
