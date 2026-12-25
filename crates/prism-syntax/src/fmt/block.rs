use super::call::{
    call_shape, callee_parens, dot_parts, dot_recv_parens, is_with_call, paren_if, CallShape,
};
use super::decl::fmt_ty;
use super::pat::fmt_pat_inline;
use super::{
    text_width, Expr, Fmt, Grade, HandlerArm, Marker, Mode, Pattern, Sugar, SugarArm, INDENT, S,
};
use crate::kw;
use prism_common::worklist::{self, Descend, Stack, Stk};

// One offside statement and where the chain continues. `prev` is the byte offset
// the next statement's leading trivia begins at; `next` is the rest of the
// chain. `None` means `cur` is the block's trailing result expression.
struct BlockStep<'a> {
    rendered: String,
    prev: usize,
    next: &'a S<Expr>,
}

pub(super) const fn arm_body(arm: &HandlerArm) -> &S<Expr> {
    match arm {
        HandlerArm::Return(_, b)
        | HandlerArm::Op(_, _, _, b)
        | HandlerArm::Finally(b)
        | HandlerArm::Sugar(
            SugarArm::Once(_, _, b) | SugarArm::Never(_, _, b) | SugarArm::Val(_, b),
        ) => b,
    }
}

// A handler arm's head (everything up to and including the `=>`/`=`) at the
// given indent. The body is rendered separately, so both the flat and offside
// handler printers share one source of arm-head syntax.
pub(super) fn arm_head(arm: &HandlerArm, ind: &str) -> String {
    match arm {
        HandlerArm::Return(x, _) => format!("{ind}{} {x} {}", kw::RETURN, kw::FAT_ARROW),
        HandlerArm::Finally(_) => format!("{ind}{} {}", kw::FINALLY, kw::FAT_ARROW),
        HandlerArm::Op(name, params, k, _) => {
            // The continuation prints after `resume`, in its visibly special
            // position, rather than as a trailing parameter.
            format!(
                "{ind}{}({}) {} {k} {}",
                name,
                params.join(", "),
                kw::RESUME,
                kw::FAT_ARROW
            )
        }
        HandlerArm::Sugar(SugarArm::Once(name, params, _)) => {
            format!(
                "{ind}{} {}({}) {}",
                Grade::Once.word(),
                name,
                params.join(", "),
                kw::FAT_ARROW
            )
        }
        HandlerArm::Sugar(SugarArm::Never(name, params, _)) => format!(
            "{ind}{} {}({}) {}",
            Grade::Never.word(),
            name,
            params.join(", "),
            kw::FAT_ARROW
        ),
        HandlerArm::Sugar(SugarArm::Val(x, _)) => format!("{ind}{} {x} =", kw::VAL),
    }
}

impl Fmt<'_> {
    pub(super) async fn fmt_dot_recv_step(
        &self,
        stk: &mut Stk,
        recv: &S<Expr>,
        indent: usize,
    ) -> String {
        let s = self.fmt_expr_child(stk, recv, indent, Mode::Flat).await;
        paren_if(dot_recv_parens(&recv.node), s)
    }

    // A call head in flat form: either `f(args)` or the restored `recv.f(rest)`.
    pub(super) async fn fmt_call_flat_step(
        &self,
        stk: &mut Stk,
        f: &S<Expr>,
        args: &[S<Expr>],
        indent: usize,
    ) -> String {
        if let Some(s) = self.fmt_interp_child(stk, f, args).await {
            return s;
        }
        if let Some(s) = self.fmt_state_stmt_step(stk, f, args).await {
            return s;
        }
        let flat_args = async |stk: &mut Stk, xs: &[S<Expr>]| -> Vec<String> {
            worklist::map(xs.iter(), async |a| {
                self.fmt_expr_child(stk, a, indent, Mode::Flat).await
            })
            .await
        };
        match call_shape(f, args) {
            CallShape::Path(lit) => lit,
            CallShape::Recv(recv) => {
                format!(
                    "{}{}",
                    self.fmt_dot_recv_step(stk, recv, indent).await,
                    kw::QUESTION
                )
            }
            CallShape::Dot((name, recv, rest)) => format!(
                "{}.{name}({})",
                self.fmt_dot_recv_step(stk, recv, indent).await,
                flat_args(stk, rest).await.join(", ")
            ),
            CallShape::Inst(inner, names, args) => {
                let inner_s = paren_if(
                    callee_parens(&inner.node),
                    self.fmt_expr_child(stk, inner, indent, Mode::Flat).await,
                );
                let using = format!("{} {}", kw::USING, names.join(", "));
                if args.is_empty() {
                    format!("{inner_s}({using})")
                } else {
                    format!(
                        "{inner_s}({}, {using})",
                        flat_args(stk, args).await.join(", ")
                    )
                }
            }
            CallShape::Plain(f, args) => {
                let f_s = paren_if(
                    callee_parens(&f.node),
                    self.fmt_expr_child(stk, f, indent, Mode::Flat).await,
                );
                format!("{f_s}({})", flat_args(stk, args).await.join(", "))
            }
        }
    }

    // One offside block: a let chain printed as indented statements. `from` is the
    // byte offset of the block opener, so comments between it and the first
    // statement (and between any two statements) re-emit at the block's indent.
    pub(super) fn fmt_block(&self, e: &S<Expr>, indent: usize, from: usize) -> String {
        Stack::new()
            .enter(|stk| self.fmt_block_step(stk, e, indent, from))
            .finish()
    }
    pub(super) async fn fmt_block_child(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        indent: usize,
        from: usize,
    ) -> String {
        stk.descend(|stk| self.fmt_block_step(stk, e, indent, from))
            .await
    }
    pub(super) async fn fmt_block_step(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        indent: usize,
        from: usize,
    ) -> String {
        let mut lines: Vec<String> = Vec::new();
        let mut prev = from;
        let mut cur = e;
        // Each statement re-emits with the comments recorded since the previous one
        // ended. Every continuation begins at `cur.span.start`, so trivia placement
        // is uniform and lives only here; the stepper renders the bare statement.
        while let Some(step) = self.block_step_step(stk, cur, indent).await {
            let lead = self.lead_comments(prev, cur.span.start, indent);
            let single_line = !step.rendered.contains('\n');
            let mut rendered = if lead.is_empty() {
                step.rendered
            } else {
                format!("{lead}{}", step.rendered)
            };
            prev = step.prev;
            // Keep a same-line trailing comment on the statement it follows rather
            // than relocating it onto its own line above the next statement.
            if single_line {
                if let Some((text, end)) = self.trailing_comment(prev) {
                    rendered.push_str("  ");
                    rendered.push_str(text);
                    prev = end;
                }
            }
            lines.push(rendered);
            cur = step.next;
            // The sentinel marks an ill-formed trailing `with`. Nothing follows.
            if matches!(&cur.node, Expr::Marker(Marker::With)) {
                return lines.join("\n");
            }
        }
        let lead = self.lead_comments(prev, cur.span.start, indent);
        let tail = format!(
            "{}{}",
            INDENT.repeat(indent),
            self.fmt_stmt_child(stk, cur, indent).await
        );
        lines.push(if lead.is_empty() {
            tail
        } else {
            format!("{lead}{tail}")
        });
        lines.join("\n")
    }

    async fn block_step_step<'a>(
        &self,
        stk: &mut Stk,
        cur: &'a S<Expr>,
        indent: usize,
    ) -> Option<BlockStep<'a>> {
        let ind = INDENT.repeat(indent);
        let last_arm_end = |body: &'a S<Expr>, arms: &'a [HandlerArm]| {
            arms.last()
                .map_or(body.span.start, |a| arm_body(a).span.end)
        };
        let (rendered, prev, next) = match &cur.node {
            Expr::Let(x, v, b) => {
                let s = if x == "_" {
                    format!("{ind}{}", self.fmt_stmt_child(stk, v, indent).await)
                } else {
                    self.fmt_let_line_step(stk, x, v, indent, cur.span.start)
                        .await
                };
                (s, v.span.end, b.as_ref())
            }
            Expr::Sugar(Sugar::VarDecl(x, v, b)) => {
                // `var x : T := e` parses with the annotation riding the
                // initializer as a synth `Ann`; print the slot back. A
                // hand-written `(e : T)` initializer is non-synth and keeps
                // its inline spelling.
                let (ann, init) = match &v.node {
                    Expr::Ann(inner, ty) if v.synth => {
                        (format!(" : {}", fmt_ty(ty)), inner.as_ref())
                    }
                    _ => (String::new(), v.as_ref()),
                };
                (
                    format!(
                        "{ind}{} {x}{ann} {} {}",
                        kw::VAR,
                        kw::COLON_EQ,
                        self.fmt_expr_child(stk, init, indent, Mode::Flat).await
                    ),
                    v.span.end,
                    b.as_ref(),
                )
            }
            Expr::Call(f, args) if is_with_call(args) => {
                let (last, init) = args.split_last()?;
                let Expr::Lam(ps, body) = &last.node else {
                    return None;
                };
                let head = self.fmt_call_flat_step(stk, f, init, indent).await;
                let bind = ps
                    .first()
                    .map_or(String::new(), |p| format!("{} {} ", p.name, kw::LARROW));
                (
                    format!("{ind}{} {bind}{head}", kw::WITH),
                    body.span.start,
                    body.as_ref(),
                )
            }
            Expr::Handle(body, arms, _) if cur.synth => (
                format!(
                    "{ind}{} {}\n{}",
                    kw::WITH,
                    kw::HANDLER,
                    self.fmt_handler_arms_step(stk, arms, indent + 1, cur.span.start)
                        .await
                ),
                last_arm_end(body, arms),
                body.as_ref(),
            ),
            Expr::Sugar(Sugar::NamedHandle(f, body, arms)) => (
                format!(
                    "{ind}{} {f} {} {}\n{}",
                    kw::WITH,
                    kw::LARROW,
                    kw::HANDLER,
                    self.fmt_handler_arms_step(stk, arms, indent + 1, cur.span.start)
                        .await
                ),
                last_arm_end(body, arms),
                body.as_ref(),
            ),
            // Pattern lets, early-return bindings, and `?` statements desugar to
            // matches carrying the synthetic marker. One arm restores
            // `let pat =`; of the two-arm shapes, a wildcard fallback arm
            // restores `let pat = v else fb` and the rest restore `?`, whose
            // fallback arm is always an `Err` constructor.
            Expr::Match(s, arms) if cur.synth && arms.len() == 1 => (
                self.fmt_let_line_step(
                    stk,
                    &fmt_pat_inline(self, &arms[0].pat),
                    s,
                    indent,
                    cur.span.start,
                )
                .await,
                arms[0].body.span.start,
                &arms[0].body,
            ),
            Expr::Match(s, arms)
                if cur.synth && arms.len() == 2 && matches!(arms[1].pat.node, Pattern::Wild) =>
            {
                (
                    self.fmt_let_else_line_step(
                        stk,
                        &fmt_pat_inline(self, &arms[0].pat),
                        s,
                        &arms[1].body,
                        indent,
                        cur.span.start,
                    )
                    .await,
                    arms[1].body.span.end,
                    &arms[0].body,
                )
            }
            Expr::Match(s, arms) if cur.synth && arms.len() == 2 => {
                let v = self.fmt_expr_child(stk, s, indent, Mode::Flat).await;
                let binder = match &arms[0].pat.node {
                    Pattern::Ctor(_, subs) => {
                        subs.first().filter(|p| !matches!(&p.node, Pattern::Wild))
                    }
                    _ => None,
                };
                let s = binder.map_or_else(
                    || format!("{ind}{v}{}", kw::QUESTION),
                    |p| {
                        format!(
                            "{ind}{} {} = {v}{}",
                            kw::LET,
                            fmt_pat_inline(self, p),
                            kw::QUESTION
                        )
                    },
                );
                (s, arms[0].body.span.start, &arms[0].body)
            }
            _ => return None,
        };
        Some(BlockStep {
            rendered,
            prev,
            next,
        })
    }

    // A call whose last argument is a lambda prints as a trailing block:
    // `f(args) fn(x)` followed by the body as an offside block.
    pub(super) async fn fmt_trailing_step(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        indent: usize,
    ) -> Option<String> {
        let Expr::Call(f, args) = &e.node else {
            return None;
        };
        let (last, init) = args.split_last()?;
        let Expr::Lam(ps, body) = &last.node else {
            return None;
        };
        // A dot call whose only argument is the block keeps the parenless shape.
        let head = match dot_parts(f, init) {
            Some((name, recv, [])) => {
                format!("{}.{name}", self.fmt_dot_recv_step(stk, recv, indent).await)
            }
            _ => self.fmt_call_flat_step(stk, f, init, indent).await,
        };
        let params = if ps.is_empty() {
            String::new()
        } else {
            let ps: Vec<String> =
                worklist::map(ps.iter(), async |p| self.fmt_param_child(stk, p).await).await;
            format!("({})", ps.join(", "))
        };
        Some(format!(
            "{head} {}{params}\n{}",
            kw::FN,
            self.fmt_block_child(stk, body, indent + 1, last.span.start)
                .await
        ))
    }

    // An `if`/`elif` chain whose final branch is `()` prints in statement
    // position without the `else`, the open form it parsed from.
    pub(super) async fn fmt_open_if_step(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        indent: usize,
    ) -> Option<String> {
        let mut arms = Vec::new();
        let mut cur = e;
        while let Expr::If(c, t, el) = &cur.node {
            arms.push((c, t));
            cur = el;
        }
        if arms.is_empty() || !matches!(cur.node, Expr::Unit) {
            return None;
        }
        let key = |i: usize| if i == 0 { kw::IF } else { kw::ELIF };
        let ind = INDENT.repeat(indent);
        let parts: Vec<String> = worklist::map(arms.iter().enumerate(), async |(i, (c, t))| {
            let lead = if i == 0 { String::new() } else { ind.clone() };
            format!(
                "{lead}{} {} {}\n{}",
                key(i),
                self.fmt_head_child(stk, c, indent).await,
                kw::THEN,
                self.fmt_block_child(stk, t, indent + 1, c.span.end).await
            )
        })
        .await;
        Some(parts.join("\n"))
    }

    pub(super) async fn fmt_handler_arms_step(
        &self,
        stk: &mut Stk,
        arms: &[HandlerArm],
        indent: usize,
        from: usize,
    ) -> String {
        let ind = INDENT.repeat(indent);
        // Handler arms carry no head span, so a comment above an arm is recovered
        // from the gap between the previous arm's body and this arm's body. The
        // first arm reaches back to the block opener.
        let mut prev = from;
        let mut arm_strs: Vec<(bool, String)> = Vec::with_capacity(arms.len());
        for arm in arms {
            let body = arm_body(arm);
            let head = arm_head(arm, &ind);
            let lead = self.lead_comments(prev, body.span.start, indent);
            let rendered = format!(
                "{head}{}",
                self.fmt_arm_body_step(stk, body, indent, text_width(&head), body.span.start)
                    .await
            );
            arm_strs.push((
                matches!(arm, HandlerArm::Finally(_)),
                format!("{lead}{rendered}"),
            ));
            prev = body.span.end;
        }
        // The parser accepts the cleanup clause anywhere among the arms; it
        // prints last, with its comments, so a handler has one canonical form.
        arm_strs.sort_by_key(|(cleanup, _)| *cleanup);
        arm_strs
            .into_iter()
            .map(|(_, arm)| arm)
            .collect::<Vec<_>>()
            .join("\n")
    }
}
