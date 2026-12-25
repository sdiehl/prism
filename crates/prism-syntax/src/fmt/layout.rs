use super::block::{arm_body, arm_head};
use super::breaks::{forces_break, wants_break};
use super::call::paren_if;
use super::inline::as_compound_assign;
use super::ops::{needs_paren_at, Level};
use super::pat::fmt_pat;
use super::{
    fits_at, indent_col, text_width, Arm, CatchArm, Expr, Fmt, HandlerArm, Mode, Qualifier, Sugar,
    ARM_BODY_GAP, HEAD_FRAMING_RESERVE, INDENT, S,
};
use crate::ast::HandlerMode;
use crate::kw;
use prism_common::worklist::{self, Descend, Stack, Stk};

impl Fmt<'_> {
    pub(super) fn fmt_expr(&self, e: &S<Expr>, indent: usize, mode: Mode) -> String {
        Stack::new()
            .enter(|stk| self.fmt_expr_step(stk, e, indent, mode))
            .finish()
    }
    pub(super) async fn fmt_expr_child(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        indent: usize,
        mode: Mode,
    ) -> String {
        stk.descend(|stk| self.fmt_expr_step(stk, e, indent, mode))
            .await
    }
    pub(super) async fn fmt_expr_step(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        indent: usize,
        mode: Mode,
    ) -> String {
        if !wants_break(&e.node) {
            if let Some(s) = self.fmt_expr_inline_child(stk, e, mode).await {
                if fits_at(indent_col(indent), &s) {
                    return s;
                }
            }
        }
        self.fmt_expr_break_child(stk, e, indent, mode).await
    }

    // Heads (if conditions, match scrutinees, handle bodies) sit before a layout
    // opener, so a multi-line head must be parenthesized to suppress layout.
    pub(super) async fn fmt_head_child(&self, stk: &mut Stk, e: &S<Expr>, indent: usize) -> String {
        stk.descend(|stk| self.fmt_head_step(stk, e, indent)).await
    }
    pub(super) async fn fmt_head_step(&self, stk: &mut Stk, e: &S<Expr>, indent: usize) -> String {
        if !wants_break(&e.node) {
            if let Some(s) = self.fmt_expr_inline_child(stk, e, Mode::Flat).await {
                if fits_at(indent_col(indent) + HEAD_FRAMING_RESERVE, &s) {
                    return s;
                }
            }
        }
        format!(
            "({})",
            self.fmt_expr_break_child(stk, e, indent + 1, Mode::Flat)
                .await
        )
    }

    // `from` is the offset just past the arm's `=>`, so a comment on the line
    // below the arrow re-emits as the body's leading comment.
    pub(super) async fn fmt_arm_body_step(
        &self,
        stk: &mut Stk,
        b: &S<Expr>,
        indent: usize,
        used: usize,
        from: usize,
    ) -> String {
        if !forces_break(b) && !self.has_comments(from, b.span.end) {
            if let Some(s) = self.fmt_expr_inline_child(stk, b, Mode::Layout).await {
                if fits_at(used + ARM_BODY_GAP, &s) {
                    return format!(" {s}");
                }
            }
        }
        format!("\n{}", self.fmt_block_child(stk, b, indent + 1, from).await)
    }

    pub(super) async fn fmt_guard_step(&self, stk: &mut Stk, a: &Arm, indent: usize) -> String {
        if let Some(g) = a.guard.as_ref() {
            format!(
                " {} {}",
                kw::IF,
                match self.fmt_expr_inline_child(stk, g, Mode::Flat).await {
                    Some(text) => text,
                    None => self.fmt_expr_child(stk, g, indent, Mode::Flat).await,
                }
            )
        } else {
            String::new()
        }
    }

    pub(super) fn fmt_expr_break(&self, e: &S<Expr>, indent: usize, mode: Mode) -> String {
        Stack::new()
            .enter(|stk| self.fmt_expr_break_step(stk, e, indent, mode))
            .finish()
    }
    pub(super) async fn fmt_expr_break_child(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        indent: usize,
        mode: Mode,
    ) -> String {
        stk.descend(|stk| self.fmt_expr_break_step(stk, e, indent, mode))
            .await
    }
    pub(super) async fn fmt_expr_break_step(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        indent: usize,
        mode: Mode,
    ) -> String {
        match (&e.node, mode) {
            (Expr::Match(scrut, arms), Mode::Layout) => {
                self.fmt_match_layout_step(stk, scrut, arms, indent).await
            }
            (Expr::Match(s, arms), _) => self.fmt_match_flat_step(stk, s, arms, indent, mode).await,
            (Expr::If(c, t, el), Mode::Layout) => {
                self.fmt_if_layout_step(stk, c, t, el, indent).await
            }
            (Expr::If(c, t, el), _) => self.fmt_if_flat_step(stk, c, t, el, indent, mode).await,
            (Expr::Let(..), Mode::Layout) => {
                format!(
                    "({})",
                    self.fmt_expr_child(stk, e, indent + 1, Mode::Flat).await
                )
            }
            (Expr::Let(x, v, b), _) => self.fmt_let_break_step(stk, x, v, b, indent, mode).await,
            (Expr::Pipe(x, f), _) => match self
                .render_expr_step(stk, e, indent * INDENT.len(), indent * INDENT.len())
                .await
            {
                Some(formatted) => formatted,
                None => self.fmt_pipe_break_step(stk, x, f, indent, mode).await,
            },
            // A flat call drops comments sitting between its arguments; when any
            // are present, reproduce the call from source so they survive.
            (Expr::Call(f, args), _) if self.has_comments(f.span.end, e.span.end) => {
                self.verbatim(e.span.start, e.span.end)
            }
            (Expr::Call(f, args), _) => match self
                .render_expr_step(stk, e, indent * INDENT.len(), indent * INDENT.len())
                .await
            {
                Some(formatted) => formatted,
                None => self.fmt_call_flat_step(stk, f, args, indent).await,
            },
            // Operator chains and collection literals break through the document
            // engine (one operand/element per line); the inline printer's flat
            // form is the fallback when a comment forces verbatim reprint.
            (Expr::Bin(..) | Expr::List(..) | Expr::Tuple(..), _) => match self
                .render_expr_step(stk, e, indent * INDENT.len(), indent * INDENT.len())
                .await
            {
                Some(formatted) => formatted,
                None => self
                    .fmt_expr_inline_child(stk, e, Mode::Flat)
                    .await
                    .unwrap_or_else(|| self.verbatim(e.span.start, e.span.end)),
            },
            // A lambda over a `handle` or `try`: the head on this line, the
            // body offside beneath it, deeper than the lambda.
            (Expr::Lam(ps, body), Mode::Layout) if !e.synth && Self::offside_body(body) => {
                format!(
                    "{}\n{}",
                    self.fmt_lam_head_step(stk, ps).await,
                    self.fmt_block_child(stk, body, indent + 1, body.span.start)
                        .await
                )
            }
            (Expr::Handle(body, arms, HandlerMode::Partial), Mode::Layout) => {
                // The offside preprocessor opens a handler block directly after
                // `with`; the intervening `partial` marker therefore requires
                // explicit braces to remain parser-stable.
                self.fmt_handle_flat_step(
                    stk,
                    body,
                    arms,
                    HandlerMode::Partial,
                    indent,
                    Mode::Layout,
                )
                .await
            }
            (Expr::Handle(body, arms, handler_mode), Mode::Layout) => {
                self.fmt_handle_layout_step(stk, body, arms, *handler_mode, indent)
                    .await
            }
            (Expr::Sugar(Sugar::TryCatch(body, arms)), Mode::Layout) => {
                self.fmt_trycatch_layout_step(stk, e, body, arms, indent)
                    .await
            }
            (Expr::Sugar(Sugar::For(x, s, quals, body)), Mode::Layout) => {
                self.fmt_for_layout_step(stk, x, s, quals, body, indent)
                    .await
            }
            (Expr::Sugar(Sugar::Transact(body, fallback)), Mode::Layout) => {
                self.fmt_transact_layout_step(stk, e, body, fallback, indent)
                    .await
            }
            (Expr::Sugar(Sugar::Probe(name, body)), Mode::Layout) => format!(
                "{} {name:?} {}\n{}",
                kw::PROBE,
                kw::DO,
                self.fmt_block_child(stk, body, indent + 1, body.span.start)
                    .await
            ),
            (Expr::Sugar(Sugar::While(cond, body)), Mode::Layout) => {
                self.fmt_while_layout_step(stk, cond.as_deref(), body, indent)
                    .await
            }
            (Expr::Sugar(Sugar::VarDecl(..) | Sugar::NamedHandle(..)), _) => self
                .fmt_block_child(stk, e, indent, e.span.start)
                .await
                .trim_start()
                .to_string(),
            (Expr::Sugar(Sugar::Assign(x, v)), _) => {
                match self.fmt_path_assign_step(stk, x, v).await {
                    Some(formatted) => formatted,
                    None => {
                        if let Some((op, rhs)) = as_compound_assign(x, v) {
                            format!(
                                "{x} {}= {}",
                                op.spelling(),
                                self.fmt_expr_child(stk, rhs, indent, Mode::Flat).await
                            )
                        } else {
                            format!(
                                "{x} {} {}",
                                kw::COLON_EQ,
                                self.fmt_expr_child(stk, v, indent, Mode::Flat).await
                            )
                        }
                    }
                }
            }
            (Expr::Handle(body, arms, handler_mode), _) => {
                self.fmt_handle_flat_step(stk, body, arms, *handler_mode, indent, mode)
                    .await
            }
            // A record literal too long for one line stacks one field per line,
            // brace-delimited (so layout is suppressed and it reparses), the
            // closing brace back at the record's own column.
            (Expr::RecordCreate(name, fields), _) => {
                self.fmt_record_break_step(stk, name, None, fields, indent)
                    .await
            }
            (Expr::RecordUpdate(base, name, fields), _) => {
                self.fmt_record_break_step(stk, name, Some(base), fields, indent)
                    .await
            }
            (Expr::RecordUpdatePath(base, ups), _) => {
                self.fmt_path_update_break_step(stk, e, base, ups, indent)
                    .await
            }
            _ => self
                .fmt_expr_inline_child(stk, e, Mode::Flat)
                .await
                .unwrap_or_else(|| self.verbatim(e.span.start, e.span.end)),
        }
    }

    async fn fmt_match_layout_step(
        &self,
        stk: &mut Stk,
        scrut: &S<Expr>,
        arms: &[Arm],
        indent: usize,
    ) -> String {
        let s = self.fmt_head_child(stk, scrut, indent).await;
        // A comment above an arm sits between the previous arm's body and this
        // arm's pattern. The first arm's runs from the scrutinee end.
        let mut prev = scrut.span.end;
        let mut arm_strs: Vec<String> = Vec::with_capacity(arms.len());
        for a in arms {
            let lead = self.lead_comments(prev, a.pat.span.start, indent + 1);
            let head = format!(
                "{}{}{} {}",
                INDENT.repeat(indent + 1),
                fmt_pat(self, &a.pat, indent + 1),
                self.fmt_guard_step(stk, a, indent + 1).await,
                kw::FAT_ARROW
            );
            let from = a.guard.as_ref().map_or(a.pat.span.end, |g| g.span.end);
            let body = self
                .fmt_arm_body_step(stk, &a.body, indent + 1, text_width(&head), from)
                .await;
            arm_strs.push(format!("{lead}{head}{body}"));
            prev = a.body.span.end;
        }
        format!("{} {s} {}\n{}", kw::MATCH, kw::OF, arm_strs.join("\n"))
    }

    async fn fmt_match_flat_step(
        &self,
        stk: &mut Stk,
        s: &S<Expr>,
        arms: &[Arm],
        indent: usize,
        mode: Mode,
    ) -> String {
        let ind = INDENT.repeat(indent);
        let ind1 = INDENT.repeat(indent + 1);
        let s = match self.fmt_expr_inline_child(stk, s, mode).await {
            Some(formatted) => formatted,
            None => self.fmt_expr_child(stk, s, indent, mode).await,
        };
        let n = arms.len();
        let arm_strs: Vec<String> = worklist::map(arms.iter().enumerate(), async |(i, a)| {
            let is_last = i + 1 == n;
            let trail = if is_last { "" } else { "," };
            let p = format!(
                "{}{}",
                fmt_pat(self, &a.pat, indent + 1),
                self.fmt_guard_step(stk, a, indent + 1).await
            );
            let b_inline = self.fmt_expr_inline_child(stk, &a.body, mode).await;
            if let Some(ref b) = b_inline {
                let one_line = format!("{p} {} {b}", kw::FAT_ARROW);
                if fits_at(text_width(&ind1) + text_width(trail), &one_line) {
                    return format!("{ind1}{one_line}{trail}");
                }
            }
            let ind2 = INDENT.repeat(indent + 2);
            if let Some(ref b) = b_inline {
                if fits_at(text_width(&ind2) + text_width(trail), b) {
                    return format!("{ind1}{p} {}\n{ind2}{b}{trail}", kw::FAT_ARROW);
                }
            }
            // Full break. The trailing comma stays on the closing token's line.
            let b_break = self
                .fmt_expr_break_child(stk, &a.body, indent + 2, mode)
                .await;
            format!("{ind1}{p} {}\n{ind2}{b_break}{trail}", kw::FAT_ARROW)
        })
        .await;
        format!(
            "{} {s} {} {{\n{}\n{ind}}}",
            kw::MATCH,
            kw::OF,
            arm_strs.join("\n")
        )
    }

    async fn fmt_if_layout_step(
        &self,
        stk: &mut Stk,
        c: &S<Expr>,
        t: &S<Expr>,
        el: &S<Expr>,
        indent: usize,
    ) -> String {
        let ind = INDENT.repeat(indent);
        let mut parts = vec![format!(
            "{} {} {}\n{}",
            kw::IF,
            self.fmt_head_child(stk, c, indent).await,
            kw::THEN,
            self.fmt_block_child(stk, t, indent + 1, c.span.end).await
        )];
        // The `else` body's leading comments sit past the last `then` block.
        let mut last_then = t.span.end;
        let mut cur = el;
        while let Expr::If(c2, t2, e2) = &cur.node {
            parts.push(format!(
                "{ind}{} {} {}\n{}",
                kw::ELIF,
                self.fmt_head_child(stk, c2, indent).await,
                kw::THEN,
                self.fmt_block_child(stk, t2, indent + 1, c2.span.end).await
            ));
            last_then = t2.span.end;
            cur = e2;
        }
        parts.push(format!(
            "{ind}{}\n{}",
            kw::ELSE,
            self.fmt_block_child(stk, cur, indent + 1, last_then).await
        ));
        parts.join("\n")
    }

    async fn fmt_if_flat_step(
        &self,
        stk: &mut Stk,
        c: &S<Expr>,
        t: &S<Expr>,
        el: &S<Expr>,
        indent: usize,
        mode: Mode,
    ) -> String {
        let ind1 = INDENT.repeat(indent + 1);
        let c = match self.fmt_expr_inline_child(stk, c, mode).await {
            Some(formatted) => formatted,
            None => self.fmt_expr_child(stk, c, indent, mode).await,
        };
        let t = self.fmt_expr_child(stk, t, indent + 1, mode).await;
        let el = self.fmt_expr_child(stk, el, indent + 1, mode).await;
        format!(
            "{} {c}\n{ind1}{} {t}\n{ind1}{} {el}",
            kw::IF,
            kw::THEN,
            kw::ELSE
        )
    }

    async fn fmt_let_break_step(
        &self,
        stk: &mut Stk,
        x: &str,
        v: &S<Expr>,
        b: &S<Expr>,
        indent: usize,
        mode: Mode,
    ) -> String {
        let ind = INDENT.repeat(indent);
        let v = self.fmt_expr_child(stk, v, indent, mode).await;
        let b = self.fmt_expr_child(stk, b, indent, mode).await;
        format!("{} {x} = {v} {}\n{ind}{b}", kw::LET, kw::IN)
    }

    async fn fmt_pipe_break_step(
        &self,
        stk: &mut Stk,
        x: &S<Expr>,
        f: &S<Expr>,
        indent: usize,
        mode: Mode,
    ) -> String {
        let ind = INDENT.repeat(indent);
        let x_s = if mode == Mode::Layout && matches!(x.node, Expr::Let(..)) {
            format!(
                "({})",
                self.fmt_expr_child(stk, x, indent + 1, Mode::Flat).await
            )
        } else {
            let s = self.fmt_expr_child(stk, x, indent, mode).await;
            paren_if(needs_paren_at(&x.node, Level::Pipe), s)
        };
        let f_s = match self.fmt_expr_inline_child(stk, f, Mode::Flat).await {
            Some(formatted) => formatted,
            None => self.fmt_expr_child(stk, f, indent + 1, Mode::Flat).await,
        };
        let f_s = paren_if(needs_paren_at(&f.node, Level::Compose), f_s);
        format!("{x_s}\n{ind}  {} {f_s}", kw::PIPE_RIGHT)
    }

    async fn fmt_handle_layout_step(
        &self,
        stk: &mut Stk,
        body: &S<Expr>,
        arms: &[HandlerArm],
        handler_mode: HandlerMode,
        indent: usize,
    ) -> String {
        let body_s = self.fmt_head_child(stk, body, indent).await;
        let marker = match handler_mode {
            HandlerMode::Exhaustive => "",
            HandlerMode::Partial => kw::PARTIAL,
        };
        format!(
            "{} {body_s} {}{}{}\n{}",
            kw::HANDLE,
            kw::WITH,
            if marker.is_empty() { "" } else { " " },
            marker,
            self.fmt_handler_arms_step(stk, arms, indent + 1, body.span.end)
                .await
        )
    }

    async fn fmt_trycatch_layout_step(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        body: &S<Expr>,
        arms: &[CatchArm],
        indent: usize,
    ) -> String {
        let ind = INDENT.repeat(indent);
        let ind1 = INDENT.repeat(indent + 1);
        // A comment above a catch arm sits between the previous arm (or the try
        // body) and this arm. Each carries its own span.
        let mut prev = body.span.end;
        let mut arm_strs: Vec<String> = Vec::with_capacity(arms.len());
        for a in arms {
            let lead = self.lead_comments(prev, a.span.start, indent + 1);
            let head = if a.binders.is_empty() {
                format!("{ind1}{} {}", a.name, kw::FAT_ARROW)
            } else {
                format!(
                    "{ind1}{}({}) {}",
                    a.name,
                    a.binders.join(", "),
                    kw::FAT_ARROW
                )
            };
            let arm_body = self
                .fmt_arm_body_step(
                    stk,
                    &a.body,
                    indent + 1,
                    text_width(&head),
                    a.body.span.start,
                )
                .await;
            arm_strs.push(format!("{lead}{head}{arm_body}"));
            prev = a.body.span.end;
        }
        format!(
            "{}\n{}\n{ind}{}\n{}",
            kw::TRY,
            self.fmt_block_child(stk, body, indent + 1, e.span.start)
                .await,
            kw::CATCH,
            arm_strs.join("\n")
        )
    }

    async fn fmt_for_layout_step(
        &self,
        stk: &mut Stk,
        x: &str,
        s: &S<Expr>,
        quals: &[Qualifier],
        body: &S<Expr>,
        indent: usize,
    ) -> String {
        // Each qualifier reads on its own line, indented under the source. `do`
        // closes the header and the body follows as an offside block.
        let s_s = self.fmt_head_child(stk, s, indent).await;
        let qi = INDENT.repeat(indent + 2);
        let mut parts = vec![format!("{} {x} {} {s_s}", kw::FOR, kw::IN)];
        for q in quals {
            parts.push(format!(
                "{qi}{}",
                self.fmt_qual_child(stk, q, indent + 2).await
            ));
        }
        // The body's leading comments sit past the header (the last qualifier, or
        // the source when there are none).
        let from = quals.last().map_or(s.span.end, |q| match q {
            Qualifier::Guard(g) => g.span.end,
            Qualifier::Bind(_, e) => e.span.end,
        });
        format!(
            "{} {}\n{}",
            parts.join(",\n"),
            kw::DO,
            self.fmt_block_child(stk, body, indent + 1, from).await
        )
    }

    // `while cond do <block>` / `loop <block>`: the header closes (`do` for
    // `while`, nothing for `loop`) and the body follows as an offside block.
    async fn fmt_while_layout_step(
        &self,
        stk: &mut Stk,
        cond: Option<&S<Expr>>,
        body: &S<Expr>,
        indent: usize,
    ) -> String {
        let (header, from) = if let Some(c) = cond {
            (
                format!(
                    "{} {} {}",
                    kw::WHILE,
                    self.fmt_head_child(stk, c, indent).await,
                    kw::DO
                ),
                c.span.end,
            )
        } else {
            (kw::LOOP.to_string(), body.span.start)
        };
        format!(
            "{header}\n{}",
            self.fmt_block_child(stk, body, indent + 1, from).await
        )
    }

    async fn fmt_handle_flat_step(
        &self,
        stk: &mut Stk,
        body: &S<Expr>,
        arms: &[HandlerArm],
        handler_mode: HandlerMode,
        indent: usize,
        mode: Mode,
    ) -> String {
        let ind = INDENT.repeat(indent);
        let ind1 = INDENT.repeat(indent + 1);
        let body_s = self.fmt_expr_child(stk, body, indent, mode).await;
        let arm_strs: Vec<String> = worklist::map(arms.iter(), async |arm| {
            format!(
                "{} {}",
                arm_head(arm, &ind1),
                self.fmt_expr_child(stk, arm_body(arm), indent + 1, mode)
                    .await
            )
        })
        .await;
        let marker = match handler_mode {
            HandlerMode::Exhaustive => "",
            HandlerMode::Partial => kw::PARTIAL,
        };
        format!(
            "{} {body_s} {}{}{} {{\n{}\n{ind}}}",
            kw::HANDLE,
            kw::WITH,
            if marker.is_empty() { "" } else { " " },
            marker,
            arm_strs.join(",\n")
        )
    }
}
