use super::breaks::{block_trailing_call, forces_break};
use super::{fits_at, indent_col, text_width, Expr, Fmt, Mode, Sugar, INDENT, S};
use crate::kw;
use prism_common::worklist::{self, Descend, Stk};

impl Fmt<'_> {
    pub(super) async fn fmt_stmt_child(&self, stk: &mut Stk, e: &S<Expr>, indent: usize) -> String {
        stk.descend(|stk| self.fmt_stmt_step(stk, e, indent)).await
    }
    pub(super) async fn fmt_stmt_step(&self, stk: &mut Stk, e: &S<Expr>, indent: usize) -> String {
        if let Some(s) = self.fmt_open_if_step(stk, e, indent).await {
            return s;
        }
        if !block_trailing_call(e)
            && !forces_break(e)
            && !self.has_comments(e.span.start, e.span.end)
        {
            if let Some(s) = self.fmt_expr_inline_child(stk, e, Mode::Layout).await {
                if fits_at(indent_col(indent), &s) {
                    return s;
                }
            }
        }
        if let Some(s) = self.fmt_trailing_step(stk, e, indent).await {
            return s;
        }
        if matches!(e.node, Expr::Let(..)) {
            return format!(
                "({})",
                self.fmt_expr_child(stk, e, indent + 1, Mode::Flat).await
            );
        }
        self.fmt_expr_break_child(stk, e, indent, Mode::Layout)
            .await
    }

    // `\(params) ->`, the head a block-bodied lambda opens its body under.
    pub(super) async fn fmt_lam_head_step(
        &self,
        stk: &mut Stk,
        ps: &[crate::ast::Param],
    ) -> String {
        let ps: Vec<_> =
            worklist::map(ps.iter(), async |p| self.fmt_param_child(stk, p).await).await;
        format!("{}({}) {}", kw::LAMBDA, ps.join(", "), kw::ARROW)
    }

    // A lambda body that only lays out offside. Other bodies keep their
    // flat or source form, since a lambda body cannot be a statement block.
    pub(super) const fn offside_body(body: &S<Expr>) -> bool {
        matches!(
            body.node,
            Expr::Handle(..) | Expr::Sugar(Sugar::TryCatch(..))
        )
    }

    pub(super) async fn fmt_let_line_step(
        &self,
        stk: &mut Stk,
        name: &str,
        value: &S<Expr>,
        indent: usize,
        from: usize,
    ) -> String {
        let ind = INDENT.repeat(indent);
        let head = format!("{ind}{} {name} = ", kw::LET);
        let breakable = !self.has_comments(from, value.span.end) && !forces_break(value);
        if breakable {
            if let Some(inline) = self.fmt_expr_inline_child(stk, value, Mode::Layout).await {
                if fits_at(text_width(&head), &inline) {
                    return format!("{head}{inline}");
                }
                let inner = INDENT.repeat(indent + 1);
                if fits_at(text_width(&inner), &inline) {
                    return format!("{ind}{} {name} =\n{inner}{inline}", kw::LET);
                }
            }
            // `try`/`catch` and `handle` have no mid-width form: the document
            // engine carries them as unbreakable flat text, so past the inline
            // width they lay out offside, matching their statement-position
            // rendering.
            if matches!(
                value.node,
                Expr::Handle(..) | Expr::Sugar(Sugar::TryCatch(..))
            ) {
                return format!(
                    "{ind}{} {name} =\n{}",
                    kw::LET,
                    self.fmt_block_child(stk, value, indent + 1, from).await
                );
            }
            // A lambda over one of those keeps its head on the binding line and
            // lays its body out offside, one level below the binding.
            if let Expr::Lam(ps, body) = &value.node {
                if !value.synth && Self::offside_body(body) {
                    return format!(
                        "{head}{}\n{}",
                        self.fmt_lam_head_step(stk, ps).await,
                        self.fmt_block_child(stk, body, indent + 1, body.span.start)
                            .await
                    );
                }
            }
            if let Some(broken) = self
                .render_expr_step(stk, value, text_width(&ind), text_width(&head))
                .await
            {
                return format!("{head}{broken}");
            }
        }
        format!(
            "{ind}{} {name} =\n{}",
            kw::LET,
            self.fmt_block_child(stk, value, indent + 1, from).await
        )
    }

    // `let pat = value else fallback`: the binding line, then the value the
    // block takes when the pattern does not match. Both share the binding's
    // line when they fit; otherwise the fallback lays out offside under its own
    // `else`, the shape `transact` already uses for the same keyword.
    pub(super) async fn fmt_let_else_line_step(
        &self,
        stk: &mut Stk,
        name: &str,
        value: &S<Expr>,
        fallback: &S<Expr>,
        indent: usize,
        from: usize,
    ) -> String {
        let ind = INDENT.repeat(indent);
        let head = self.fmt_let_line_step(stk, name, value, indent, from).await;
        let breakable = !head.contains('\n')
            && !self.has_comments(value.span.end, fallback.span.end)
            && !forces_break(fallback);
        if breakable {
            if let Some(inline) = self
                .fmt_expr_inline_child(stk, fallback, Mode::Layout)
                .await
            {
                let prefix = format!("{head} {} ", kw::ELSE);
                if fits_at(text_width(&prefix), &inline) {
                    return format!("{prefix}{inline}");
                }
            }
        }
        format!(
            "{head}\n{ind}{}\n{}",
            kw::ELSE,
            self.fmt_block_child(stk, fallback, indent + 1, value.span.end)
                .await
        )
    }

    pub(super) async fn fmt_transact_layout_step(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        body: &S<Expr>,
        fallback: &S<Expr>,
        indent: usize,
    ) -> String {
        let ind = INDENT.repeat(indent);
        format!(
            "{}\n{}\n{ind}{}\n{}",
            kw::TRANSACT,
            self.fmt_block_child(stk, body, indent + 1, e.span.start)
                .await,
            kw::ELSE,
            self.fmt_block_child(stk, fallback, indent + 1, body.span.end)
                .await
        )
    }
}
