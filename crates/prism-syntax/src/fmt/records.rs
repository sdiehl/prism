use super::inline::path_op_surface;
use super::{Fmt, Mode, INDENT};
use crate::ast::{Expr, PathOp, PathStep, S};
use prism_common::worklist::Stk;

impl Fmt<'_> {
    pub(super) async fn fmt_record_break_step(
        &self,
        stk: &mut Stk,
        name: &str,
        base: Option<&S<Expr>>,
        fields: &[(String, S<Expr>)],
        indent: usize,
    ) -> String {
        let inner = INDENT.repeat(indent + 1);
        let mut lines: Vec<String> = Vec::new();
        if let Some(value) = base {
            lines.push(format!(
                "{inner}..{}",
                self.fmt_expr_child(stk, value, indent + 1, Mode::Flat)
                    .await
            ));
        }
        for (field, value) in fields {
            lines.push(format!(
                "{inner}{field} = {}",
                self.fmt_expr_child(stk, value, indent + 1, Mode::Flat)
                    .await
            ));
        }
        format!(
            "{name} {{\n{}\n{}}}",
            lines.join(",\n"),
            INDENT.repeat(indent)
        )
    }

    pub(super) async fn fmt_path_update_break_step(
        &self,
        stk: &mut Stk,
        e: &S<Expr>,
        base: &S<Expr>,
        updates: &[(Vec<PathStep>, PathOp)],
        indent: usize,
    ) -> String {
        let ind = INDENT.repeat(indent);
        let base_s = self.fmt_expr_child(stk, base, indent + 1, Mode::Flat).await;
        let mut lines = vec![format!("{{ {base_s}")];
        for (index, (path, op)) in updates.iter().enumerate() {
            let Some(path_s) = self.fmt_path_step(stk, path).await else {
                return self.verbatim(e.span.start, e.span.end);
            };
            let (sigil, value) = path_op_surface(op);
            let lead = if index == 0 { "|" } else { "," };
            let value_s = self
                .fmt_expr_child(stk, value, indent + 1, Mode::Flat)
                .await;
            lines.push(format!("{ind}{lead} {path_s} {sigil} {value_s}"));
        }
        lines.push(format!("{ind}}}"));
        lines.join("\n")
    }
}
