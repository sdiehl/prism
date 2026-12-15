use super::super::TypedCompKind;

pub(super) const fn kind_name(kind: &TypedCompKind) -> &'static str {
    match kind {
        TypedCompKind::Return(_) => "return",
        TypedCompKind::Bind(..) => "bind",
        TypedCompKind::Force(_) => "force",
        TypedCompKind::Lam(..) => "lambda",
        TypedCompKind::App { .. } => "application",
        TypedCompKind::If(..) => "if",
        TypedCompKind::Prim(..) => "primitive",
        TypedCompKind::Call { .. } => "call",
        TypedCompKind::Io(..) => "io",
        TypedCompKind::Error(_) => "error",
        TypedCompKind::Case(..) => "case",
        TypedCompKind::FloatBuiltin(..) => "float builtin",
        TypedCompKind::Neg(..) => "negation",
        TypedCompKind::UnboxedProject(..) => "unboxed projection",
        TypedCompKind::Do { .. } => "effect operation",
        TypedCompKind::Handle { .. } => "handler",
        TypedCompKind::Mask(..) => "effect mask",
        TypedCompKind::StrBuiltin { .. } => "string builtin",
        TypedCompKind::Dup(_) => "dup",
        TypedCompKind::Drop(_) => "drop",
        TypedCompKind::WithReuse { .. } => "with-reuse",
        TypedCompKind::Reuse(..) => "reuse",
        TypedCompKind::InitAt(..) => "init-at",
        TypedCompKind::RefNew(_) => "ref-new",
        TypedCompKind::RefGet(_) => "ref-get",
        TypedCompKind::RefSet(..) => "ref-set",
    }
}
