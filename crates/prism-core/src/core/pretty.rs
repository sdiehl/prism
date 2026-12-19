use self::Fragment::{Args, Block, Term, Text, Value as Data};
use prism_common::worklist;
use std::fmt::Write;

use super::cbpv::{Comp, Core, CoreOp, CorePat, IoOp, Value};
use prism_common::sym::Sym;
use prism_syntax::kw;

fn join_syms(syms: &[Sym]) -> String {
    syms.iter()
        .map(|s| s.as_str())
        .collect::<Vec<_>>()
        .join(", ")
}

#[must_use]
pub fn pp_core(core: &Core) -> String {
    let mut out = String::new();
    for f in &core.fns {
        writeln!(out, "{} {}({}) =", kw::FN, f.name, join_syms(&f.params)).unwrap();
        writeln!(out, "  {}", pp_comp(&f.body)).unwrap();
    }
    out
}

const STEP: &str = "  ";

// Multi-line rendering: one bind per line, indented `if`/`case`/`handle` blocks,
// unlike the single `;`-joined line `pp_core` emits for snapshots.
#[must_use]
pub fn pp_core_pretty(core: &Core) -> String {
    let mut out = String::new();
    for f in &core.fns {
        writeln!(out, "{} {}({}) =", kw::FN, f.name, join_syms(&f.params)).unwrap();
        out.push_str(&pp_block(&f.body, 1));
        out.push('\n');
    }
    out
}

enum Fragment<'a> {
    Text(String),
    Value(&'a Value),
    Term(&'a Comp),
    Args(&'a [Value]),
    Block(&'a Comp, usize, Option<&'a str>),
}

fn pp_block(c: &Comp, depth: usize) -> String {
    render(Fragment::Block(c, depth, None))
}

#[must_use]
pub fn pp_value(v: &Value) -> String {
    render(Fragment::Value(v))
}

#[must_use]
pub fn pp_comp(c: &Comp) -> String {
    render(Fragment::Term(c))
}

// Schedule fragments in print order, reversing only the newly appended
// suffix. No intermediate string contains an already formatted subtree.
fn render(root: Fragment<'_>) -> String {
    let mut out = String::new();
    worklist::visit(root, |next, pending| {
        let start = pending.len();
        match next {
            Fragment::Text(s) => out.push_str(&s),
            Fragment::Value(v) => value(v, &mut out, pending),
            Fragment::Term(c) => term(c, &mut out, pending),
            Fragment::Block(c, depth, binder) => block(c, depth, binder, &mut out, pending),
            Fragment::Args(args) => {
                out.push('(');
                for (index, arg) in args.iter().enumerate() {
                    if index != 0 {
                        pending.push(Fragment::Text(", ".into()));
                    }
                    pending.push(Fragment::Value(arg));
                }
                pending.push(Fragment::Text(")".into()));
            }
        }
        pending[start..].reverse();
    });
    out
}

fn value<'a>(v: &'a Value, out: &mut String, pending: &mut Vec<Fragment<'a>>) {
    match v {
        Value::Var(x) => write!(out, "{x}").unwrap(),
        Value::Int(n) => write!(out, "{n}").unwrap(),
        Value::I64(n) => write!(out, "{n}i64").unwrap(),
        Value::U64(n) => write!(out, "{n}u64").unwrap(),
        Value::Float(f) => write!(out, "{f}").unwrap(),
        Value::Bool(b) => write!(out, "{b}").unwrap(),
        Value::Unit => out.push_str("()"),
        Value::Str(s) => write!(out, "{s:?}").unwrap(),
        Value::Thunk(body) => {
            out.push_str("thunk { ");
            pending.extend([Term(body), Text(" }".into())]);
        }
        Value::Ctor(name, _, fields) => {
            out.push_str(name.as_str());
            if !fields.is_empty() {
                pending.push(Args(fields));
            }
        }
        Value::Tuple(fields) => pending.push(Args(fields)),
        Value::UnboxedTuple(fields) => {
            out.push('#');
            pending.push(Args(fields));
        }
        Value::UnboxedRecord(fields) => {
            out.push_str("#{");
            for (i, (name, v)) in fields.iter().enumerate() {
                let sep = if i == 0 { "" } else { ", " };
                pending.extend([Text(format!("{sep}{name} = ")), Data(v)]);
            }
            pending.push(Text("}".into()));
        }
    }
}

fn term<'a>(c: &'a Comp, out: &mut String, pending: &mut Vec<Fragment<'a>>) {
    let unary = |out: &mut String, pending: &mut Vec<Fragment<'a>>, name: &str, v: &'a Value| {
        write!(out, "{name} ").unwrap();
        pending.push(Data(v));
    };
    match c {
        Comp::Return(v) => unary(out, pending, kw::RETURN, v),
        Comp::Bind(m, x, n) => pending.extend([Term(m), Text(format!(" to {x}; ")), Term(n)]),
        Comp::Force(v) => unary(out, pending, "force", v),
        Comp::Lam(ps, b) => {
            write!(out, "\\{}. ", params(ps)).unwrap();
            pending.push(Term(b));
        }
        Comp::App(f, args) => {
            out.push('(');
            pending.extend([Term(f), Text(")".into()), Args(args)]);
        }
        Comp::If(v, t, e) => {
            write!(out, "{} ", kw::IF).unwrap();
            pending.extend([
                Data(v),
                Text(format!(" {} (", kw::THEN)),
                Term(t),
                Text(format!(") {} (", kw::ELSE)),
                Term(e),
                Text(")".into()),
            ]);
        }
        Comp::Prim(op, a, b) => {
            pending.extend([Data(a), Text(format!(" {} ", pp_op(*op))), Data(b)]);
        }
        Comp::Call(name, args) => {
            out.push_str(name.as_str());
            pending.push(Args(args));
        }
        Comp::StrBuiltin(b, args) => {
            out.push_str(b.name());
            pending.push(Args(args));
        }
        Comp::Io(op, args) => match op {
            IoOp::Print => unary(out, pending, "print", &args[0]),
            IoOp::PrintF => unary(out, pending, "printf", &args[0]),
            IoOp::PrintS => unary(out, pending, "prints", &args[0]),
            IoOp::PrintNl => out.push_str("print_nl"),
            IoOp::ReadInt => out.push_str("read_int()"),
            IoOp::ReadLine => out.push_str("read_line()"),
            IoOp::Rand => out.push_str("rand()"),
            IoOp::Srand => unary(out, pending, "srand", &args[0]),
        },
        Comp::Error(v) => unary(out, pending, "error", v),
        Comp::Case(v, arms) => {
            out.push_str("case ");
            pending.extend([Data(v), Text(" { ".into())]);
            for (i, (p, b)) in arms.iter().enumerate() {
                let sep = if i == 0 { "" } else { " | " };
                pending.extend([Text(format!("{sep}{} => ", pp_pat(p))), Term(b)]);
            }
            pending.push(Text(" }".into()));
        }
        Comp::FloatBuiltin(op, v) => {
            write!(out, "{}(", op.name()).unwrap();
            pending.extend([Data(v), Text(")".into())]);
        }
        Comp::Neg(_, v) => {
            out.push_str(kw::MINUS);
            pending.push(Data(v));
        }
        Comp::UnboxedProject(v, f) => pending.extend([Data(v), Text(format!(".#{f}"))]),
        Comp::Dup(v) => unary(out, pending, "dup", v),
        Comp::Drop(v) => unary(out, pending, "drop", v),
        Comp::WithReuse { token, freed, body } => {
            out.push_str("reuse_token ");
            pending.extend([Data(freed), Text(format!(" to {token}; ")), Term(body)]);
        }
        Comp::Reuse(tok, v) => {
            write!(out, "reuse {tok} as ").unwrap();
            pending.push(Data(v));
        }
        Comp::InitAt(cell, v) => {
            out.push_str("init_at ");
            pending.extend([Data(cell), Text(" as ".into()), Data(v)]);
        }
        Comp::RefNew(v) => unary(out, pending, "ref_new", v),
        Comp::RefGet(v) => unary(out, pending, "ref_get", v),
        Comp::RefSet(cell, v) => {
            out.push_str("ref_set ");
            pending.extend([Data(cell), Text(" ".into()), Data(v)]);
        }
        Comp::Do(op, args) => {
            write!(out, "do {op}").unwrap();
            pending.push(Args(args));
        }
        Comp::Handle { body, .. } => {
            write!(out, "{} {{ ", kw::HANDLE).unwrap();
            pending.extend([Term(body), Text(format!(" }} {} {{ ", kw::WITH))]);
            let mut sep = "";
            clauses(c, |label, b| {
                pending.extend([Text(format!("{sep}{label} => ")), Term(b)]);
                sep = ", ";
            });
            pending.push(Text(" }".into()));
        }
        Comp::Mask(ops, b) => {
            write!(out, "{}<{}> {{ ", kw::MASK, join_syms(ops)).unwrap();
            pending.extend([Term(b), Text(" }".into())]);
        }
    }
}

fn params(ps: &[Sym]) -> String {
    ps.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" ")
}

fn clauses<'a>(c: &'a Comp, mut arm: impl FnMut(String, &'a Comp)) {
    let Comp::Handle {
        return_var,
        return_body,
        finally_body,
        ops,
        ..
    } = c
    else {
        unreachable!()
    };
    for op in ops {
        let mut ps = op.params.clone();
        ps.push(op.resume);
        arm(format!("{}({})", op.name, join_syms(&ps)), &op.body);
    }
    if let (Some(rv), Some(rb)) = (return_var, return_body) {
        arm(format!("{} {rv}", kw::RETURN), rb);
    }
    if let Some(fb) = finally_body {
        arm(kw::FINALLY.into(), fb);
    }
}

// A returned lambda breaks exactly when its body would occupy multiple lines.
fn multiline(mut c: &Comp) -> bool {
    while let Comp::Return(Value::Thunk(t)) = c {
        let Comp::Lam(_, body) = t.as_ref() else {
            return false;
        };
        c = body;
    }
    match c {
        Comp::Bind(..)
        | Comp::WithReuse { .. }
        | Comp::If(..)
        | Comp::Handle { .. }
        | Comp::Mask(..) => true,
        Comp::Case(_, arms) => !arms.is_empty(),
        _ => false,
    }
}

fn block<'a>(
    c: &'a Comp,
    depth: usize,
    binder: Option<&'a str>,
    out: &mut String,
    pending: &mut Vec<Fragment<'a>>,
) {
    let pad = STEP.repeat(depth);
    match c {
        Comp::Bind(first, x, rest) => {
            let bx = (x.as_str() != "_").then_some(x.as_str());
            pending.extend([
                Block(first, depth, bx),
                Text("\n".into()),
                Block(rest, depth, binder),
            ]);
            return;
        }
        Comp::WithReuse { token, freed, body } => {
            write!(out, "{pad}reuse_token ").unwrap();
            pending.extend([
                Data(freed),
                Text(format!(" to {token}\n")),
                Block(body, depth, binder),
            ]);
            return;
        }
        Comp::If(v, t, e) => {
            write!(out, "{pad}{} ", kw::IF).unwrap();
            pending.extend([
                Data(v),
                Text(format!(" {}\n", kw::THEN)),
                Block(t, depth + 1, None),
                Text(format!("\n{pad}{}\n", kw::ELSE)),
                Block(e, depth + 1, None),
            ]);
        }
        Comp::Case(v, arms) => {
            write!(out, "{pad}case ").unwrap();
            pending.extend([Data(v), Text(" of".into())]);
            for (p, b) in arms {
                pending.extend([
                    Text(format!("\n{pad}{STEP}{} =>\n", pp_pat(p))),
                    Block(b, depth + 2, None),
                ]);
            }
        }
        Comp::Handle { body, .. } => {
            writeln!(out, "{pad}{}", kw::HANDLE).unwrap();
            pending.extend([
                Block(body, depth + 1, None),
                Text(format!("\n{pad}{}", kw::WITH)),
            ]);
            clauses(c, |label, b| {
                pending.extend([
                    Text(format!("\n{pad}{STEP}{label} =>\n")),
                    Block(b, depth + 2, None),
                ]);
            });
        }
        Comp::Mask(ops, b) => {
            writeln!(out, "{pad}{}<{}>", kw::MASK, join_syms(ops)).unwrap();
            pending.push(Block(b, depth + 1, None));
        }
        _ => {
            out.push_str(&pad);
            if let Comp::Return(Value::Thunk(t)) = c {
                if let Comp::Lam(ps, b) = t.as_ref() {
                    if multiline(b) {
                        writeln!(out, "thunk {{ \\{}.", params(ps)).unwrap();
                        pending.extend([Block(b, depth + 1, None), Text(format!("\n{pad}}}"))]);
                    } else {
                        pending.push(Term(c));
                    }
                } else {
                    pending.push(Term(c));
                }
            } else {
                pending.push(Term(c));
            }
            if let Some(x) = binder {
                pending.push(Text(format!(" to {x}")));
            }
            return;
        }
    }
    if let Some(x) = binder {
        pending.push(Text(format!("\n{pad}to {x}")));
    }
}

fn pp_pat(p: &CorePat) -> String {
    let field = |b: &Option<Sym>| b.map_or_else(|| "_".to_string(), |s| s.as_str().to_string());
    match p {
        CorePat::Wild => "_".into(),
        CorePat::Var(x) => x.as_str().to_string(),
        CorePat::Ctor(name, fields) if fields.is_empty() => name.as_str().to_string(),
        CorePat::Ctor(name, fields) => {
            let fs: Vec<_> = fields.iter().map(field).collect();
            format!("{}({})", name.as_str(), fs.join(", "))
        }
        CorePat::Tuple(fields) => {
            let fs: Vec<_> = fields.iter().map(field).collect();
            format!("({})", fs.join(", "))
        }
    }
}

const fn pp_op(op: CoreOp) -> &'static str {
    match op {
        CoreOp::Add => kw::PLUS,
        CoreOp::Sub => kw::MINUS,
        CoreOp::Mul => kw::STAR,
        CoreOp::Div => kw::SLASH,
        CoreOp::Rem => kw::PERCENT,
        CoreOp::Addf => kw::PLUS_DOT,
        CoreOp::Subf => kw::MINUS_DOT,
        CoreOp::Mulf => kw::STAR_DOT,
        CoreOp::Divf => kw::SLASH_DOT,
        CoreOp::Eq => kw::EQ_EQ,
        CoreOp::Ne => kw::NE,
        CoreOp::Lt => kw::LT,
        CoreOp::Le => kw::LE,
        CoreOp::Gt => kw::GT,
        CoreOp::Ge => kw::GE,
        CoreOp::Eqf => kw::EQ_DOT,
        CoreOp::Nef => kw::NE_DOT,
        CoreOp::Ltf => kw::LT_DOT,
        CoreOp::Lef => kw::LE_DOT,
        CoreOp::Gtf => kw::GT_DOT,
        CoreOp::Gef => kw::GE_DOT,
    }
}
