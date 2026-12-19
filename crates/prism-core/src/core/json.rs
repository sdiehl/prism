// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

//! JSON serialization of the CBPV core, in the tagged schema the Lean model's
//! decoder (`models/Json.lean`) reads.
//!
//! `prism dump core-json <file>` emits this so the formally-verified CEK oracle
//! (`models/`) can be fed the exact core the compiler builds, for differential
//! checking against the interpreter.
//!
//! The shape mirrors `pp_core_pretty` but as data: each node is a JSON object
//! tagged by `"c"` (computations), `"v"` (values), or `"p"` (patterns). `Sym`s
//! resolve to their interned name. IO/builtin/ref nodes are tagged faithfully;
//! the Lean side maps the ones it models to their erased forms and rejects the
//! rest, so only the pure + effects fragment round-trips.

use serde_json::{json, to_string_pretty, Map, Value as J};

use super::cbpv::CoreOp::{
    Add, Addf, Div, Divf, Eq, Eqf, Ge, Gef, Gt, Gtf, Le, Lef, Lt, Ltf, Mul, Mulf, Ne, Nef, Rem,
    Sub, Subf,
};
use super::cbpv::{Comp, Core, CoreFn, CoreOp, CorePat, HandleOp, IoOp, Value};
use prism_common::sym::Sym;
use prism_common::worklist::{self, Descend, Stack, Stk};

fn syms(ss: &[Sym]) -> J {
    J::Array(ss.iter().map(|s| json!(s.as_str())).collect())
}

const fn op_name(op: CoreOp) -> &'static str {
    match op {
        Add => "add",
        Sub => "sub",
        Mul => "mul",
        Div => "div",
        Rem => "rem",
        Eq => "eq",
        Ne => "ne",
        Lt => "lt",
        Le => "le",
        Gt => "gt",
        Ge => "ge",
        Addf => "addf",
        Subf => "subf",
        Mulf => "mulf",
        Divf => "divf",
        Eqf => "eqf",
        Nef => "nef",
        Ltf => "ltf",
        Lef => "lef",
        Gtf => "gtf",
        Gef => "gef",
    }
}

// Each subterm renders as its own heap task, so a term of any depth costs no
// native stack.
async fn sub(stk: &mut Stk, c: &Comp) -> J {
    stk.descend(|stk| comp(stk, c)).await
}

async fn field(stk: &mut Stk, v: &Value) -> J {
    stk.descend(|stk| value(stk, v)).await
}

async fn values(stk: &mut Stk, vs: &[Value]) -> J {
    J::Array(worklist::map(vs, async |v| field(stk, v).await).await)
}

async fn record(stk: &mut Stk, fields: &[(Sym, Value)]) -> Vec<J> {
    worklist::map(
        fields,
        async |(n, x)| json!({"name": n.as_str(), "val": field(stk, x).await}),
    )
    .await
}

async fn case_arms(stk: &mut Stk, arms: &[(CorePat, Comp)]) -> J {
    J::Array(
        worklist::map(
            arms,
            async |(p, b)| json!({"pat": pat(p), "body": sub(stk, b).await}),
        )
        .await,
    )
}

async fn handle_ops(stk: &mut Stk, ops: &[HandleOp]) -> J {
    J::Array(worklist::map(ops, async |h| handle_op(stk, h).await).await)
}

async fn value(stk: &mut Stk, v: &Value) -> J {
    match v {
        Value::Var(x) => json!({"v": "var", "x": x.as_str()}),
        // Distinct width tags mirror the `i`/`j`/`u` split in `hash.rs::val`, so a
        // fixed-width value stays distinguishable across the bridge instead of
        // collapsing to one `int`. The Lean decoder maps all three back (see
        // `models/Json.lean`); the model's arithmetic is unbounded, so this
        // preserves the value, not wraparound.
        Value::Int(n) => json!({"v": "int", "n": n}),
        Value::I64(n) => json!({"v": "i64", "n": n}),
        Value::U64(n) => json!({"v": "u64", "n": n}),
        Value::Float(f) => json!({"v": "float", "f": f}),
        Value::Bool(b) => json!({"v": "bool", "b": b}),
        Value::Unit => json!({"v": "unit"}),
        Value::Str(s) => json!({"v": "str", "s": s}),
        Value::Thunk(c) => json!({"v": "thunk", "c": sub(stk, c).await}),
        Value::Ctor(n, tag, args) => {
            json!({"v": "ctor", "name": n.as_str(), "tag": tag, "args": values(stk, args).await})
        }
        Value::Tuple(args) => json!({"v": "tuple", "args": values(stk, args).await}),
        Value::UnboxedTuple(args) => json!({"v": "utuple", "args": values(stk, args).await}),
        Value::UnboxedRecord(fs) => json!({
            "v": "urecord",
            "fields": record(stk, fs).await,
        }),
    }
}

// A core ctor/tuple pattern binder list: `Some(x)` binds, `None` is a wildcard.
fn binders(args: &[Option<Sym>]) -> J {
    J::Array(
        args.iter()
            .map(|o| {
                o.as_ref().map_or_else(
                    || json!({"p": "wild"}),
                    |x| json!({"p": "var", "x": x.as_str()}),
                )
            })
            .collect(),
    )
}

fn pat(p: &CorePat) -> J {
    match p {
        CorePat::Wild => json!({"p": "wild"}),
        CorePat::Var(x) => json!({"p": "var", "x": x.as_str()}),
        CorePat::Ctor(n, args) => json!({"p": "ctor", "name": n.as_str(), "args": binders(args)}),
        CorePat::Tuple(args) => json!({"p": "tuple", "args": binders(args)}),
    }
}

async fn handle_op(stk: &mut Stk, h: &HandleOp) -> J {
    json!({"name": h.name.as_str(), "params": syms(&h.params), "resume": h.resume.as_str(), "body": sub(stk, &h.body).await})
}

async fn comp(stk: &mut Stk, c: &Comp) -> J {
    match c {
        Comp::Return(v) => json!({"c": "ret", "v": value(stk, v).await}),
        Comp::Bind(m, x, n) => {
            json!({"c": "bind", "m": sub(stk, m).await, "x": x.as_str(), "n": sub(stk, n).await})
        }
        Comp::Force(v) => json!({"c": "force", "v": value(stk, v).await}),
        Comp::Lam(xs, b) => json!({"c": "lam", "xs": syms(xs), "body": sub(stk, b).await}),
        Comp::App(f, args) => {
            json!({"c": "app", "f": sub(stk, f).await, "args": values(stk, args).await})
        }
        Comp::If(v, t, e) => {
            json!({"c": "ite", "cond": value(stk, v).await, "t": sub(stk, t).await, "e": sub(stk, e).await})
        }
        Comp::Prim(op, a, b) => {
            json!({"c": "prim", "op": op_name(*op), "a": value(stk, a).await, "b": value(stk, b).await})
        }
        Comp::Call(n, args) => {
            json!({"c": "call", "name": n.as_str(), "args": values(stk, args).await})
        }
        Comp::Case(v, arms) => json!({"c": "case", "scrut": value(stk, v).await,
            "arms": case_arms(stk, arms).await}),
        Comp::Do(op, args) => {
            json!({"c": "doOp", "name": op.as_str(), "args": values(stk, args).await})
        }
        Comp::Handle {
            body,
            return_var,
            return_body,
            finally_body,
            ops,
        } => {
            let mut m = Map::new();
            m.insert("c".into(), json!("handle"));
            m.insert("body".into(), sub(stk, body).await);
            m.insert("ops".into(), handle_ops(stk, ops).await);
            if let Some(rv) = return_var {
                m.insert("retVar".into(), json!(rv.as_str()));
            }
            if let Some(rb) = return_body {
                m.insert("retBody".into(), sub(stk, rb).await);
            }
            if let Some(fb) = finally_body {
                m.insert("finBody".into(), sub(stk, fb).await);
            }
            J::Object(m)
        }
        Comp::Mask(ops, b) => json!({"c": "mask", "ops": syms(ops), "body": sub(stk, b).await}),
        // IO / builtins / ref: tagged faithfully; the Lean model erases or rejects these.
        Comp::Io(op, args) => match op {
            IoOp::Print => json!({"c": "print", "v": value(stk, &args[0]).await}),
            IoOp::PrintF => json!({"c": "printf", "v": value(stk, &args[0]).await}),
            IoOp::PrintS => json!({"c": "prints", "v": value(stk, &args[0]).await}),
            IoOp::PrintNl => json!({"c": "printNl"}),
            IoOp::ReadInt => json!({"c": "readInt"}),
            IoOp::ReadLine => json!({"c": "readLine"}),
            IoOp::Rand => json!({"c": "rand"}),
            IoOp::Srand => json!({"c": "srand", "v": value(stk, &args[0]).await}),
        },
        Comp::Error(v) => json!({"c": "err", "v": value(stk, v).await}),
        Comp::FloatBuiltin(op, v) => {
            json!({"c": "floatBuiltin", "name": format!("{op:?}"), "v": value(stk, v).await})
        }
        Comp::Neg(lane, v) => {
            json!({"c": "neg", "lane": format!("{lane:?}"), "v": value(stk, v).await})
        }
        Comp::UnboxedProject(v, field) => {
            json!({"c": "uproject", "v": value(stk, v).await, "field": field.as_str()})
        }
        Comp::StrBuiltin(b, args) => {
            json!({"c": "strBuiltin", "name": format!("{b:?}"), "args": values(stk, args).await})
        }
        Comp::Dup(v) => json!({"c": "dup", "v": value(stk, v).await}),
        Comp::Drop(v) => json!({"c": "drop", "v": value(stk, v).await}),
        Comp::WithReuse { token, freed, body } => {
            json!({"c": "withReuse", "tok": token.as_str(), "freed": value(stk, freed).await, "body": sub(stk, body).await})
        }
        Comp::Reuse(tok, v) => json!({"c": "reuse", "tok": tok.as_str(), "v": value(stk, v).await}),
        Comp::InitAt(cell, v) => {
            json!({"c": "initAt", "cell": value(stk, cell).await, "v": value(stk, v).await})
        }
        Comp::RefNew(v) => json!({"c": "refNew", "v": value(stk, v).await}),
        Comp::RefGet(v) => json!({"c": "refGet", "v": value(stk, v).await}),
        Comp::RefSet(a, b) => {
            json!({"c": "refSet", "a": value(stk, a).await, "b": value(stk, b).await})
        }
    }
}

// The sync entry: render one body on a fresh heap work stack.
fn render(body: &Comp) -> J {
    Stack::new().enter(|stk| comp(stk, body)).finish()
}

fn core_fn(f: &CoreFn) -> J {
    json!({"name": f.name.as_str(), "params": syms(&f.params), "body": render(&f.body)})
}

/// Serialize a whole core program to the Lean-readable JSON schema.
///
/// Pretty printed (the Lean decoder's `Json.parse` skips whitespace) so the
/// committed `models/fixtures/*.json` dumps are readable rather than one long
/// line.
#[must_use]
pub fn core_to_json(core: &Core) -> String {
    let doc = json!({"fns": J::Array(core.fns.iter().map(core_fn).collect())});
    to_string_pretty(&doc).unwrap_or_default()
}
