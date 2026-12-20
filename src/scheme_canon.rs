//! Compare checked schemes under paired binder scopes. Printing is display only.

use crate::kw;
use crate::sym::Sym;
use crate::types::coeffect::CoeffectRow;
use crate::types::ty::{EffRow, Label, Type};
use prism_common::format::FormatTag;
use serde::Deserialize;

/// Structural wire contract shared with the bootstrap checker.
pub const SCHEME_CANON_CONTRACT: FormatTag = FormatTag::new("prism-scheme-structural-v6");

// The interchange has no printed binders. Numeric references belong to one
// packet and one sort only. Reject an escaped variable or unsolved meta.
// The JSON reader refuses a packet nested past its own fixed container limit,
// so a decoded `WireType` is never deep enough to matter to the walks below.
#[derive(Deserialize)]
struct Packet(Vec<u64>, Vec<u64>, WireType);

#[derive(Deserialize)]
enum WireType {
    Int,
    Nat(u64),
    Float,
    Bool,
    Unit,
    Str,
    Con(String, Vec<Self>),
    App(Box<Self>, Vec<Self>),
    Tuple(Vec<Self>),
    Usage(Box<Self>, Vec<String>),
    Var(u64),
    Forall(u64, Box<Self>),
    Row(Vec<(String, Vec<Self>)>, Option<u64>),
    Fun(Vec<Self>, Vec<(String, Vec<Self>)>, Option<u64>, Box<Self>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sort {
    Value,
    Row,
}

type Binder = (Sort, Sym);

struct Names(Vec<(Sort, u64, Sym)>);

impl Names {
    fn bind_fresh(&mut self, sort: Sort, id: u64) -> Result<Sym, String> {
        if self.resolve(sort, id).is_ok() {
            return Err(format!("duplicate {sort:?} binder {id}"));
        }
        let name = Sym::fresh();
        self.0.push((sort, id, name));
        Ok(name)
    }

    fn resolve(&self, sort: Sort, id: u64) -> Result<Sym, String> {
        self.0
            .iter()
            .find(|(s, n, _)| *s == sort && *n == id)
            .map(|(_, _, sym)| *sym)
            .ok_or_else(|| format!("unbound {sort:?} variable {id}"))
    }

    fn types(&self, types: Vec<WireType>) -> Result<Vec<Type>, String> {
        types.into_iter().map(|t| self.ty(t)).collect()
    }

    fn row(
        &self,
        labels: Vec<(String, Vec<WireType>)>,
        tail: Option<u64>,
    ) -> Result<EffRow, String> {
        let tail = match tail {
            Some(id) => EffRow::Var(self.resolve(Sort::Row, id)?),
            None => EffRow::Empty,
        };
        let labels = labels
            .into_iter()
            .map(|(n, args)| {
                Ok(Label {
                    name: Sym::from(n),
                    args: self.types(args)?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(EffRow::canonical(labels, tail))
    }

    fn ty(&self, t: WireType) -> Result<Type, String> {
        Ok(match t {
            WireType::Int => Type::Int,
            WireType::Nat(n) => Type::Nat(n),
            WireType::Float => Type::Float,
            WireType::Bool => Type::Bool,
            WireType::Unit => Type::Unit,
            WireType::Str => Type::Str,
            WireType::Con(n, args) => match (n.as_str(), args.is_empty()) {
                (kw::TY_CHAR, true) => Type::Char,
                (kw::TY_I64, true) => Type::I64,
                (kw::TY_U64, true) => Type::U64,
                _ => Type::Con(Sym::from(n), self.types(args)?),
            },
            WireType::App(h, args) => Type::apps(self.ty(*h)?, self.types(args)?),
            WireType::Tuple(ts) => Type::Tuple(self.types(ts)?),
            WireType::Usage(body, facts) => Type::Coeffect(
                Box::new(self.ty(*body)?),
                CoeffectRow::new(&facts).map_err(|e| e.to_string())?,
            ),
            WireType::Var(id) => Type::Var(self.resolve(Sort::Value, id)?),
            WireType::Forall(id, body) => {
                let mut nested = Self(self.0.clone());
                let name = nested.bind_fresh(Sort::Value, id)?;
                Type::Forall(name, Box::new(nested.ty(*body)?))
            }
            WireType::Row(labels, tail) => Type::Row(self.row(labels, tail)?),
            WireType::Fun(ps, labels, tail, ret) => {
                Type::fun_eff(self.types(ps)?, self.row(labels, tail)?, self.ty(*ret)?)
            }
        })
    }
}

/// Decode one shadow scheme, including latent rows hidden by type display.
///
/// # Errors
/// Reject malformed packets and unbound or repeated binder identities.
pub fn decode_scheme(text: &str) -> Result<Option<Type>, String> {
    let Some(Packet(types, rows, body)) =
        serde_json::from_str(text).map_err(|e| format!("invalid shadow scheme: {e}"))?
    else {
        return Ok(None);
    };
    let mut env = Names(Vec::new());
    for (sort, ids) in [(Sort::Row, rows), (Sort::Value, types)] {
        for id in ids {
            env.bind_fresh(sort, id)?;
        }
    }
    let mut ty = env.ty(body)?;
    for (sort, _, name) in env.0.into_iter().rev() {
        ty = bind((sort, name), ty);
    }
    Ok(Some(ty))
}

fn bind((sort, name): Binder, body: Type) -> Type {
    match sort {
        Sort::Value => Type::Forall(name, Box::new(body)),
        Sort::Row => Type::RowForall(name, Box::new(body)),
    }
}

fn prefix(mut ty: &Type) -> (Vec<Binder>, &Type) {
    let mut vars = Vec::new();
    loop {
        let (binder, body) = match ty {
            Type::Forall(n, b) => ((Sort::Value, *n), b),
            Type::RowForall(n, b) => ((Sort::Row, *n), b),
            _ => break,
        };
        vars.push(binder);
        ty = body;
    }
    (vars, ty)
}

// Each quantifier block introduces a new scope. Solvers may generalize
// independent variables in different orders. Pair references bijectively
// within the same block and sort on first use, retaining unused binders.
#[derive(Clone)]
struct Frame {
    left: Vec<Binder>,
    right: Vec<Binder>,
    pairs: Vec<(usize, usize)>,
}

fn paired(scopes: &mut [Frame], left: Binder, right: Binder) -> bool {
    for frame in scopes.iter_mut().rev() {
        let l = frame.left.iter().rposition(|b| *b == left);
        let r = frame.right.iter().rposition(|b| *b == right);
        match (l, r) {
            (None, None) => (),
            (Some(i), Some(j)) => {
                if let Some(pair) = frame.pairs.iter().find(|&&(a, b)| a == i || b == j) {
                    return *pair == (i, j);
                }
                frame.pairs.push((i, j));
                return true;
            }
            _ => return false,
        }
    }
    left == right
}

#[derive(Clone)]
enum Task<'a> {
    Types(&'a Type, &'a Type),
    Rows(&'a EffRow, &'a EffRow),
    Labels(Vec<&'a Label>, Vec<&'a Label>),
    Leave,
}

/// Compare quantified types modulo alpha conversion and row permutation.
#[must_use]
pub fn schemes_agree(left: &Type, right: &Type) -> bool {
    let mut choices = vec![(vec![Task::Types(left, right)], Vec::new())];
    'choice: while let Some((mut work, mut scopes)) = choices.pop() {
        while let Some(task) = work.pop() {
            match task {
                Task::Leave => {
                    scopes.pop();
                }
                Task::Types(a, b) => match (a, b) {
                    (Type::Forall(..) | Type::RowForall(..), _) => {
                        let (left, x) = prefix(a);
                        let (right, y) = prefix(b);
                        let rows =
                            |vars: &[Binder]| vars.iter().filter(|(s, _)| *s == Sort::Row).count();
                        if left.len() != right.len() || rows(&left) != rows(&right) {
                            continue 'choice;
                        }
                        scopes.push(Frame {
                            left,
                            right,
                            pairs: Vec::new(),
                        });
                        work.extend([Task::Leave, Task::Types(x, y)]);
                    }
                    (Type::Var(x), Type::Var(y)) => {
                        if !paired(&mut scopes, (Sort::Value, *x), (Sort::Value, *y)) {
                            continue 'choice;
                        }
                    }
                    (Type::Fun(ps, r, x), Type::Fun(qs, s, y)) if ps.len() == qs.len() => {
                        work.extend([Task::Rows(r, s), Task::Types(x, y)]);
                        work.extend(ps.iter().zip(qs).map(|(x, y)| Task::Types(x, y)));
                    }
                    (Type::Row(r), Type::Row(s)) => work.push(Task::Rows(r, s)),
                    (Type::App(x, a), Type::App(y, b)) => {
                        work.extend([Task::Types(x, y), Task::Types(a, b)]);
                    }
                    (Type::OrNull(x), Type::OrNull(y)) => work.push(Task::Types(x, y)),
                    (Type::Coeffect(x, c), Type::Coeffect(y, d)) if c == d => {
                        work.push(Task::Types(x, y));
                    }
                    (Type::Con(n, _), Type::Con(m, _)) if n != m => continue 'choice,
                    (Type::Con(_, xs), Type::Con(_, ys))
                    | (Type::Tuple(xs), Type::Tuple(ys))
                    | (Type::UnboxedTuple(xs), Type::UnboxedTuple(ys))
                        if xs.len() == ys.len() =>
                    {
                        work.extend(xs.iter().zip(ys).map(|(x, y)| Task::Types(x, y)));
                    }
                    (Type::UnboxedRecord(xs), Type::UnboxedRecord(ys)) if xs.len() == ys.len() => {
                        for ((n, x), (m, y)) in xs.iter().zip(ys) {
                            if n != m {
                                continue 'choice;
                            }
                            work.push(Task::Types(x, y));
                        }
                    }
                    _ if a == b => {}
                    _ => continue 'choice,
                },
                Task::Rows(a, b) => {
                    match (a.tail(), b.tail()) {
                        (EffRow::Var(x), EffRow::Var(y))
                            if paired(&mut scopes, (Sort::Row, *x), (Sort::Row, *y)) => {}
                        (EffRow::Empty, EffRow::Empty) => {}
                        (EffRow::Exist(x), EffRow::Exist(y)) if x == y => {}
                        _ => continue 'choice,
                    }
                    let (xs, ys) = (a.labels(), b.labels());
                    if xs.len() != ys.len() {
                        continue 'choice;
                    }
                    work.push(Task::Labels(xs, ys));
                }
                Task::Labels(mut xs, ys) => {
                    let Some(x) = xs.pop() else { continue };
                    // Duplicated labels can have different arguments. Keep
                    // alternatives until all later uses of the binders agree.
                    let mut previous = None;
                    for (i, y) in ys.iter().enumerate() {
                        if x.name != y.name || x.args.len() != y.args.len() || previous == Some(*y)
                        {
                            continue;
                        }
                        previous = Some(*y);
                        let mut rest = ys.clone();
                        rest.remove(i);
                        let mut branch = work.clone();
                        branch.push(Task::Labels(xs.clone(), rest));
                        branch.extend(x.args.iter().zip(&y.args).map(|(a, b)| Task::Types(a, b)));
                        choices.push((branch, scopes.clone()));
                    }
                    continue 'choice;
                }
            }
        }
        return true;
    }
    false
}

// Display follows the existing report's first-use numbering. It never
// participates in equality. Walk result types before effects, as printed.
fn uses(ty: &Type, bound: &[Binder], order: &mut Vec<Binder>) {
    let (mut work, mut hidden) = (vec![Use::Type(ty)], Vec::new());
    while let Some(task) = work.pop() {
        let used = match task {
            Use::Leave(visible) => {
                hidden.truncate(visible);
                None
            }
            Use::Tail(EffRow::Var(n)) => Some((Sort::Row, *n)),
            Use::Tail(_) => None,
            Use::Type(Type::Var(n)) => Some((Sort::Value, *n)),
            Use::Type(ty @ (Type::Forall(..) | Type::RowForall(..))) => {
                let (local, body) = prefix(ty);
                work.extend([Use::Leave(hidden.len()), Use::Type(body)]);
                hidden.extend(local);
                None
            }
            Use::Type(ty) => {
                let first = work.len();
                let row = match ty {
                    Type::Fun(ps, row, r) => {
                        work.extend(ps.iter().chain([&**r]).map(Use::Type));
                        Some(row)
                    }
                    Type::Row(row) => Some(row),
                    _ => {
                        ty.each_child(&mut |t| work.push(Use::Type(t)));
                        None
                    }
                };
                if let Some(row) = row {
                    row.for_each_arg(&mut |t| work.push(Use::Type(t)));
                    work.push(Use::Tail(row.tail()));
                }
                work[first..].reverse();
                None
            }
        };
        let fresh =
            |key: &Binder| bound.contains(key) && !hidden.contains(key) && !order.contains(key);
        order.extend(used.filter(fresh));
    }
}

// A pending step of `uses`: a type, the tail of a row whose label arguments
// came first, or the end of a quantifier block that hid some binders.
enum Use<'a> {
    Type(&'a Type),
    Tail(&'a EffRow),
    Leave(usize),
}

/// Format a scheme for bootstrap reports, numbering visible outer binders by use.
#[must_use]
pub fn display_scheme(ty: &Type) -> String {
    let (bound, body) = prefix(ty);
    let hidden = ty.phantom_rows();
    let mut order = Vec::new();
    uses(body, &bound, &mut order);
    for key in bound {
        if !order.contains(&key) {
            order.push(key);
        }
    }
    order.sort_by_key(|(s, n)| *s == Sort::Row && hidden.contains(n));
    let mut result = body.clone();
    let mut names = Vec::new();
    for (i, (sort, n)) in order.into_iter().enumerate() {
        let name = Sym::from(format!("${i}"));
        result = match sort {
            Sort::Value => result.subst_var(n, &Type::Var(name)),
            Sort::Row => result.subst_row_var(n, &EffRow::Var(name)),
        };
        names.push((sort, name));
    }
    // Nested quantifiers keep their lexical scope. Give them stable names
    // after the outer prefix so reports never expose fresh symbol IDs.
    let mut next = names.len();
    let mut work = vec![&mut result];
    while let Some(node) = work.pop() {
        let value_binder = matches!(node, Type::Forall(..));
        if let Type::Forall(n, inner) | Type::RowForall(n, inner) = node {
            let name = Sym::from(format!("${next}"));
            next += 1;
            **inner = if value_binder {
                inner.subst_var(*n, &Type::Var(name))
            } else {
                inner.subst_row_var(*n, &EffRow::Var(name))
            };
            *n = name;
        }
        let start = work.len();
        node.each_child_mut(&mut |child| work.push(child));
        work[start..].reverse();
    }
    for binder in names.into_iter().rev() {
        result = bind(binder, result);
    }
    result.show()
}

#[cfg(test)]
mod tests {
    use super::{decode_scheme, display_scheme, schemes_agree, EffRow, Sym, Type};
    use crate::stack_gate::{run, DEPTH};

    fn scheme(packet: &str) -> Type {
        decode_scheme(packet).unwrap().unwrap()
    }

    #[test]
    fn row_arguments_keep_their_sort_and_applied_labels() {
        let left = scheme(r#"[[],[1],{"Row":[[["Store",["Int"]]],1]}]"#);
        let right = scheme(r#"[[],[2],{"Row":[[["Store",["Int"]]],2]}]"#);
        let closed = scheme(r#"[[],[],{"Row":[[["Store",["Int"]]],null]}]"#);
        assert!(schemes_agree(&left, &right));
        assert!(!schemes_agree(&left, &closed));
        assert!(decode_scheme(r#"[[1],[],{"Row":[[],1]}]"#).is_err());
    }

    #[test]
    fn nested_wire_binders_are_lexically_scoped() {
        let a = scheme(r#"[[1],[],{"Tuple":[{"Forall":[2,{"Var":2}]},{"Var":1}]}]"#);
        let b = scheme(r#"[[2],[],{"Tuple":[{"Forall":[1,{"Var":1}]},{"Var":2}]}]"#);
        assert!(schemes_agree(&a, &b));
        assert_eq!(display_scheme(&a), display_scheme(&b));
        assert!(decode_scheme(r#"[[1],[],{"Forall":[1,{"Var":1}]}]"#).is_err());
        assert!(
            decode_scheme(r#"[[],[],{"Tuple":[{"Forall":[1,{"Var":1}]},{"Var":1}]}]"#).is_err()
        );
    }

    #[test]
    fn a_nested_binder_cannot_capture_the_outer_variable() {
        let nested = |outer, inner, used| {
            Type::Forall(
                outer,
                Box::new(Type::Tuple(vec![
                    Type::Var(outer),
                    Type::Forall(inner, Box::new(Type::Var(used))),
                ])),
            )
        };
        let (a, b, c) = (Sym::fresh(), Sym::fresh(), Sym::fresh());
        let shadow = nested(a, a, a);
        assert!(schemes_agree(&shadow, &nested(b, c, c)));
        assert!(!schemes_agree(&shadow, &nested(b, c, b)));
        assert!(!schemes_agree(&shadow, &nested(b, c, a)));
    }

    #[test]
    fn row_scopes_and_sharing_are_structural() {
        let nested = |outer, inner, used| {
            Type::RowForall(
                outer,
                Box::new(Type::Tuple(vec![
                    Type::Row(EffRow::Var(outer)),
                    Type::RowForall(inner, Box::new(Type::Row(EffRow::Var(used)))),
                ])),
            )
        };
        let (a, b, c) = (Sym::fresh(), Sym::fresh(), Sym::fresh());
        assert!(schemes_agree(&nested(a, a, a), &nested(b, c, c)));
        assert!(!schemes_agree(&nested(a, a, a), &nested(b, c, b)));
        let latent = scheme(r#"[[],[1],{"Fun":[[],[],1,"Int"]}]"#);
        let closed = scheme(r#"[[],[],{"Fun":[[],[],null,"Int"]}]"#);
        assert_eq!(display_scheme(&latent), display_scheme(&closed));
        assert!(!schemes_agree(&latent, &closed));
    }

    #[test]
    fn pair_binders_bijectively_across_effect_arguments_and_results() {
        let a = scheme(
            r#"[[1,2],[1],{"Fun":[[{"Var":1}],[["Cell",[{"Var":2}]],["Cell",[{"Var":1}]]],1,{"Var":2}]}]"#,
        );
        let b = scheme(
            r#"[[3,4],[5],{"Fun":[[{"Var":4}],[["Cell",[{"Var":4}]],["Cell",[{"Var":3}]]],5,{"Var":3}]}]"#,
        );
        let wrong = scheme(
            r#"[[3,4],[5],{"Fun":[[{"Var":4}],[["Cell",[{"Var":4}]],["Cell",[{"Var":3}]]],5,{"Var":4}]}]"#,
        );
        assert!(schemes_agree(&a, &b));
        assert!(!schemes_agree(&a, &wrong));
        assert!(!schemes_agree(&scheme(r#"[[1],[],"Int"]"#), &Type::Int));
    }

    #[test]
    fn a_deeply_nested_packet_is_refused_and_a_deep_scheme_displays() {
        run(|| {
            let packet = format!(
                r#"[[],[],{}"Int"{}]"#,
                r#"{"Tuple":["#.repeat(DEPTH),
                "]}".repeat(DEPTH)
            );
            assert!(decode_scheme(&packet).is_err());
            let a = Sym::fresh();
            let nested = (0..DEPTH).fold(Type::Var(a), |inner, _| Type::Tuple(vec![inner]));
            let shown = display_scheme(&Type::Forall(a, Box::new(nested)));
            assert!(shown.contains("$0"));
        });
    }

    #[test]
    fn reject_duplicate_dangling_and_wrong_sort_ids() {
        for packet in [
            r#"[[1,1],[],"Int"]"#,
            r#"[[],[],{"Var":1}]"#,
            r#"[[],[1],{"Var":1}]"#,
            r#"[[1],[],{"Fun":[[],[],1,"Int"]}]"#,
        ] {
            assert!(decode_scheme(packet).is_err());
        }
    }
}
