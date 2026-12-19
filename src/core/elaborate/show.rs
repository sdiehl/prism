use super::{
    subst_ty, wrap_binds, BTreeMap, BTreeSet, Builtin, Comp, CoreFn, CorePhase, Elab, Error, Expr,
    IoOp, Locals, NodeId, Pattern, Span, Spanned, Sym, Type, TypeError, Value, CONS, LIST, NIL, S,
};
use crate::core::typed::core_fn_sig;
use prism_common::worklist::{try_run, Descend, Stack, Stk};
use prism_syntax::names;

// Name prefix for a generated structural `show` function, completed by the
// type's injective mangling.
const SHOW_FN_PREFIX: &str = "_show_";

impl Elab<'_> {
    fn record_show_sig(&mut self, name: &str, input: Type) -> Result<(), Error> {
        let signature =
            core_fn_sig(&Type::fun(vec![input], Type::Str), Vec::new()).map_err(|error| {
                Error::InternalInvariant(format!("generated show signature: {error}"))
            })?;
        self.show_sigs.insert(Sym::from(name), signature);
        Ok(())
    }

    // Like `local_ty`, but for printing: resolve the print-site type to a
    // concrete printable monotype, or None when the caller must fall back to the
    // integer printer. See `default_printable` for the defaulting rationale.
    pub(super) fn printable_ty(&self, e: &S<Expr<CorePhase>>, locals: &Locals) -> Option<Type> {
        // Default each candidate type to a printable monotype and take the first
        // that resolves. Both a generalized scheme `forall a. List(a)` and an
        // under-determined `List(?n)` describe a provably empty container (the
        // free theorem: nothing could have built a `Cons`/`Some`), so their
        // leaves default to Int and the spine prints as the interpreter's does.
        // A *free* rigid var is an enclosing function's parameter, which needs
        // runtime type info, so it stays unresolved and the caller falls back.
        self.hir
            .node_type(e.id)
            .cloned()
            .and_then(default_printable)
            .or_else(|| self.local_ty(e, locals).and_then(default_printable))
    }

    // Direct lowering of a `print`/`println` argument to the runtime printer,
    // used when no `Output` handler is in scope (a prelude-free program). The
    // value reaches the printer immediately, so output is not interceptable.
    pub(super) fn print_dispatch(
        &mut self,
        v: Value,
        arg_expr: &S<Expr<CorePhase>>,
        locals: &Locals,
    ) -> Result<Comp, Error> {
        Ok(match self.printable_ty(arg_expr, locals) {
            Some(Type::Float) => Comp::Io(IoOp::PrintF, vec![v]),
            Some(Type::Str) => Comp::Io(IoOp::PrintS, vec![v]),
            // Int prints through the runtime integer printer.
            Some(Type::Int) => Comp::Io(IoOp::Print, vec![v]),
            // A free rigid var (an enclosing parameter): no static type to
            // print. Reject at compile time, exactly as the `Output`-routed
            // `display_comp` sibling does. Whether a `print(x)` of a polymorphic
            // `x` is legal must not depend on whether a world handler happens to
            // be in scope, and a value with no static type cannot be shown
            // consistently across tiers; the fix requires a `Show` constraint
            // and `show`, not a raw-printer guess.
            None => return Err(polymorphic_print(arg_expr.span)),
            // Everything else (ADTs, tuples, lists, I64/U64/Bool, Unit) reuses the
            // type-directed structural printer so native matches the interpreter.
            // A known-but-unshowable type (e.g. a function) is a hard error here,
            // not a silent fall-through to the raw printer that would garble it.
            Some(ty) => {
                let show = self.show_for_type(v, &ty, arg_expr.span)?;
                let s = self.fresh();
                Comp::Bind(
                    Box::new(show),
                    s.clone().into(),
                    Box::new(Comp::Io(IoOp::PrintS, vec![Value::Var(s.into())])),
                )
            }
        })
    }

    // Lower a `print`/`println` call to a perform of the `Output` capability so
    // the output is interceptable (run_io discharges it to the real printer,
    // replay/durable drop it during a replayed prefix). The type-directed show
    // stays here at the call site: Float and structural types are pre-rendered to
    // a String because the runtime printer behind `prim_print` cannot show them,
    // while Int/Str/unknown values pass through raw (it self-dispatches on the
    // cell tag). `newline` selects `out_println` over `out_print`.
    pub(super) fn out_perform(
        &mut self,
        v: Value,
        arg_expr: &S<Expr<CorePhase>>,
        locals: &Locals,
        newline: bool,
    ) -> Result<Comp, Error> {
        // The `Output` ops carry a `String`, so the value is rendered here at the
        // call site where its type is concrete, then handed to the op.
        let val = self.display_comp(v, arg_expr, locals)?;
        let op = names::output_op(newline);
        let s = self.fresh();
        Ok(Comp::Bind(
            Box::new(val),
            s.clone().into(),
            Box::new(Comp::Do(op.into(), vec![Value::Var(s.into())])),
        ))
    }

    // The type-directed "display" rendering of a value to a `String`, shared by
    // `print`/`println` and by string interpolation. It renders a top-level
    // `String` raw (a message or interpolated string is inserted verbatim, not
    // quoted); only nested strings inside a structure quote, matching `Show`.
    // This is the documented "magic" printer; `show` is the canonical,
    // dictionary-dispatched one. It requires a concrete type: a polymorphic hole
    // is handled by the caller (dictionary-or-reject, exactly like a polymorphic
    // `print`), never silently rendered as an integer.
    pub(super) fn display_comp(
        &mut self,
        v: Value,
        arg_expr: &S<Expr<CorePhase>>,
        locals: &Locals,
    ) -> Result<Comp, Error> {
        Ok(match self.printable_ty(arg_expr, locals) {
            Some(Type::Str) => Comp::Return(v),
            Some(Type::Float) => Comp::StrBuiltin(Builtin::ShowFloat, vec![v]),
            Some(Type::Int) => Comp::StrBuiltin(Builtin::ShowInt, vec![v]),
            Some(ty) => self.show_for_type(v, &ty, arg_expr.span)?,
            // A free rigid var (an enclosing parameter): no static type to
            // render. Reaching here means the caller expected a concrete type;
            // reject rather than assume Int, which would misread a non-Int value
            // and diverge native output from the interpreter.
            None => return Err(polymorphic_print(arg_expr.span)),
        })
    }

    // Emit a print of an already-rendered `String` computation. Mirrors the two
    // routing modes of the concrete-type path: through the interceptable `Output`
    // capability when a world handler is in scope, else straight to the runtime
    // string printer. Used for the polymorphic (dictionary-rendered) print.
    pub(super) fn print_string(&mut self, shown: Comp, newline: bool) -> Comp {
        let s = self.fresh();
        let tail = if self.route_output {
            let op = names::output_op(newline);
            Comp::Do(op.into(), vec![Value::Var(s.clone().into())])
        } else {
            let put = Comp::Io(IoOp::PrintS, vec![Value::Var(s.clone().into())]);
            if newline {
                Comp::Bind(
                    Box::new(put),
                    self.fresh().into(),
                    Box::new(Comp::Io(IoOp::PrintNl, vec![])),
                )
            } else {
                put
            }
        };
        Comp::Bind(Box::new(shown), s.into(), Box::new(tail))
    }

    pub(super) fn show_for_type(&mut self, v: Value, ty: &Type, span: Span) -> Result<Comp, Error> {
        Stack::new()
            .enter(|stk| self.show_on(stk, v, ty, span))
            .finish()
    }

    async fn show_on(
        &mut self,
        stk: &mut Stk,
        v: Value,
        ty: &Type,
        span: Span,
    ) -> Result<Comp, Error> {
        Ok(match ty {
            Type::Int => Comp::StrBuiltin(Builtin::ShowInt, vec![v]),
            Type::I64 => Comp::StrBuiltin(Builtin::ShowI64, vec![v]),
            Type::U64 => Comp::StrBuiltin(Builtin::ShowU64, vec![v]),
            Type::Bool => Comp::StrBuiltin(Builtin::ShowBool, vec![v]),
            Type::Float => Comp::StrBuiltin(Builtin::ShowFloat, vec![v]),
            Type::Char => Comp::StrBuiltin(Builtin::ShowChar, vec![v]),
            // A nested string renders quoted and escaped, matching the `Show`
            // instance. A top-level `print`/`show` of a bare string is handled
            // by the caller before it reaches here, so it stays raw.
            Type::Str => Comp::Call(names::STR_ESCAPE_FN.into(), vec![v]),
            Type::Unit => Comp::Return(Value::Str("()".into())),
            Type::Con(name, args) => Comp::Call(
                self.ensure_show_con(stk, name.as_str(), args, span)
                    .await?
                    .into(),
                vec![v],
            ),
            Type::Tuple(tys) => Comp::Call(
                self.ensure_show_tuple(stk, tys, span).await?.into(),
                vec![v],
            ),
            other => return Err(unshowable(Some(other), span)),
        })
    }

    pub(super) fn concat_comps(&mut self, comps: Vec<Comp>) -> Comp {
        let mut binds = Vec::new();
        let mut vars = Vec::new();
        for c in comps {
            let v = self.fresh();
            binds.push((c, v.clone()));
            vars.push(Value::Var(v.into()));
        }
        let mut it = vars.into_iter();
        let Some(first) = it.next() else {
            return Comp::Return(Value::Str(String::new()));
        };
        let Some(second) = it.next() else {
            return wrap_binds(binds, Comp::Return(first));
        };
        let mut acc = Comp::StrBuiltin(Builtin::Concat, vec![first, second]);
        for v in it {
            let r = self.fresh();
            acc = Comp::Bind(
                Box::new(acc),
                r.clone().into(),
                Box::new(Comp::StrBuiltin(
                    Builtin::Concat,
                    vec![Value::Var(r.into()), v],
                )),
            );
        }
        wrap_binds(binds, acc)
    }

    // The rendering for one constructor, matching the derived `Show` instance
    // (kept in lockstep by `print_show_consistency`): a nullary constructor is
    // its bare name, a record constructor prints `Name { f = v, ... }`, and a
    // positional one prints `Name(v, ...)`. `fields` is empty unless the
    // constructor has named fields.
    pub(super) async fn show_arm_body(
        &mut self,
        stk: &mut Stk,
        label: String,
        field_tys: &[Type],
        fields: &[Sym],
        span: Span,
    ) -> Result<(Vec<String>, Comp), Error> {
        let fvars: Vec<String> = (0..field_tys.len()).map(|i| format!("_f{i}")).collect();
        if field_tys.is_empty() {
            return Ok((fvars, Comp::Return(Value::Str(label))));
        }
        let record = fields.len() == field_tys.len();
        let mut comps = vec![Comp::Return(Value::Str(if record {
            format!("{label} {{ ")
        } else {
            format!("{label}(")
        }))];
        for (i, (fv, fty)) in fvars.iter().zip(field_tys).enumerate() {
            if i > 0 {
                comps.push(Comp::Return(Value::Str(", ".into())));
            }
            if record {
                comps.push(Comp::Return(Value::Str(format!("{} = ", fields[i]))));
            }
            let field = Value::Var(fv.clone().into());
            comps.push(
                stk.descend(|stk| self.show_on(stk, field, fty, span))
                    .await?,
            );
        }
        comps.push(Comp::Return(Value::Str(if record {
            " }".into()
        } else {
            ")".into()
        })));
        let body = self.concat_comps(comps);
        Ok((fvars, body))
    }

    pub(super) async fn ensure_show_con(
        &mut self,
        stk: &mut Stk,
        name: &str,
        args: &[Type],
        span: Span,
    ) -> Result<String, Error> {
        let mangled = mangle_con(name, args)
            .ok_or_else(|| unshowable(Some(&Type::Con(name.into(), args.to_vec())), span))?;
        let fname = format!("{SHOW_FN_PREFIX}{mangled}");
        if self.show_seen.contains(&fname) {
            return Ok(fname);
        }
        self.show_seen.insert(fname.clone());
        if name == LIST {
            if let [elem] = args {
                return self.ensure_show_list(stk, fname, elem, span).await;
            }
        }
        let ctor_names = self
            .checked
            .defs
            .data
            .get(name)
            .map_or_default(|d| d.ctors.clone());
        let mut arms = Vec::new();
        for cn in ctor_names {
            let info = self.ctors.get(&cn).cloned().ok_or_else(|| {
                Error::InternalInvariant(format!("data decl names ctor `{cn}` with no CtorInfo"))
            })?;
            let subst: BTreeMap<String, Type> = info
                .params
                .into_iter()
                .map(|p| p.to_string())
                .zip(args.iter().cloned())
                .collect();
            let field_tys: Vec<Type> = info.args.iter().map(|a| subst_ty(a, &subst)).collect();
            let (fvars, body) = self
                .show_arm_body(stk, cn.clone(), &field_tys, &info.fields, span)
                .await?;
            let subs = fvars
                .iter()
                .map(|fv| Spanned {
                    id: NodeId::DUMMY,
                    synth: false,
                    node: Pattern::Var(fv.clone()),
                    span: Span::new(0, 0),
                })
                .collect();
            arms.push((Pattern::Ctor(cn, subs), body));
        }
        let body = self.compile_match(Value::Var("_sv".into()), arms)?;
        self.record_show_sig(&fname, Type::Con(Sym::from(name), args.to_vec()))?;
        self.show_fns.push(CoreFn {
            name: fname.clone().into(),
            params: vec!["_sv".into()],
            dict_arity: 0,
            body,
        });
        Ok(fname)
    }

    pub(super) async fn ensure_show_list(
        &mut self,
        stk: &mut Stk,
        fname: String,
        elem: &Type,
        span: Span,
    ) -> Result<String, Error> {
        let tail = format!("{fname}_tl");
        let pvar = |n: &str| Spanned {
            id: NodeId::DUMMY,
            synth: false,
            node: Pattern::Var(n.into()),
            span: Span::new(0, 0),
        };
        for (fun, sep, end) in [(&fname, "[", "[]"), (&tail, ", ", "]")] {
            let head = Value::Var("_h".into());
            let head = stk
                .descend(|stk| self.show_on(stk, head, elem, span))
                .await?;
            let cons = self.concat_comps(vec![
                Comp::Return(Value::Str(sep.into())),
                head,
                Comp::Call(tail.clone().into(), vec![Value::Var("_t".into())]),
            ]);
            let arms = vec![
                (
                    Pattern::Ctor(NIL.into(), vec![]),
                    Comp::Return(Value::Str(end.into())),
                ),
                (
                    Pattern::Ctor(CONS.into(), vec![pvar("_h"), pvar("_t")]),
                    cons,
                ),
            ];
            let body = self.compile_match(Value::Var("_sv".into()), arms)?;
            self.record_show_sig(fun, Type::Con(Sym::from(LIST), vec![elem.clone()]))?;
            self.show_fns.push(CoreFn {
                name: fun.clone().into(),
                params: vec!["_sv".into()],
                dict_arity: 0,
                body,
            });
        }
        Ok(fname)
    }

    pub(super) async fn ensure_show_tuple(
        &mut self,
        stk: &mut Stk,
        tys: &[Type],
        span: Span,
    ) -> Result<String, Error> {
        let tup = Type::Tuple(tys.to_vec());
        let mangled = mangle_ty(&tup).ok_or_else(|| unshowable(Some(&tup), span))?;
        let fname = format!("{SHOW_FN_PREFIX}{mangled}");
        if self.show_seen.contains(&fname) {
            return Ok(fname);
        }
        self.show_seen.insert(fname.clone());
        let fvars: Vec<String> = (0..tys.len()).map(|i| format!("_f{i}")).collect();
        let mut comps = vec![Comp::Return(Value::Str("(".into()))];
        for (i, (fv, fty)) in fvars.iter().zip(tys).enumerate() {
            if i > 0 {
                comps.push(Comp::Return(Value::Str(", ".into())));
            }
            let field = Value::Var(fv.clone().into());
            comps.push(
                stk.descend(|stk| self.show_on(stk, field, fty, span))
                    .await?,
            );
        }
        comps.push(Comp::Return(Value::Str(")".into())));
        let body = self.concat_comps(comps);
        let subs = fvars
            .iter()
            .map(|fv| Spanned {
                id: NodeId::DUMMY,
                synth: false,
                node: Pattern::Var(fv.clone()),
                span: Span::new(0, 0),
            })
            .collect();
        let arm = (Pattern::Tuple(subs), body);
        let cased = self.compile_match(Value::Var("_sv".into()), vec![arm])?;
        self.record_show_sig(&fname, tup)?;
        self.show_fns.push(CoreFn {
            name: fname.clone().into(),
            params: vec!["_sv".into()],
            dict_arity: 0,
            body: cased,
        });
        Ok(fname)
    }
}

// Resolve a print-site type to a concrete printable monotype, or None when it
// still mentions a free rigid var (an enclosing parameter). Leading `forall`s
// are locally quantified, so their vars label empty containers and default to
// Int along with any free existentials.
fn default_printable(t: Type) -> Option<Type> {
    // A local var (existential or generalized) is safe to default only when it
    // is guarded by an ADT constructor: there it is the element of a container
    // the free theorem proves empty, so its show is dead code. A bare or
    // tuple-component local var is a *present* value (a not-yet-generalized
    // parameter), which would be miscompiled, so bail.
    if !local_guarded(&t) {
        return None;
    }
    let t = strip_foralls(t);
    let mut ex = BTreeSet::new();
    t.free_exist(&mut ex);
    let d = ex.iter().fold(t, |t, v| t.subst_exist(*v, &Type::Int));
    (!has_var(&d)).then_some(d)
}

// Whether every local var (an existential, or a var bound by a `forall` within
// this type) appears only under an ADT constructor. A free rigid var (an
// enclosing parameter) is left for `has_var` to reject after defaulting.
fn local_guarded(t: &Type) -> bool {
    // A pending entry is a type and whether a constructor encloses it, or
    // `None` where the innermost `forall` binder goes out of scope.
    let (mut pending, mut bound) = (vec![Some((t, false))], Vec::new());
    while let Some(entry) = pending.pop() {
        let Some((t, under_con)) = entry else {
            bound.pop();
            continue;
        };
        let fields = |under_con| move |p| Some((p, under_con));
        match t {
            Type::Exist(_) if !under_con => return false,
            Type::Var(n) if bound.contains(n) && !under_con => return false,
            Type::Con(_, ps) => pending.extend(ps.iter().map(fields(true))),
            Type::Tuple(ps) => pending.extend(ps.iter().map(fields(under_con))),
            Type::Fun(ps, _, r) => {
                pending.extend(ps.iter().chain([&**r]).map(fields(under_con)));
            }
            Type::Forall(n, b) => {
                bound.push(*n);
                pending.extend([None, Some((&**b, under_con))]);
            }
            Type::RowForall(_, b) => pending.push(Some((b, under_con))),
            _ => {}
        }
    }
    true
}

// Eliminate every (possibly nested) `forall` by defaulting its bound var to Int;
// each is a local generalization labelling an empty container.
fn strip_foralls(mut t: Type) -> Type {
    let mut pending = vec![&mut t];
    while let Some(target) = pending.pop() {
        while let Type::Forall(n, body) = target {
            *target = body.subst_var(*n, &Type::Int);
        }
        match target {
            Type::RowForall(_, body) => pending.push(body),
            Type::Con(_, args) | Type::Tuple(args) => pending.extend(args),
            Type::Fun(args, _, result) => {
                pending.push(result);
                pending.extend(args);
            }
            _ => {}
        }
    }
    t
}

// Whether a type still mentions a rigid type variable, which the structural
// printer cannot resolve without runtime type information.
fn has_var(t: &Type) -> bool {
    let mut pending = vec![t];
    while let Some(t) = pending.pop() {
        match t {
            Type::Var(_) => return true,
            Type::Con(_, ps) | Type::Tuple(ps) => pending.extend(ps),
            Type::Fun(ps, _, r) => pending.extend(ps.iter().chain([&**r])),
            Type::Forall(_, b) | Type::RowForall(_, b) => pending.push(b),
            _ => {}
        }
    }
    false
}

// A `print`/`println` whose argument type is still a free rigid variable (an
// enclosing function's parameter, not a defaultable empty container) has no
// static show: no type here could render the value, and lowering it to the raw
// printer would abort at runtime on a structural cell. Rejected at the print
// call site; the raw-printer runtime trap remains behind it as defense in depth.
pub(super) fn polymorphic_print(span: Span) -> Error {
    Error::Type(TypeError::TypeFailure {
        span,
        msg: "cannot print a value of polymorphic type: its type is not known \
              here, so no printer can render it. Use `show(x)` with a `Show` \
              constraint, or annotate the argument with a concrete type"
            .into(),
        origin: None,
    })
}

fn unshowable(ty: Option<&Type>, span: Span) -> Error {
    let is_fn = |t: &Type| {
        let mut t = t;
        while let Type::Forall(_, inner) | Type::RowForall(_, inner) = t {
            t = inner;
        }
        matches!(t, Type::Fun(..))
    };
    let msg = match ty {
        Some(t) if is_fn(t) => format!("cannot show a function of type {}", t.show()),
        _ => "cannot infer the type to show; annotate the argument, e.g. (e : List(Int))".into(),
    };
    Error::Type(TypeError::TypeFailure {
        span,
        msg,
        origin: None,
    })
}

// An injective mangling of a showable type into a `_show_*` function name.
// `None` for a type with no derivable `show` (a function or a quantified type
// nested in a structure): collapsing those to one key would alias distinct
// generated show functions, so the caller turns `None` into an `unshowable`
// diagnostic instead.
fn mangle_ty(ty: &Type) -> Option<String> {
    mangle(Mangle::Type(ty))
}

// A pending step of a mangling: a type, a constructor applied to arguments, or
// the join of a head with that many finished argument manglings.
enum Mangle<'a> {
    Type(&'a Type),
    Con(&'a str, &'a [Type]),
    Join(String, usize),
}

fn mangle(root: Mangle<'_>) -> Option<String> {
    let done = try_run(root, |step, steps, done: &mut Vec<String>| {
        let (head, args) = match step {
            Mangle::Join(mut head, count) => {
                for chunk in done.split_off(done.len() - count) {
                    mangle_chunk(&mut head, &chunk);
                }
                done.push(head);
                return Ok(());
            }
            Mangle::Con(name, args) => {
                let mut head = String::new();
                mangle_chunk(&mut head, name);
                (head, args)
            }
            Mangle::Type(Type::Con(n, args)) => {
                steps.push(Mangle::Con(n.as_str(), args));
                return Ok(());
            }
            Mangle::Type(Type::Tuple(tys)) => (format!("Tup{}", tys.len()), tys.as_slice()),
            Mangle::Type(leaf) => {
                done.push(String::from(match leaf {
                    Type::Unit => "Unit",
                    Type::Int => "Int",
                    Type::I64 => "I64",
                    Type::U64 => "U64",
                    Type::Bool => "Bool",
                    Type::Float => "Float",
                    Type::Char => "Char",
                    Type::Str => "Str",
                    _ => return Err(()),
                }));
                return Ok(());
            }
        };
        steps.push(Mangle::Join(head, args.len()));
        steps.extend(args.iter().rev().map(Mangle::Type));
        Ok(())
    });
    done.ok()?.pop()
}

// Length-prefix the name and every argument so the encoding is injective:
// distinct types never produce the same key, so generated show functions cannot
// alias. A bare `_` join is ambiguous because type names may contain `_` (`Foo`
// applied to `Bar` and a type named `Foo_Bar` both joining to `Foo_Bar`, so one
// show function served both and the other's values misbehaved). Each
// `{len}_{mangled}` chunk is self-delimiting, so a `_` inside a name can no
// longer read as a structural boundary.
fn mangle_con(name: &str, args: &[Type]) -> Option<String> {
    mangle(Mangle::Con(name, args))
}

// Append a self-delimiting `{len}_{chunk}` so a `_` inside `chunk` cannot be
// read as a boundary.
fn mangle_chunk(s: &mut String, chunk: &str) {
    s.push_str(&chunk.len().to_string());
    s.push('_');
    s.push_str(chunk);
}

#[cfg(test)]
mod tests {
    use super::{default_printable, mangle_ty, subst_ty, BTreeMap, Sym, Type, LIST};
    use crate::stack_gate::{run, DEPTH};

    #[test]
    fn deep_print_site_types_default_and_mangle_on_a_small_stack() {
        run(|| {
            let (a, list) = (Sym::from("a"), Sym::from(LIST));
            let lists = |leaf| (0..DEPTH).fold(leaf, |inner, _| Type::Con(list, vec![inner]));
            let empty = Type::Forall(a, Box::new(lists(Type::Var(a))));
            let ints = lists(Type::Int);
            assert_eq!(default_printable(empty), Some(ints.clone()));
            let params = BTreeMap::from([(a.to_string(), Type::Int)]);
            assert_eq!(subst_ty(&lists(Type::Var(a)), &params), ints);
            let name = mangle_ty(&ints).unwrap();
            assert!(name.starts_with("4_List") && name.ends_with("_Int"));
            assert_eq!(mangle_ty(&lists(Type::Var(a))), None);
        });
    }
}
