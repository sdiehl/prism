//! Structural operations shared by type inference and typed Core.
use super::ty::{EffRow, Label, Type};
use prism_common::{sym::Sym, worklist};
use std::cell::Cell;

/// What a rebuild does with one node.
#[derive(Debug)]
pub enum Step<'a, T> {
    /// Rebuild the node from its rebuilt children.
    Walk,
    /// Put this value in the node's place.
    Done(T),
    /// Rebuild this other tree in the node's place.
    Go(&'a T),
}

/// A structural copy of a type that replaces some of its nodes.
///
/// The hooks see every type and every row cell before its children, left to
/// right. Shallow types are rebuilt on the native stack; past
/// `NATIVE_DEPTH` the rest of the tree moves to a heap work list, so the
/// depth of the input never reaches the native stack.
pub trait Rebuild<'a> {
    fn ty(&mut self, _: &'a Type) -> Step<'a, Type> {
        Step::Walk
    }
    fn row(&mut self, _: &'a EffRow) -> Step<'a, EffRow> {
        Step::Walk
    }
    /// Called on entering and on leaving the body of a quantifier.
    fn scope(&mut self, _binder: &'a Type, _enter: bool) {}
    /// Join a rebuilt application. Reduces by default, since a rebuilt head
    /// may have become a constructor.
    fn app(&mut self, head: Type, argument: Type) -> Type {
        Type::app(head, argument)
    }
}

#[must_use]
pub fn rebuild_type<'a>(hooks: &mut impl Rebuild<'a>, ty: &'a Type) -> Type {
    type_within(hooks, ty, NATIVE_DEPTH)
}

#[must_use]
pub fn rebuild_row<'a>(hooks: &mut impl Rebuild<'a>, row: &'a EffRow) -> EffRow {
    row_within(hooks, row, NATIVE_DEPTH)
}

fn type_within<'a, R: Rebuild<'a>>(hooks: &mut R, mut ty: &'a Type, fuel: u32) -> Type {
    let Some(fuel) = fuel.checked_sub(1) else {
        let Rebuilt::Type(out) = rebuild_on_heap(hooks, RebuildTask::Type(ty)) else {
            unreachable!("a type rebuilds to a type")
        };
        return out;
    };
    loop {
        match hooks.ty(ty) {
            Step::Walk => break,
            Step::Done(out) => return out,
            Step::Go(next) => ty = next,
        }
    }
    if let Some(leaf) = ty.leaf_copy() {
        return leaf;
    }
    let fields = |hooks: &mut R, items: &'a [Type]| -> Vec<Type> {
        items
            .iter()
            .map(|item| type_within(hooks, item, fuel))
            .collect()
    };
    match ty {
        Type::Forall(name, body) | Type::RowForall(name, body) => {
            hooks.scope(ty, true);
            let body = Box::new(type_within(hooks, body, fuel));
            hooks.scope(ty, false);
            if matches!(ty, Type::Forall(..)) {
                Type::Forall(*name, body)
            } else {
                Type::RowForall(*name, body)
            }
        }
        Type::OrNull(inner) => Type::OrNull(Box::new(type_within(hooks, inner, fuel))),
        Type::Coeffect(inner, row) => {
            Type::Coeffect(Box::new(type_within(hooks, inner, fuel)), row.clone())
        }
        Type::App(head, argument) => {
            let head = type_within(hooks, head, fuel);
            let argument = type_within(hooks, argument, fuel);
            hooks.app(head, argument)
        }
        Type::Con(name, arguments) => Type::Con(*name, fields(hooks, arguments)),
        Type::Tuple(items) => Type::Tuple(fields(hooks, items)),
        Type::UnboxedTuple(items) => Type::UnboxedTuple(fields(hooks, items)),
        Type::UnboxedRecord(items) => Type::UnboxedRecord(
            items
                .iter()
                .map(|(name, item)| (*name, type_within(hooks, item, fuel)))
                .collect(),
        ),
        Type::Fun(params, effects, result) => {
            let params = fields(hooks, params);
            let effects = row_within(hooks, effects, fuel);
            Type::Fun(params, effects, Box::new(type_within(hooks, result, fuel)))
        }
        Type::Row(row) => Type::Row(row_within(hooks, row, fuel)),
        _ => unreachable!("leaf copied before descent"),
    }
}

// The spine is a loop on either path. Only label arguments nest.
fn row_within<'a, R: Rebuild<'a>>(hooks: &mut R, mut row: &'a EffRow, fuel: u32) -> EffRow {
    let mut labels = Vec::new();
    let tail = loop {
        match hooks.row(row) {
            Step::Walk => {}
            Step::Done(out) => break out,
            Step::Go(next) => {
                row = next;
                continue;
            }
        }
        match row {
            EffRow::Empty => break EffRow::Empty,
            EffRow::Var(name) => break EffRow::Var(*name),
            EffRow::Exist(id) => break EffRow::Exist(*id),
            EffRow::Extend(label, rest) => {
                let args = label.args.iter();
                labels.push(Label {
                    name: label.name,
                    args: args.map(|arg| type_within(hooks, arg, fuel)).collect(),
                });
                row = rest;
            }
        }
    };
    labels
        .into_iter()
        .rev()
        .fold(tail, |rest, label| EffRow::Extend(label, Box::new(rest)))
}

enum RebuildTask<'a> {
    Type(&'a Type),
    Row(&'a EffRow),
    /// Reassemble a node of this shape from its rebuilt children.
    Join(&'a Type),
    Extend(Sym, usize),
}

enum Rebuilt {
    Type(Type),
    Row(EffRow),
}

fn pop_type(output: &mut Vec<Rebuilt>) -> Type {
    let Some(Rebuilt::Type(ty)) = output.pop() else {
        unreachable!("the rebuild work list preserves result kinds")
    };
    ty
}

fn pop_row(output: &mut Vec<Rebuilt>) -> EffRow {
    let Some(Rebuilt::Row(row)) = output.pop() else {
        unreachable!("the rebuild work list preserves result kinds")
    };
    row
}

fn pop_types(output: &mut Vec<Rebuilt>, count: usize) -> Vec<Type> {
    let start = output.len() - count;
    let types = output.drain(start..).map(|node| {
        let Rebuilt::Type(ty) = node else {
            unreachable!("the rebuild work list preserves result kinds")
        };
        ty
    });
    types.collect()
}

fn rebuild_on_heap<'a, R: Rebuild<'a>>(hooks: &mut R, root: RebuildTask<'a>) -> Rebuilt {
    let mut output = worklist::run(root, |task, work, output| match task {
        RebuildTask::Type(mut ty) => {
            loop {
                match hooks.ty(ty) {
                    Step::Walk => break,
                    Step::Done(out) => return output.push(Rebuilt::Type(out)),
                    Step::Go(next) => ty = next,
                }
            }
            if let Some(leaf) = ty.leaf_copy() {
                return output.push(Rebuilt::Type(leaf));
            }
            work.push(RebuildTask::Join(ty));
            match ty {
                Type::Forall(_, inner) | Type::RowForall(_, inner) => {
                    hooks.scope(ty, true);
                    work.push(RebuildTask::Type(inner));
                }
                Type::OrNull(inner) | Type::Coeffect(inner, _) => {
                    work.push(RebuildTask::Type(inner));
                }
                Type::App(head, argument) => {
                    work.push(RebuildTask::Type(argument));
                    work.push(RebuildTask::Type(head));
                }
                Type::Con(_, items) | Type::Tuple(items) | Type::UnboxedTuple(items) => {
                    work.extend(items.iter().rev().map(RebuildTask::Type));
                }
                Type::UnboxedRecord(items) => {
                    work.extend(items.iter().rev().map(|(_, ty)| RebuildTask::Type(ty)));
                }
                Type::Fun(params, effects, result) => {
                    work.push(RebuildTask::Type(result));
                    work.push(RebuildTask::Row(effects));
                    work.extend(params.iter().rev().map(RebuildTask::Type));
                }
                Type::Row(row) => work.push(RebuildTask::Row(row)),
                _ => unreachable!("leaf copied before descent"),
            }
        }
        RebuildTask::Row(mut row) => {
            loop {
                match hooks.row(row) {
                    Step::Walk => break,
                    Step::Done(out) => return output.push(Rebuilt::Row(out)),
                    Step::Go(next) => row = next,
                }
            }
            match row {
                EffRow::Empty => output.push(Rebuilt::Row(EffRow::Empty)),
                EffRow::Var(name) => output.push(Rebuilt::Row(EffRow::Var(*name))),
                EffRow::Exist(id) => output.push(Rebuilt::Row(EffRow::Exist(*id))),
                EffRow::Extend(label, rest) => {
                    work.push(RebuildTask::Extend(label.name, label.args.len()));
                    work.push(RebuildTask::Row(rest));
                    work.extend(label.args.iter().rev().map(RebuildTask::Type));
                }
            }
        }
        RebuildTask::Extend(name, count) => {
            let rest = Box::new(pop_row(output));
            let args = pop_types(output, count);
            output.push(Rebuilt::Row(EffRow::Extend(Label { name, args }, rest)));
        }
        RebuildTask::Join(shape) => {
            let ty = match shape {
                Type::Forall(name, _) | Type::RowForall(name, _) => {
                    hooks.scope(shape, false);
                    let body = Box::new(pop_type(output));
                    if matches!(shape, Type::Forall(..)) {
                        Type::Forall(*name, body)
                    } else {
                        Type::RowForall(*name, body)
                    }
                }
                Type::OrNull(_) => Type::OrNull(Box::new(pop_type(output))),
                Type::Coeffect(_, row) => Type::Coeffect(Box::new(pop_type(output)), row.clone()),
                Type::App(..) => {
                    let argument = pop_type(output);
                    hooks.app(pop_type(output), argument)
                }
                Type::Con(name, items) => Type::Con(*name, pop_types(output, items.len())),
                Type::Tuple(items) => Type::Tuple(pop_types(output, items.len())),
                Type::UnboxedTuple(items) => Type::UnboxedTuple(pop_types(output, items.len())),
                Type::UnboxedRecord(items) => {
                    let names = items.iter().map(|(name, _)| *name);
                    Type::UnboxedRecord(names.zip(pop_types(output, items.len())).collect())
                }
                Type::Fun(params, ..) => {
                    let result = Box::new(pop_type(output));
                    let effects = pop_row(output);
                    Type::Fun(pop_types(output, params.len()), effects, result)
                }
                Type::Row(_) => Type::Row(pop_row(output)),
                _ => unreachable!("only a branch is reassembled"),
            };
            output.push(Rebuilt::Type(ty));
        }
    });
    output.pop().expect("a rebuild produces one result")
}

#[must_use]
pub(crate) fn clone_type(ty: &Type) -> Type {
    ty.clone()
}

#[must_use]
pub(crate) fn clone_effect_row(row: &EffRow) -> EffRow {
    row.clone()
}

pub(crate) fn rename_type_variable(ty: &Type, old: Sym, fresh: Sym) -> Type {
    ty.subst_var(old, &Type::Var(fresh))
}

pub(crate) fn rename_row_variable_in_type(ty: &Type, old: Sym, fresh: Sym) -> Type {
    ty.subst_row_var(old, &EffRow::Var(fresh))
}

pub(crate) fn rename_type_variable_in_row(row: &EffRow, old: Sym, fresh: Sym) -> EffRow {
    let fresh = Type::Var(fresh);
    row.replace_free(&|name| (name == old).then_some(&fresh), &|_| None)
}

pub(crate) fn rename_row_variable_in_row(row: &EffRow, old: Sym, fresh: Sym) -> EffRow {
    row.subst_row_var(old, &EffRow::Var(fresh))
}

impl Type {
    // The common case is a primitive or a type variable. Keep those out
    // of the traversal stacks even inside a function or a constructor.
    const fn leaf_copy(&self) -> Option<Self> {
        Some(match self {
            Self::Unit => Self::Unit,
            Self::Int => Self::Int,
            Self::I64 => Self::I64,
            Self::U64 => Self::U64,
            Self::Float => Self::Float,
            Self::Char => Self::Char,
            Self::Bool => Self::Bool,
            Self::Str => Self::Str,
            Self::Var(n) => Self::Var(*n),
            Self::Nat(n) => Self::Nat(*n),
            Self::Exist(n) => Self::Exist(*n),
            _ => return None,
        })
    }

    const fn is_leaf(&self) -> bool {
        matches!(
            self,
            Self::Int
                | Self::I64
                | Self::U64
                | Self::Bool
                | Self::Float
                | Self::Char
                | Self::Str
                | Self::Unit
                | Self::Exist(_)
                | Self::Var(_)
                | Self::Nat(_)
        )
    }
    fn flat_fields(fields: &[Self]) -> bool {
        fields.iter().all(Self::is_leaf)
    }
}

// Unlike substitution, a copy never changes shape. Write into the final
// destinations directly, queuing only branches that still need children.
#[derive(Default)]
struct Copies<'a> {
    pending: Vec<(&'a Type, &'a mut Type)>,
}

impl<'a> Copies<'a> {
    fn fields(&mut self, src: &'a [Type], dst: &'a mut Vec<Type>) {
        dst.reserve_exact(src.len());
        let mut branch = false;
        for item in src {
            if let Some(leaf) = item.leaf_copy() {
                dst.push(leaf);
            } else {
                branch = true;
                dst.push(Type::Unit);
            }
        }
        if branch {
            self.pending
                .extend(src.iter().zip(dst).filter(|(item, _)| !item.is_leaf()));
        }
    }

    fn row(&mut self, mut src: &'a EffRow, mut dst: &'a mut EffRow) {
        loop {
            match src {
                EffRow::Empty => return,
                EffRow::Exist(n) => {
                    *dst = EffRow::Exist(*n);
                    return;
                }
                EffRow::Var(n) => {
                    *dst = EffRow::Var(*n);
                    return;
                }
                EffRow::Extend(label, tail) => {
                    *dst = EffRow::Extend(Label::bare(label.name), Box::new(EffRow::Empty));
                    let EffRow::Extend(out, next) = dst else {
                        unreachable!()
                    };
                    self.fields(&label.args, &mut out.args);
                    src = tail;
                    dst = next;
                }
            }
        }
    }

    fn copy(&mut self, mut src: &'a Type, mut dst: &'a mut Type) {
        loop {
            if let Some(leaf) = src.leaf_copy() {
                *dst = leaf;
                return;
            }
            match src {
                Type::Con(_, fields) | Type::Tuple(fields) | Type::UnboxedTuple(fields) => {
                    *dst = match src {
                        Type::Con(name, _) => Type::Con(*name, Vec::new()),
                        Type::Tuple(_) => Type::Tuple(Vec::new()),
                        _ => Type::UnboxedTuple(Vec::new()),
                    };
                    let (Type::Con(_, out) | Type::Tuple(out) | Type::UnboxedTuple(out)) = dst
                    else {
                        unreachable!()
                    };
                    self.fields(fields, out);
                    return;
                }
                Type::Fun(args, row, result) => {
                    *dst = Type::Fun(Vec::new(), EffRow::Empty, Box::new(Type::Unit));
                    let Type::Fun(params, effects, out) = dst else {
                        unreachable!()
                    };
                    self.fields(args, params);
                    self.row(row, effects);
                    src = result;
                    dst = out;
                }
                Type::Forall(_, inner)
                | Type::RowForall(_, inner)
                | Type::OrNull(inner)
                | Type::Coeffect(inner, _) => {
                    let child = Box::new(Type::Unit);
                    *dst = match src {
                        Type::Forall(n, _) => Type::Forall(*n, child),
                        Type::RowForall(n, _) => Type::RowForall(*n, child),
                        Type::Coeffect(_, r) => Type::Coeffect(child, r.clone()),
                        _ => Type::OrNull(child),
                    };
                    let (Type::Forall(_, out)
                    | Type::RowForall(_, out)
                    | Type::OrNull(out)
                    | Type::Coeffect(out, _)) = dst
                    else {
                        unreachable!()
                    };
                    src = inner;
                    dst = out;
                }
                Type::Row(row) => {
                    *dst = Type::Row(EffRow::Empty);
                    let Type::Row(out) = dst else { unreachable!() };
                    self.row(row, out);
                    return;
                }
                Type::App(head, argument) => {
                    *dst = Type::App(Box::new(Type::Unit), Box::new(Type::Unit));
                    let Type::App(h, a) = dst else { unreachable!() };
                    self.pending.push((argument, a));
                    src = head;
                    dst = h;
                }
                Type::UnboxedRecord(fields) => {
                    *dst =
                        Type::UnboxedRecord(fields.iter().map(|(n, _)| (*n, Type::Unit)).collect());
                    let Type::UnboxedRecord(out) = dst else {
                        unreachable!()
                    };
                    self.pending.extend(
                        fields
                            .iter()
                            .zip(out)
                            .map(|((_, item), (_, target))| (item, target)),
                    );
                    return;
                }
                _ => unreachable!("leaf copied before descent"),
            }
        }
    }

    fn finish(mut self) {
        while let Some((src, dst)) = self.pending.pop() {
            self.copy(src, dst);
        }
    }
}

/// Native frames one copy or one destruction may nest. Types are shallow
/// in practice, so the common case never reaches the heap work lists.
const NATIVE_DEPTH: u32 = 24;

impl Type {
    fn copy_on_heap(&self) -> Self {
        let mut out = Self::Unit;
        let mut copies = Copies::default();
        copies.copy(self, &mut out);
        copies.finish();
        out
    }

    fn copy_within(&self, fuel: u32) -> Self {
        if let Some(leaf) = self.leaf_copy() {
            return leaf;
        }
        let Some(fuel) = fuel.checked_sub(1) else {
            return self.copy_on_heap();
        };
        let child = |ty: &Self| Box::new(ty.copy_within(fuel));
        let fields =
            |items: &[Self]| -> Vec<Self> { items.iter().map(|ty| ty.copy_within(fuel)).collect() };
        match self {
            Self::Forall(name, body) => Self::Forall(*name, child(body)),
            Self::RowForall(name, body) => Self::RowForall(*name, child(body)),
            Self::OrNull(inner) => Self::OrNull(child(inner)),
            Self::Coeffect(inner, row) => Self::Coeffect(child(inner), row.clone()),
            Self::App(head, argument) => Self::App(child(head), child(argument)),
            Self::Con(name, arguments) => Self::Con(*name, fields(arguments)),
            Self::Tuple(items) => Self::Tuple(fields(items)),
            Self::UnboxedTuple(items) => Self::UnboxedTuple(fields(items)),
            Self::UnboxedRecord(items) => Self::UnboxedRecord(
                items
                    .iter()
                    .map(|(name, ty)| (*name, ty.copy_within(fuel)))
                    .collect(),
            ),
            Self::Fun(params, effects, result) => {
                Self::Fun(fields(params), effects.copy_within(fuel), child(result))
            }
            Self::Row(row) => Self::Row(row.copy_within(fuel)),
            _ => unreachable!("leaf copied before descent"),
        }
    }
}

impl EffRow {
    fn copy_on_heap(&self) -> Self {
        let mut out = Self::Empty;
        let mut copies = Copies::default();
        copies.row(self, &mut out);
        copies.finish();
        out
    }

    fn copy_within(&self, fuel: u32) -> Self {
        match self {
            Self::Empty => Self::Empty,
            Self::Var(name) => Self::Var(*name),
            Self::Exist(id) => Self::Exist(*id),
            Self::Extend(label, tail) => {
                let Some(fuel) = fuel.checked_sub(1) else {
                    return self.copy_on_heap();
                };
                let args = label.args.iter().map(|ty| ty.copy_within(fuel)).collect();
                let label = Label {
                    name: label.name,
                    args,
                };
                Self::Extend(label, Box::new(tail.copy_within(fuel)))
            }
        }
    }
}

impl Clone for Type {
    fn clone(&self) -> Self {
        self.copy_within(NATIVE_DEPTH)
    }
}

impl Clone for EffRow {
    fn clone(&self) -> Self {
        self.copy_within(NATIVE_DEPTH)
    }
}

impl Type {
    /// Move a subtree out of its parent, leaving a leaf for destruction.
    #[must_use]
    pub const fn take(&mut self) -> Self {
        std::mem::replace(self, Self::Unit)
    }

    fn detach(&mut self, pending: &mut Vec<Self>) {
        let push = |child: &mut Self, tasks: &mut Vec<Self>| {
            if !child.is_leaf() {
                tasks.push(child.take());
            }
        };
        match self {
            Self::Forall(_, t) | Self::RowForall(_, t) | Self::OrNull(t) | Self::Coeffect(t, _) => {
                push(t, pending);
            }
            Self::App(h, t) => {
                push(h, pending);
                push(t, pending);
            }
            Self::Con(_, args) | Self::Tuple(args) | Self::UnboxedTuple(args) => {
                if !Self::flat_fields(args) {
                    pending.append(args);
                }
            }
            Self::UnboxedRecord(fields) => pending.extend(fields.drain(..).map(|(_, ty)| ty)),
            Self::Fun(args, row, result) => {
                if !Self::flat_fields(args) {
                    pending.append(args);
                }
                row.detach(pending);
                push(result, pending);
            }
            Self::Row(row) => row.detach(pending),
            Self::Unit
            | Self::Int
            | Self::I64
            | Self::U64
            | Self::Float
            | Self::Char
            | Self::Bool
            | Self::Str
            | Self::Var(_)
            | Self::Nat(_)
            | Self::Exist(_) => {}
        }
    }
}

impl EffRow {
    /// Move a row out of its parent, leaving the empty row.
    #[must_use]
    pub const fn take(&mut self) -> Self {
        std::mem::replace(self, Self::Empty)
    }

    fn detach(&mut self, pending: &mut Vec<Type>) {
        if let Self::Extend(label, tail) = self {
            if !Type::flat_fields(&label.args) {
                pending.append(&mut label.args);
            }
            let mut next = tail.take();
            while let Self::Extend(label, rest) = &mut next {
                if !Type::flat_fields(&label.args) {
                    pending.append(&mut label.args);
                }
                next = rest.take();
            }
        }
    }
}

thread_local! {
    /// Native frames this thread's structural copies and destructors nest.
    static NATIVE_FRAMES: Cell<u32> = const { Cell::new(0) };
}

/// Run `native` one frame deeper while frames remain, else `heap`.
pub(crate) fn at_native_depth<N, R>(node: N, native: fn(N) -> R, heap: fn(N) -> R) -> R {
    NATIVE_FRAMES.with(|depth| {
        let level = depth.get();
        if level < NATIVE_DEPTH {
            depth.set(level + 1);
            let out = native(node);
            depth.set(level);
            out
        } else {
            heap(node)
        }
    })
}

impl Type {
    fn release_child(child: &mut Self) {
        if !child.is_leaf() {
            *child = Self::Unit;
        }
    }

    /// Destroy the children in place, inside the caller's frame.
    fn release(&mut self) {
        match self {
            Self::Forall(_, t) | Self::RowForall(_, t) | Self::OrNull(t) | Self::Coeffect(t, _) => {
                Self::release_child(t);
            }
            Self::App(h, t) => {
                Self::release_child(h);
                Self::release_child(t);
            }
            Self::Con(_, args) | Self::Tuple(args) | Self::UnboxedTuple(args) => args.clear(),
            Self::UnboxedRecord(fields) => fields.clear(),
            Self::Fun(args, row, result) => {
                args.clear();
                row.release();
                Self::release_child(result);
            }
            Self::Row(row) => row.release(),
            _ => {}
        }
    }

    fn release_on_heap(&mut self) {
        let mut pending = Vec::new();
        self.detach(&mut pending);
        while let Some(mut ty) = pending.pop() {
            ty.detach(&mut pending);
        }
    }
}

impl EffRow {
    // The spine is unlinked in a loop either way. Only label arguments nest.
    fn release(&mut self) {
        let mut next = self.take();
        while let Self::Extend(label, rest) = &mut next {
            label.args.clear();
            let tail = rest.take();
            next = tail;
        }
    }

    fn release_on_heap(&mut self) {
        let mut pending = Vec::new();
        self.detach(&mut pending);
        while let Some(mut ty) = pending.pop() {
            ty.detach(&mut pending);
        }
    }

    fn is_unlinked(&self) -> bool {
        match self {
            Self::Extend(label, tail) => {
                label.args.is_empty() && !matches!(**tail, Self::Extend(..))
            }
            _ => true,
        }
    }
}

// The field destructors would recurse once per level of nesting. Destroy
// the children here instead, where the nesting can be counted, and switch
// to the heap list before a deep tree outruns the native stack.
impl Drop for Type {
    fn drop(&mut self) {
        if !self.is_leaf() {
            at_native_depth(self, Self::release, Self::release_on_heap);
        }
    }
}
impl Drop for EffRow {
    fn drop(&mut self) {
        if !self.is_unlinked() {
            at_native_depth(self, Self::release, Self::release_on_heap);
        }
    }
}
