use std::collections::{BTreeMap, BTreeSet};

use super::structure::{rebuild_row, rebuild_type, Rebuild, Step};
use crate::types::coeffect::CoeffectRow;
use prism_common::sym::Sym;
use prism_syntax::kw;
use smallvec::{smallvec, SmallVec};

pub type Effects = BTreeSet<Sym>;

/// Pending nodes a walk over one type keeps inline before its work list
/// moves to the heap.
pub(crate) const WORK_INLINE: usize = 16;

/// The work list of a walk over one type. Types are shallow in practice, so
/// the usual walk allocates nothing.
pub(crate) type Work<T> = SmallVec<[T; WORK_INLINE]>;

pub use prism_syntax::kind::Kind;

// Wired-in nominal names. The prelude defines them and the compiler special-
// cases them (list literals, `deriving`, built-in equality), so they go through
// these constants rather than scattered string literals.
pub use prism_syntax::names::{CONS, LIST, NIL};
// The optional type and its constructors. `deriving` walks through an optional
// field the same way it walks through a list one, so the derivation needs the
// three names; they live here with `List`/`Cons`/`Nil` rather than as literals at
// each use site.
pub const OPTION: &str = "Option";
pub const SOME: &str = "Some";
pub const NONE: &str = "None";
// The phantom ordering brand a `Map(k, v, ord)` carries. An under-applied
// `Map(k, v)` in a function signature stays brand-polymorphic, but a map stored
// in a datatype field cannot be (the brand is not a parameter of the enclosing
// type), so the field pins the omitted brand to this concrete default.
pub const CANONICAL: &str = "Canonical";
// The built-in 1-parameter boxed container: a heap cell with no surface
// constructors, manipulated only through the `array_*` builtins and the index
// sugar. Its element is the one covariant nominal argument in the subtype
// relation, sound solely under `array_set`'s copy-on-write value semantics.
pub const ARRAY: &str = "Array";
// The raw-storage cell types: an opaque byte buffer (the storage under the
// stdlib `Bytes` type) and its unboxed f64/i64-element siblings, each a
// 0-parameter built-in with no surface constructors, manipulated only through
// its `buf_*`/`tbuf_*`/`ibuf_*` builtin family.
pub const BUF: &str = "Buf";
pub const FLOAT_BUF: &str = "FloatBuf";
pub const INT_BUF: &str = "IntBuf";
// The 128-bit SIMD vector types: two 64-bit lanes or four 32-bit lanes over
// the same two-word vector. Opaque 0-parameter built-in types (no surface
// constructors), produced and consumed only through the `simd_*` builtins. The
// interpreter holds the two words raw; native stores them in a two-word cell.
pub const F64X2: &str = "F64x2";
pub const I64X2: &str = "I64x2";
pub const F32X4: &str = "F32x4";
pub const I32X4: &str = "I32x4";
pub const EQ_CLASS: &str = "Eq";
pub const ORD_CLASS: &str = "Ord";
pub const SHOW_CLASS: &str = "Show";
// The numeric operator classes: `Num` carries `+`/`-`/`*`/unary negate, `Div`
// carries `/`/`%`. Both have `Int`/`I64`/`U64`/`Float` prelude instances. A
// monomorphic operand keeps the direct lane primitive (byte-identical Core); only
// a `given Num(a)`/`given Div(a)` operand dispatches through the dictionary, which
// the specializer erases.
pub const NUM_CLASS: &str = "Num";
pub const DIV_CLASS: &str = "Div";
// The content-addressed structural hash class, in the prelude beside `Eq`/`Ord`.
pub const HASH_CLASS: &str = "Hash";
// The opt-in wire classes, defined in `lib/std/Wire.pr` (out of the prelude), and
// the property-generator class in `lib/std/Test.pr`. `deriving` resolves each of
// these bare names to its imported canonical form.
pub const SERIALIZE_CLASS: &str = "Serialize";
pub const STABLE_CLASS: &str = "Stable";
pub const ARBITRARY_CLASS: &str = "Arbitrary";
// The opt-in JSON conversion classes, defined in `lib/std/Json.pr`. Unlike the
// wire codec, whose format is frozen bytes, these two convert to and from the
// dynamic `Json` tree, so they are derived as a pair and never one without the
// other: a type that encodes but cannot decode is a document nobody can read back.
pub const TO_JSON_CLASS: &str = "ToJson";
pub const FROM_JSON_CLASS: &str = "FromJson";

// `deriving (Identifiable)` is surface sugar, not a class: it expands to the
// identity starter pack, the classes that make a value usable as an ID. The set
// is exactly those derivable with zero imports (all four live in the prelude),
// so an ID newtype in an ordinary program compiles as written. `Arbitrary` is
// deliberately absent: its class lives behind `import Test`, and random
// generation is a testing concern, not part of a value's identity; a program
// that wants it writes `deriving (Identifiable, Arbitrary)`.
pub const IDENTIFIABLE: &str = "Identifiable";
pub const IDENTIFIABLE_BUNDLE: [&str; 4] = [EQ_CLASS, ORD_CLASS, HASH_CLASS, SHOW_CLASS];

// `deriving (Lens)` is surface sugar, not a class: it synthesizes field accessor
// functions directly.
pub const LENS: &str = "Lens";

// The one-layer generic-traversal class: `children(x)` is the list of `x`'s
// immediate same-type subvalues, from which whole-tree traversals (universe,
// fold, count, transform) are written once for every type instead of once per
// constructor. Declared in the prelude beside the other structural classes.
pub const PLATE_CLASS: &str = "Plate";
pub const TRAVERSE_CLASS: &str = "Traverse";

// A row label: an effect name plus its instantiation arguments (zero for
// non-parametric effects). `Emit(Int)` and `Emit(String)` are distinct labels
// while `IO` stays bare. The name is an interned `Sym`, re-encoded as text only
// at an output edge.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Label {
    pub name: Sym,
    pub args: Vec<Type>,
}

impl Label {
    pub fn bare(name: impl Into<Sym>) -> Self {
        Self {
            name: name.into(),
            args: Vec::new(),
        }
    }

    #[must_use]
    pub fn show(&self) -> String {
        if self.args.is_empty() {
            self.name.to_string()
        } else {
            render(Show::Label(self), &BTreeSet::new())
        }
    }
}

#[derive(Debug, Eq)]
pub enum EffRow {
    Empty,
    Extend(Label, Box<Self>),
    Var(Sym),
    Exist(u32),
}

impl EffRow {
    pub fn singleton(l: impl Into<Sym>) -> Self {
        // One label over the empty tail is canonical by construction.
        Self::Extend(Label::bare(l), Box::new(Self::Empty))
    }

    #[must_use]
    pub fn from_set(labels: &Effects) -> Self {
        Self::canonical(labels.iter().map(|l| Label::bare(*l)), Self::Empty)
    }

    // A row's canonical form: its labels appear in non-decreasing `Label::show`
    // order, terminated by the non-`Extend` tail. A row is a *multiset*: a label
    // may repeat, and two occurrences of the same effect are distinct row members
    // (this is what makes `mask<E>` a typing rule -- it adds a second `E` that an
    // extra enclosing handler must discharge). Canonicalisation therefore only
    // sorts; it never collapses repeats. This is exactly the normal form the row
    // display (`show`) reduces every row to, and, through the shown
    // type/row strings, the one the content hash commits to. Two multiset-equal
    // rows that are both canonical are therefore structurally identical.
    // `Var`/`Exist` carry no labels and are trivially canonical.
    //
    // The type checker does not keep stored rows canonical: substitution can
    // reorder labels, and effects are absorbed in inference order, so `unify_row`
    // matches labels by name rather than by position and both display paths sort
    // on the fly. A `debug_assert` on the *input* of unify/display/hash would thus
    // fire on legitimate intermediates; the teeth live in the constructors below,
    // which guarantee their *output* is canonical.
    #[must_use]
    pub fn is_canonical(&self) -> bool {
        self.labels().windows(2).all(|w| w[0].show() <= w[1].show())
    }

    // Build a canonical row: the effects `labels` over a terminal `tail`
    // (`Empty`, `Var`, or `Exist`), sorted by `Label::show`. Repeated labels are
    // *kept* -- a row is a multiset -- so the label count is preserved; only the
    // order is normalised. The constructor to reach for when the intent is "the
    // row whose effects are exactly these"; the raw `Extend` variant stays for the
    // structure-preserving passes (substitution, unification rewrites) that must
    // keep an existing row's shape. When a genuine *set* is wanted, deduplicate the
    // labels before calling (or build from an `Effects` set via `from_set`).
    #[must_use]
    pub fn canonical(labels: impl IntoIterator<Item = Label>, tail: Self) -> Self {
        debug_assert!(
            matches!(tail, Self::Empty | Self::Var(_) | Self::Exist(_)),
            "row tail must be terminal, got {tail:?}"
        );
        let mut ls: Vec<Label> = labels.into_iter().collect();
        ls.sort_by_key(Label::show);
        let row = ls
            .into_iter()
            .rev()
            .fold(tail, |acc, l| Self::Extend(l, Box::new(acc)));
        debug_assert!(
            row.is_canonical(),
            "canonical produced a non-canonical row: {row:?}"
        );
        row
    }

    // `labels` in order over `tail`, keeping the shape the labels came in.
    #[must_use]
    pub fn over(labels: &[&Label], tail: Self) -> Self {
        let extend = |rest, label: &&Label| Self::Extend((*label).clone(), Box::new(rest));
        labels.iter().rev().fold(tail, extend)
    }

    #[must_use]
    pub fn map_args(&self, f: &impl Fn(&Type) -> Type) -> Self {
        let mut labels = Vec::new();
        let mut cur = self;
        while let Self::Extend(l, r) = cur {
            labels.push(Label {
                name: l.name,
                args: l.args.iter().map(f).collect(),
            });
            cur = r;
        }
        let fold = |rest, label| Self::Extend(label, Box::new(rest));
        labels.into_iter().rev().fold(cur.clone(), fold)
    }

    pub fn for_each_arg<'a>(&'a self, f: &mut impl FnMut(&'a Type)) {
        let mut cur = self;
        while let Self::Extend(l, r) = cur {
            l.args.iter().for_each(&mut *f);
            cur = r;
        }
    }

    pub fn for_each_arg_mut<'a>(&'a mut self, f: &mut impl FnMut(&'a mut Type)) {
        let mut cur = self;
        while let Self::Extend(l, r) = cur {
            l.args.iter_mut().for_each(&mut *f);
            cur = r;
        }
    }

    pub fn free_exist_row(&self, acc: &mut BTreeSet<u32>) {
        self.for_each_arg(&mut |t| t.free_exist_row(acc));
        if let Self::Exist(v) = self.tail() {
            acc.insert(*v);
        }
    }

    #[must_use]
    pub fn subst_row_exist(&self, v: u32, with: &Self) -> Self {
        rebuild_row(&mut RowSolution(v, with), self)
    }

    #[must_use]
    pub fn subst_row_var(&self, name: Sym, with: &Self) -> Self {
        self.replace_free(&|_| None, &|n| (n == name).then_some(with))
    }

    pub(super) fn replace_free<'a>(
        &self,
        types: &dyn Fn(Sym) -> Option<&'a Type>,
        rows: &dyn Fn(Sym) -> Option<&'a Self>,
    ) -> Self {
        rebuild_row(&mut Free::new(types, rows), self)
    }

    #[must_use]
    pub fn is_mono_row(&self) -> bool {
        !matches!(self.tail(), Self::Var(_))
    }

    #[must_use]
    pub fn labels(&self) -> Vec<&Label> {
        let mut v = Vec::new();
        let mut cur = self;
        while let Self::Extend(l, r) = cur {
            v.push(l);
            cur = r;
        }
        v
    }

    // The bare label names of the row (dropping any args), as a set.
    #[must_use]
    pub fn label_names(&self) -> Effects {
        let mut v = Effects::new();
        let mut cur = self;
        while let Self::Extend(l, r) = cur {
            v.insert(l.name);
            cur = r;
        }
        v
    }

    // The bare label names with their multiplicities. Rows are multisets:
    // `mask` raises a label's count above one, and each count records how many
    // handlers the row still demands for that label.
    #[must_use]
    pub fn label_counts(&self) -> BTreeMap<Sym, usize> {
        let mut v = BTreeMap::new();
        let mut cur = self;
        while let Self::Extend(l, r) = cur {
            *v.entry(l.name).or_default() += 1;
            cur = r;
        }
        v
    }

    #[must_use]
    pub fn tail(&self) -> &Self {
        let mut cur = self;
        loop {
            match cur {
                Self::Extend(_, r) => cur = r,
                other => return other,
            }
        }
    }

    #[must_use]
    pub fn show(&self) -> String {
        render(Show::Row(self, false), &BTreeSet::new())
    }
}

#[derive(Debug, Eq)]
pub enum Type {
    Unit,
    Int,
    I64,
    U64,
    Bool,
    Float,
    Char,
    Str,
    Var(Sym),
    Exist(u32),
    Forall(Sym, Box<Self>),
    RowForall(Sym, Box<Self>),
    Fun(Vec<Self>, EffRow, Box<Self>),
    Con(Sym, Vec<Self>),
    // Higher-kinded application of a not-yet-resolved head (a type variable or
    // existential) to one argument: `f(a)` is `App(Var f, a)`, and `f(a, b)`
    // curries to `App(App(Var f, a), b)`. The smart constructor `app` reduces an
    // application the instant its head becomes a concrete `Con`, so a surviving
    // `App` always has a flexible head.
    App(Box<Self>, Box<Self>),
    Tuple(Vec<Self>),
    // Unboxed product types (the `#` surface): `#(a, b)` an unboxed tuple,
    // `#{ x : a }` an unboxed record. Their representation is `Repr::Product`
    // (they move without a heap cell), distinct from the boxed `Tuple` above.
    // `UnboxedRecord` keeps its fields in written order; the names are part of the
    // type's identity.
    UnboxedTuple(Vec<Self>),
    UnboxedRecord(Vec<(Sym, Self)>),
    // A non-allocating nullable (`OrNull(a)`): a value that is either the null
    // word or an ordinary `a`. Its inner type must have a non-null representation
    // (a heap pointer or tagged immediate, never the zero word), so `This(v)` is
    // carried as `v` itself with no wrapper cell and `Null` is the zero word.
    // `OrNull(OrNull(a))` is rejected: the null word would be ambiguous.
    OrNull(Box<Self>),
    // An effect row carried in type-argument position: the argument supplied
    // for a `Row`-kinded parameter (`Cmd(Int, {IO})`), and what a rigid row
    // parameter `Var(e)` becomes once embedded in a `Con` spine. It only ever
    // appears at a `Row`-kinded position; unification of `Row(a) ~ Row(b)`
    // defers to `unify_row`, and row-variable substitution recurses through it.
    Row(EffRow),
    // A type-level natural literal in a dimension position (a `Nat`-kinded
    // argument, `Vec(Int, 3)`). It is an opaque atom: unification is literal
    // equality (`Nat(3) ~ Nat(4)` fails, naming both lengths), with no successor
    // structure and no arithmetic, so a dimension variable solves only to a
    // literal it is already forced to equal. Erased before Core; it never
    // reaches codegen.
    Nat(u64),
    // A type carrying a usage (coeffect) row, `T @ {once, ...}`. Wraps a function
    // type in a parameter or return position to constrain how the value may be
    // used: `@ once` on a closure argument means the consumer calls it at most
    // once. The row flows contravariantly under subsumption (a `@ many` value fits
    // a `@ once` context, never the reverse); it carries no type variables, so the
    // structural passes recurse only into the inner type.
    Coeffect(Box<Self>, CoeffectRow),
}

impl Type {
    /// The wired-in scalar types, so callers recognize builtin type names by
    /// their canonical `show()` spelling rather than hardcoded literals.
    pub const SCALARS: [Self; 8] = [
        Self::Unit,
        Self::Int,
        Self::I64,
        Self::U64,
        Self::Bool,
        Self::Float,
        Self::Char,
        Self::Str,
    ];

    /// Apply a (possibly higher-kinded) type to one argument, reducing when the
    /// head is a concrete constructor: `app(List, a) = List(a)`, but
    /// `app(f, a) = App(f, a)` while `f` is still a variable/existential.
    #[must_use]
    pub fn app(mut head: Self, arg: Self) -> Self {
        match &mut head {
            Self::Con(_, xs) => {
                xs.push(arg);
                head
            }
            // A surviving `App` always has a flexible head (a type variable, an
            // existential, or a further `App`): a concrete `Con` head is reduced
            // by the arm above, so the head class is enforced structurally here.
            _ => Self::App(Box::new(head), Box::new(arg)),
        }
    }

    /// Apply a head to several arguments left-to-right.
    #[must_use]
    pub fn apps(head: Self, args: Vec<Self>) -> Self {
        args.into_iter().fold(head, Self::app)
    }

    // Flatten an application spine `App(App(h, a1), a2)` into `(h, [a1, a2])` so
    // a higher-kinded application prints and reduces in its n-ary form.
    fn spine(&self) -> (&Self, Vec<&Self>) {
        let mut args = Vec::new();
        let mut head = self;
        while let Self::App(h, a) = head {
            args.push(a.as_ref());
            head = h;
        }
        args.reverse();
        (head, args)
    }

    #[must_use]
    pub fn fun(params: Vec<Self>, ret: Self) -> Self {
        Self::Fun(params, EffRow::Empty, Box::new(ret))
    }

    #[must_use]
    pub fn fun_eff(params: Vec<Self>, eff: EffRow, ret: Self) -> Self {
        Self::Fun(params, eff, Box::new(ret))
    }

    /// Rewrite every effect row embedded anywhere in the type with `f`, rebuilding
    /// the type structurally. Used to normalise rows uniformly (e.g. collapse a
    /// spurious duplicate label at a perform site) without hand-writing the walk at
    /// each call site.
    #[must_use]
    pub fn map_rows(&self, f: &impl Fn(&EffRow) -> EffRow) -> Self {
        rebuild_type(&mut MapRows(f), self)
    }

    pub fn free_exist(&self, acc: &mut BTreeSet<u32>) {
        self.visit_structure(
            |t| {
                if let Self::Exist(v) = t {
                    acc.insert(*v);
                }
            },
            |_| {},
        );
    }
    pub fn free_exist_row(&self, acc: &mut BTreeSet<u32>) {
        self.visit_structure(
            |_| {},
            |r| {
                if let EffRow::Exist(v) = r {
                    acc.insert(*v);
                }
            },
        );
    }

    // Free rigid type-variable (skolem) names, the `Uni`-kind dual of
    // `free_exist`. A variable bound by an enclosing `Forall` in `self` is not
    // free, so a well-formed generalized scheme collects the empty set; a name
    // left over here is a skolem that escaped its quantifier.
    pub fn free_ty_vars(&self, acc: &mut BTreeSet<Sym>) {
        collect_free_vars(self, RigidVarKind::Type, acc);
    }

    // Free rigid row-variable (row skolem) names, the `RowUni`-kind dual of
    // `free_exist_row`; a variable bound by an enclosing `RowForall` is excluded.
    pub fn free_row_vars(&self, acc: &mut BTreeSet<Sym>) {
        collect_free_vars(self, RigidVarKind::Row, acc);
    }

    /// Visit each directly-nested type, effect-row and coeffect-row arguments
    /// included.
    ///
    /// The single exhaustive statement of `Type`'s structural children, the
    /// counterpart of [`prism_syntax::ast::Ty::each_child`] on the surface side: a
    /// walker that recurses through this cannot silently drop a variant, and adding
    /// one forces an update here rather than a quiet miss at every hand-written
    /// `match`. Written without a catch-all arm for exactly that reason.
    pub fn each_child<'a>(&'a self, f: &mut impl FnMut(&'a Self)) {
        match self {
            Self::Con(_, args) | Self::Tuple(args) | Self::UnboxedTuple(args) => {
                for a in args {
                    f(a);
                }
            }
            Self::Fun(params, row, ret) => {
                for p in params {
                    f(p);
                }
                row.for_each_arg(f);
                f(ret);
            }
            Self::UnboxedRecord(fields) => {
                for (_, t) in fields {
                    f(t);
                }
            }
            Self::App(head, arg) => {
                f(head);
                f(arg);
            }
            Self::Forall(_, t) | Self::RowForall(_, t) | Self::OrNull(t) | Self::Coeffect(t, _) => {
                f(t);
            }
            Self::Row(row) => row.for_each_arg(f),
            Self::Unit
            | Self::Int
            | Self::I64
            | Self::U64
            | Self::Bool
            | Self::Float
            | Self::Char
            | Self::Str
            | Self::Var(_)
            | Self::Exist(_)
            | Self::Nat(_) => {}
        }
    }

    /// The children [`Type::each_child`] visits, as slots to rewrite in place.
    pub fn each_child_mut<'a>(&'a mut self, f: &mut impl FnMut(&'a mut Self)) {
        match self {
            Self::Con(_, args) | Self::Tuple(args) | Self::UnboxedTuple(args) => {
                args.iter_mut().for_each(f);
            }
            Self::Fun(params, row, ret) => {
                params.iter_mut().for_each(&mut *f);
                row.for_each_arg_mut(f);
                f(ret);
            }
            Self::UnboxedRecord(fields) => fields.iter_mut().for_each(|(_, t)| f(t)),
            Self::App(head, arg) => {
                f(head);
                f(arg);
            }
            Self::Forall(_, t) | Self::RowForall(_, t) | Self::OrNull(t) | Self::Coeffect(t, _) => {
                f(t);
            }
            Self::Row(row) => row.for_each_arg_mut(f),
            _ => {}
        }
    }

    /// The type itself and every type nested in it, parents first, in source
    /// order. Label arguments of effect rows are included.
    #[must_use]
    pub fn subterms(&self) -> Subterms<'_> {
        Subterms {
            work: vec![self],
            entered: None,
        }
    }

    #[must_use]
    pub fn subst_exist(&self, v: u32, with: &Self) -> Self {
        rebuild_type(&mut Solution(v, with), self)
    }

    #[must_use]
    pub fn subst_row_exist(&self, v: u32, with: &EffRow) -> Self {
        rebuild_type(&mut RowSolution(v, with), self)
    }

    #[must_use]
    pub fn subst_var(&self, name: Sym, with: &Self) -> Self {
        self.replace_free(&|n| (n == name).then_some(with), &|_| None)
    }

    #[must_use]
    pub fn subst_row_var(&self, name: Sym, with: &EffRow) -> Self {
        self.replace_free(&|_| None, &|n| (n == name).then_some(with))
    }

    /// Substitute type and row parameters together. Replacements are
    /// simultaneous and must be fresh with respect to nested binders.
    #[must_use]
    pub fn instantiate(&self, types: &[(Sym, Self)], rows: &[(Sym, EffRow)]) -> Self {
        if types.is_empty() && rows.is_empty() {
            return self.clone();
        }
        self.replace_free(
            &|name| types.iter().find(|(n, _)| *n == name).map(|(_, ty)| ty),
            &|name| rows.iter().find(|(n, _)| *n == name).map(|(_, row)| row),
        )
    }

    pub(super) fn replace_free<'a>(
        &self,
        types: &dyn Fn(Sym) -> Option<&'a Self>,
        rows: &dyn Fn(Sym) -> Option<&'a EffRow>,
    ) -> Self {
        rebuild_type(&mut Free::new(types, rows), self)
    }

    // Row label arguments are not inspected: only a type former or an open
    // row tail outside every label makes a type polymorphic here.
    #[must_use]
    pub fn is_mono(&self) -> bool {
        let mut work: Work<&Self> = smallvec![self];
        while let Some(ty) = work.pop() {
            match ty {
                Self::Forall(..) | Self::RowForall(..) => return false,
                Self::Row(row) if !row.is_mono_row() => return false,
                Self::Fun(ps, row, r) => {
                    if !row.is_mono_row() {
                        return false;
                    }
                    work.extend(ps);
                    work.push(r);
                }
                Self::Con(_, ps) | Self::Tuple(ps) | Self::UnboxedTuple(ps) => work.extend(ps),
                Self::UnboxedRecord(fs) => work.extend(fs.iter().map(|(_, t)| t)),
                Self::App(h, a) => work.extend([&**h, &**a]),
                Self::OrNull(a) | Self::Coeffect(a, _) => work.push(a),
                _ => {}
            }
        }
        true
    }

    #[must_use]
    pub fn show(&self) -> String {
        self.show_p(&self.phantom_rows())
    }

    /// Print row arguments using source syntax without changing the
    /// canonical scheme rendering used for stored hashes.
    #[must_use]
    pub fn show_signature(&self) -> String {
        render(Show::Signature(self), &self.phantom_rows())
    }

    // The row variables this scheme keeps open only for unification: a
    // `RowForall`-bound variable that occurs exactly once, as one arrow's effect
    // tail. That is a function's own latent row, quantified so a pure value fits
    // an effectful context by solving it (`default_open_rows`); it carries no
    // information a reader needs, so the display suppresses both its binder and
    // its `! {..}` tail (rendering the arrow as pure, exactly as before rows were
    // checked by unification). A variable shared across arrows (genuine effect
    // polymorphism) or threaded through a `Row`-kinded data type (`Cmd(a, {e})`)
    // occurs more than once, or not as a bare tail, so it is never suppressed.
    // The structural type is untouched; only the rendering drops these.
    /// Outermost latent row binders suppressed by scheme display.
    #[must_use]
    pub fn phantom_rows(&self) -> BTreeSet<Sym> {
        // Only the scheme's own outermost quantifier prefix carries auto-opened
        // latent tails. An inner (rank-N) `forall e. (Int) -> Int ! {e}` the user
        // wrote on a parameter is a real constraint (the argument must be effect
        // polymorphic), so it is never a candidate for suppression.
        let mut prefix = BTreeSet::new();
        let mut cur = self;
        loop {
            match cur {
                Self::RowForall(n, t) => {
                    prefix.insert(*n);
                    cur = t;
                }
                Self::Forall(_, t) => cur = t,
                _ => break,
            }
        }
        let mut total = BTreeMap::new();
        let mut tail = BTreeMap::new();
        self.row_var_stats(&mut total, &mut tail);
        prefix
            .into_iter()
            .filter(|v| {
                total.get(v).copied().unwrap_or(0) == 1 && tail.get(v).copied().unwrap_or(0) == 1
            })
            .collect()
    }

    // `total`: every appearance of each row variable. `tail`: only appearances as
    // the trailing variable of an arrow's effect row. See `phantom_rows`.
    fn row_var_stats(&self, total: &mut BTreeMap<Sym, usize>, tail: &mut BTreeMap<Sym, usize>) {
        self.visit_structure(
            |t| {
                if let Self::Fun(_, r, _) = t {
                    if let EffRow::Var(name) = r.tail() {
                        *tail.entry(*name).or_default() += 1;
                    }
                }
            },
            |r| {
                if let EffRow::Var(name) = r {
                    *total.entry(*name).or_default() += 1;
                }
            },
        );
    }
    /// Visit types and each row cell, including type arguments inside labels.
    pub fn visit_structure(
        &self,
        mut visit_type: impl FnMut(&Self),
        mut visit_row: impl FnMut(&EffRow),
    ) {
        enum Task<'a> {
            Type(&'a Type),
            Row(&'a EffRow),
        }

        let mut work: Work<Task<'_>> = smallvec![Task::Type(self)];
        while let Some(task) = work.pop() {
            match task {
                Task::Type(ty) => {
                    visit_type(ty);
                    match ty {
                        Self::Forall(_, body) | Self::RowForall(_, body) => {
                            work.push(Task::Type(body));
                        }
                        Self::Fun(params, row, result) => {
                            work.push(Task::Type(result));
                            work.push(Task::Row(row));
                            work.extend(params.iter().rev().map(Task::Type));
                        }
                        Self::Con(_, arguments)
                        | Self::Tuple(arguments)
                        | Self::UnboxedTuple(arguments) => {
                            work.extend(arguments.iter().rev().map(Task::Type));
                        }
                        Self::UnboxedRecord(fields) => {
                            work.extend(fields.iter().rev().map(|(_, ty)| Task::Type(ty)));
                        }
                        Self::App(head, argument) => {
                            work.push(Task::Type(argument));
                            work.push(Task::Type(head));
                        }
                        Self::OrNull(inner) | Self::Coeffect(inner, _) => {
                            work.push(Task::Type(inner));
                        }
                        Self::Row(row) => work.push(Task::Row(row)),
                        Self::Unit
                        | Self::Int
                        | Self::I64
                        | Self::U64
                        | Self::Bool
                        | Self::Float
                        | Self::Char
                        | Self::Str
                        | Self::Var(_)
                        | Self::Exist(_)
                        | Self::Nat(_) => {}
                    }
                }
                Task::Row(row) => {
                    visit_row(row);
                    match row {
                        EffRow::Extend(label, rest) => {
                            work.push(Task::Row(rest));
                            work.extend(label.args.iter().rev().map(Task::Type));
                        }
                        EffRow::Empty | EffRow::Exist(_) | EffRow::Var(_) => {}
                    }
                }
            }
        }
    }

    fn show_p(&self, phantom: &BTreeSet<Sym>) -> String {
        render(Show::Type(self), phantom)
    }
}

/// A preorder walk of a type. See [`Type::subterms`].
#[derive(Debug)]
pub struct Subterms<'a> {
    work: Vec<&'a Type>,
    entered: Option<&'a Type>,
}

impl Subterms<'_> {
    /// Leave out everything nested in the type just yielded.
    pub const fn skip_children(&mut self) {
        self.entered = None;
    }
}

impl<'a> Iterator for Subterms<'a> {
    type Item = &'a Type;

    fn next(&mut self) -> Option<&'a Type> {
        if let Some(parent) = self.entered.take() {
            let start = self.work.len();
            parent.each_child(&mut |child| self.work.push(child));
            self.work[start..].reverse();
        }
        self.entered = self.work.pop();
        self.entered
    }
}

struct Solution<'w>(u32, &'w Type);

impl<'a> Rebuild<'a> for Solution<'_> {
    fn ty(&mut self, ty: &'a Type) -> Step<'a, Type> {
        match ty {
            Type::Exist(id) if *id == self.0 => Step::Done(self.1.clone()),
            _ => Step::Walk,
        }
    }
}

struct RowSolution<'w>(u32, &'w EffRow);

impl<'a> Rebuild<'a> for RowSolution<'_> {
    fn row(&mut self, row: &'a EffRow) -> Step<'a, EffRow> {
        match row {
            EffRow::Exist(id) if *id == self.0 => Step::Done(self.1.clone()),
            _ => Step::Walk,
        }
    }
}

struct MapRows<'f, F>(&'f F);

impl<'a, F: Fn(&EffRow) -> EffRow> Rebuild<'a> for MapRows<'_, F> {
    fn row(&mut self, row: &'a EffRow) -> Step<'a, EffRow> {
        Step::Done((self.0)(row))
    }
    // A row rewrite never changes a head, so the application keeps its shape.
    fn app(&mut self, head: Type, argument: Type) -> Type {
        Type::App(Box::new(head), Box::new(argument))
    }
}

/// Replaces free type and row variables. A quantifier hides its own name
/// inside its body.
struct Free<'f, 'w> {
    types: &'f dyn Fn(Sym) -> Option<&'w Type>,
    rows: &'f dyn Fn(Sym) -> Option<&'w EffRow>,
    hidden_types: Vec<Sym>,
    hidden_rows: Vec<Sym>,
}

impl<'f, 'w> Free<'f, 'w> {
    fn new(
        types: &'f dyn Fn(Sym) -> Option<&'w Type>,
        rows: &'f dyn Fn(Sym) -> Option<&'w EffRow>,
    ) -> Self {
        Self {
            types,
            rows,
            hidden_types: Vec::new(),
            hidden_rows: Vec::new(),
        }
    }
}

impl<'a> Rebuild<'a> for Free<'_, '_> {
    fn ty(&mut self, ty: &'a Type) -> Step<'a, Type> {
        match ty {
            Type::Var(name) if !self.hidden_types.contains(name) => {
                (self.types)(*name).map_or(Step::Walk, |with| Step::Done(with.clone()))
            }
            _ => Step::Walk,
        }
    }

    fn row(&mut self, row: &'a EffRow) -> Step<'a, EffRow> {
        match row {
            EffRow::Var(name) if !self.hidden_rows.contains(name) => {
                (self.rows)(*name).map_or(Step::Walk, |with| Step::Done(with.clone()))
            }
            _ => Step::Walk,
        }
    }

    fn scope(&mut self, binder: &'a Type, enter: bool) {
        let (hidden, name) = match binder {
            Type::Forall(name, _) => (&mut self.hidden_types, *name),
            Type::RowForall(name, _) => (&mut self.hidden_rows, *name),
            _ => return,
        };
        if enter {
            hidden.push(name);
        } else {
            hidden.pop();
        }
    }
}

enum Show<'a> {
    Signature(&'a Type),
    Type(&'a Type),
    /// A label argument, shown as a scheme of its own.
    Argument(&'a Type),
    /// The end of a label argument.
    Leave,
    /// A row, and whether it annotates an arrow. An arrow's row drops a
    /// phantom tail and prints nothing at all when nothing is left.
    Row(&'a EffRow, bool),
    Label(&'a Label),
    /// Sort this many rendered labels and close the row over its tail.
    Close(usize, String, bool),
    Text(&'static str),
    Owned(String),
}

fn push_fields<'a>(
    work: &mut Vec<Show<'a>>,
    fields: impl DoubleEndedIterator<Item = &'a Type>,
    show: fn(&'a Type) -> Show<'a>,
) {
    let mut last = true;
    for field in fields.rev() {
        if !last {
            work.push(Show::Text(", "));
        }
        last = false;
        work.push(show(field));
    }
}

// One renderer for types, rows and labels, so a row nested in a label
// argument nested in a row costs heap work items, not native frames. Each
// label is rendered into a buffer of its own because a row prints its labels
// sorted by their rendered text.
fn render(root: Show<'_>, phantom: &BTreeSet<Sym>) -> String {
    let mut scopes: Vec<BTreeSet<Sym>> = Vec::new();
    let mut buffers = vec![String::new()];
    let surface = matches!(root, Show::Signature(_));
    let mut work = vec![root];
    while let Some(task) = work.pop() {
        let phantom = scopes.last().unwrap_or(phantom);
        let ty = match task {
            Show::Type(ty) | Show::Signature(ty) => ty,
            Show::Argument(ty) => {
                // Only a quantified argument has latent rows of its own.
                scopes.push(if matches!(ty, Type::Forall(..) | Type::RowForall(..)) {
                    ty.phantom_rows()
                } else {
                    BTreeSet::new()
                });
                work.extend([Show::Leave, Show::Type(ty)]);
                continue;
            }
            Show::Leave => {
                scopes.pop();
                continue;
            }
            Show::Row(row, arrow) => {
                let tail = match row.tail() {
                    EffRow::Var(v) if arrow && phantom.contains(v) => String::new(),
                    EffRow::Var(v) => v.to_string(),
                    EffRow::Exist(v) => format!("?r{v}"),
                    EffRow::Empty | EffRow::Extend(..) => String::new(),
                };
                let labels = row.labels();
                work.push(Show::Close(labels.len(), tail, arrow));
                work.extend(labels.into_iter().rev().map(Show::Label));
                continue;
            }
            Show::Label(label) => {
                buffers.push(label.name.to_string());
                // Only an axis can take an argument after an unqualified
                // lower-case identifier in the surface row grammar.
                if label.args.len() == 1
                    && label
                        .name
                        .as_str()
                        .starts_with(|c: char| c.is_lowercase() || c == '_')
                    && !label.name.as_str().contains(['.', '@'])
                {
                    work.push(Show::Argument(&label.args[0]));
                    work.push(Show::Text(": "));
                } else if !label.args.is_empty() {
                    work.push(Show::Text(")"));
                    push_fields(&mut work, label.args.iter(), Show::Argument);
                    work.push(Show::Text("("));
                }
                continue;
            }
            // A row is a multiset, so its labels print in a canonical
            // (name-sorted) order rather than the order inference happened to
            // absorb them; the absorb order is not stable across runs (it
            // follows interner state), and an unstable signature display would
            // make snapshots flaky. Repeated labels are kept, not merged:
            // `{E, E}` shows both copies. The tail row variable, if any, stays
            // last.
            Show::Close(count, tail, arrow) => {
                let mut parts = buffers.split_off(buffers.len() - count);
                parts.sort();
                if !tail.is_empty() {
                    if surface && !arrow && !parts.is_empty() {
                        let last = parts.last_mut().expect("nonempty row");
                        last.push_str(" | ");
                        last.push_str(&tail);
                    } else {
                        parts.push(tail);
                    }
                }
                if !arrow || !parts.is_empty() {
                    let rendered = buffers.last_mut().expect("a row renders into a buffer");
                    rendered.push_str(if arrow { " ! {" } else { "{" });
                    rendered.push_str(&parts.join(", "));
                    rendered.push('}');
                }
                continue;
            }
            Show::Text(text) => {
                buffers
                    .last_mut()
                    .expect("text has a buffer")
                    .push_str(text);
                continue;
            }
            Show::Owned(text) => {
                buffers
                    .last_mut()
                    .expect("text has a buffer")
                    .push_str(&text);
                continue;
            }
        };
        let rendered = buffers.last_mut().expect("a type renders into a buffer");
        match ty {
            Type::Unit => rendered.push_str(kw::TY_UNIT),
            Type::Int => rendered.push_str(kw::TY_INT),
            Type::I64 => rendered.push_str(kw::TY_I64),
            Type::U64 => rendered.push_str(kw::TY_U64),
            Type::Bool => rendered.push_str(kw::TY_BOOL),
            Type::Float => rendered.push_str(kw::TY_FLOAT),
            Type::Char => rendered.push_str(kw::TY_CHAR),
            Type::Str => rendered.push_str(kw::TY_STRING),
            Type::Var(name) => rendered.push_str(name.as_str()),
            Type::Exist(id) => {
                rendered.push('?');
                rendered.push_str(&id.to_string());
            }
            Type::Forall(..) | Type::RowForall(..) => {
                let mut names = Vec::new();
                let mut body = ty;
                while let Type::Forall(name, inner) | Type::RowForall(name, inner) = body {
                    if !phantom.contains(name) {
                        names.push(name.as_str());
                    }
                    body = inner;
                }
                if !names.is_empty() {
                    rendered.push_str("forall ");
                    rendered.push_str(&names.join(" "));
                    rendered.push_str(". ");
                }
                work.push(Show::Type(body));
            }
            Type::Fun(params, row, result) => {
                rendered.push('(');
                work.push(Show::Row(row, true));
                work.push(Show::Type(result));
                work.push(Show::Owned(format!(") {} ", kw::ARROW)));
                push_fields(&mut work, params.iter(), Show::Type);
            }
            Type::App(..) => {
                let (head, arguments) = ty.spine();
                work.push(Show::Text(")"));
                push_fields(&mut work, arguments.into_iter(), Show::Type);
                work.push(Show::Text("("));
                work.push(Show::Type(head));
            }
            Type::Con(name, arguments) if arguments.is_empty() => {
                rendered.push_str(name.as_str());
            }
            Type::Con(name, arguments) => {
                rendered.push_str(name.as_str());
                rendered.push('(');
                work.push(Show::Text(")"));
                push_fields(&mut work, arguments.iter(), Show::Type);
            }
            Type::Tuple(fields) => {
                rendered.push('(');
                work.push(Show::Text(")"));
                push_fields(&mut work, fields.iter(), Show::Type);
            }
            Type::UnboxedTuple(fields) => {
                rendered.push_str("#(");
                work.push(Show::Text(")"));
                push_fields(&mut work, fields.iter(), Show::Type);
            }
            Type::UnboxedRecord(fields) => {
                rendered.push_str("#{ ");
                work.push(Show::Text(" }"));
                for (index, (name, field)) in fields.iter().enumerate().rev() {
                    if index + 1 < fields.len() {
                        work.push(Show::Text(", "));
                    }
                    work.push(Show::Type(field));
                    work.push(Show::Text(" : "));
                    work.push(Show::Owned(name.to_string()));
                }
            }
            Type::OrNull(inner) => {
                rendered.push_str(kw::TY_OR_NULL);
                rendered.push('(');
                work.push(Show::Text(")"));
                work.push(Show::Type(inner));
            }
            Type::Coeffect(inner, row) => {
                let parenthesized = matches!(
                    **inner,
                    Type::Fun(..) | Type::Forall(..) | Type::RowForall(..)
                );
                if parenthesized {
                    rendered.push('(');
                }
                work.push(Show::Owned(format!(" {row}")));
                if parenthesized {
                    work.push(Show::Text(")"));
                }
                work.push(Show::Type(inner));
            }
            Type::Row(EffRow::Var(name)) if surface => rendered.push_str(name.as_str()),
            Type::Row(row) => work.push(Show::Row(row, false)),
            Type::Nat(value) => rendered.push_str(&value.to_string()),
        }
    }
    buffers.pop().expect("rendering leaves its result")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RigidVarKind {
    Type,
    Row,
}

enum FreeVarTask<'a> {
    Type(&'a Type),
    Row(&'a EffRow),
    Leave(Sym),
}

fn collect_free_vars(ty: &Type, kind: RigidVarKind, acc: &mut BTreeSet<Sym>) {
    let mut bound: BTreeMap<Sym, usize> = BTreeMap::new();
    let mut work: Work<FreeVarTask<'_>> = smallvec![FreeVarTask::Type(ty)];
    while let Some(task) = work.pop() {
        match task {
            FreeVarTask::Type(ty) => match ty {
                Type::Var(name) if kind == RigidVarKind::Type => {
                    if !bound.contains_key(name) {
                        acc.insert(*name);
                    }
                }
                Type::Forall(name, body) if kind == RigidVarKind::Type => {
                    *bound.entry(*name).or_default() += 1;
                    work.push(FreeVarTask::Leave(*name));
                    work.push(FreeVarTask::Type(body));
                }
                Type::RowForall(name, body) if kind == RigidVarKind::Row => {
                    *bound.entry(*name).or_default() += 1;
                    work.push(FreeVarTask::Leave(*name));
                    work.push(FreeVarTask::Type(body));
                }
                Type::Forall(_, body) | Type::RowForall(_, body) => {
                    work.push(FreeVarTask::Type(body));
                }
                Type::Fun(params, row, result) => {
                    work.push(FreeVarTask::Type(result));
                    work.push(FreeVarTask::Row(row));
                    work.extend(params.iter().rev().map(FreeVarTask::Type));
                }
                Type::Con(_, arguments)
                | Type::Tuple(arguments)
                | Type::UnboxedTuple(arguments) => {
                    work.extend(arguments.iter().rev().map(FreeVarTask::Type));
                }
                Type::App(head, argument) => {
                    work.push(FreeVarTask::Type(argument));
                    work.push(FreeVarTask::Type(head));
                }
                Type::UnboxedRecord(fields) => {
                    work.extend(fields.iter().rev().map(|(_, ty)| FreeVarTask::Type(ty)));
                }
                Type::OrNull(inner) | Type::Coeffect(inner, _) => {
                    work.push(FreeVarTask::Type(inner));
                }
                Type::Row(row) => work.push(FreeVarTask::Row(row)),
                Type::Unit
                | Type::Int
                | Type::I64
                | Type::U64
                | Type::Bool
                | Type::Float
                | Type::Char
                | Type::Str
                | Type::Var(_)
                | Type::Exist(_)
                | Type::Nat(_) => {}
            },
            FreeVarTask::Row(row) => match row {
                EffRow::Var(name) if kind == RigidVarKind::Row => {
                    if !bound.contains_key(name) {
                        acc.insert(*name);
                    }
                }
                EffRow::Extend(label, rest) => {
                    work.push(FreeVarTask::Row(rest));
                    work.extend(label.args.iter().rev().map(FreeVarTask::Type));
                }
                EffRow::Empty | EffRow::Var(_) | EffRow::Exist(_) => {}
            },
            FreeVarTask::Leave(name) => {
                let count = bound
                    .get_mut(&name)
                    .expect("free-variable worklist restores an entered binder");
                *count -= 1;
                if *count == 0 {
                    bound.remove(&name);
                }
            }
        }
    }
}

#[must_use]
pub fn show_effects(e: &Effects) -> String {
    if e.is_empty() {
        "{}".into()
    } else {
        let mut v: Vec<String> = e.iter().map(Sym::to_string).collect();
        v.sort();
        format!("{{{}}}", v.join(", "))
    }
}

pub use prism_syntax::ast::SHOW_EMPTY_EFFECT_ROW;

/// Render a type followed by its effect row, omitting an empty row.
///
/// The omission is governed by `SHOW_EMPTY_EFFECT_ROW`. This is the
/// canonical spelling for the `type ! {effects}` displays in the driver, REPL,
/// and check-world metadata.
#[must_use]
pub fn show_type_with_effects(ty: &Type, e: &Effects) -> String {
    if e.is_empty() && !SHOW_EMPTY_EFFECT_ROW {
        ty.show()
    } else {
        format!("{} ! {}", ty.show(), show_effects(e))
    }
}

#[cfg(test)]
mod tests {
    use super::{EffRow, Label, Sym, Type};

    #[test]
    fn simultaneous_instantiation_respects_type_and_row_binders() {
        let a = Sym::from("a");
        let b = Sym::from("b");
        let effect = Sym::from("State");
        let row = |ty, tail| {
            Type::Row(EffRow::Extend(
                Label {
                    name: effect,
                    args: vec![ty],
                },
                Box::new(tail),
            ))
        };
        let body = row(Type::Var(a), EffRow::Var(a));
        let input = Type::Tuple(vec![
            body.clone(),
            Type::Forall(a, Box::new(body.clone())),
            Type::RowForall(a, Box::new(body)),
        ]);
        assert_eq!(
            input.instantiate(&[(a, Type::Var(b)), (b, Type::I64)], &[(a, EffRow::Empty)]),
            Type::Tuple(vec![
                row(Type::Var(b), EffRow::Empty),
                Type::Forall(a, Box::new(row(Type::Var(a), EffRow::Empty))),
                Type::RowForall(a, Box::new(row(Type::Var(b), EffRow::Var(a)))),
            ])
        );
    }

    // Deep enough to overrun a native walk many times over, and mixed so
    // every child position crosses the native depth limit.
    const DEEP_TYPE_DEPTH: usize = 200_000;

    fn deep_type(leaf: Type) -> Type {
        nested(DEEP_TYPE_DEPTH, leaf)
    }

    fn nested(depth: usize, leaf: Type) -> Type {
        let effect = Sym::from("State");
        (0..depth).fold(leaf, |inner, level| match level % 4 {
            0 => Type::OrNull(Box::new(inner)),
            1 => Type::Tuple(vec![Type::Int, inner]),
            2 => Type::Fun(vec![Type::Bool], EffRow::Empty, Box::new(inner)),
            _ => Type::Row(EffRow::Extend(
                Label {
                    name: effect,
                    args: vec![inner],
                },
                Box::new(EffRow::Empty),
            )),
        })
    }

    #[test]
    fn deep_types_copy_compare_and_drop_on_an_ordinary_stack() {
        let ty = deep_type(Type::Int);
        let copy = ty.clone();
        assert_eq!(ty, copy);
        assert!(ty < deep_type(Type::Bool));
        drop(copy);
    }

    // A printed label is spliced into the row around it, so rendering costs
    // the square of the row nesting and gets a shallower type.
    const RENDERED_DEPTH: usize = DEEP_TYPE_DEPTH / 10;

    #[test]
    fn deep_types_walk_substitute_and_render_on_an_ordinary_stack() {
        let a = Sym::from("a");
        let open = deep_type(Type::Var(a));
        assert_eq!(open.subterms().filter(|t| **t == Type::Var(a)).count(), 1);
        let closed = open.subst_var(a, &Type::Int);
        assert!(closed == deep_type(Type::Int) && closed.is_mono());
        assert_eq!(closed.map_rows(&EffRow::clone), closed);
        let shown = nested(RENDERED_DEPTH, Type::Var(a)).show();
        assert_eq!(shown.matches("State").count(), RENDERED_DEPTH / 4);
    }
}
