//! The kind vocabulary of type parameters.
//!
//! The classifier the surface grammar parses and the kind checker consumes.
//! Ground kinds classify types, rows, and type-level naturals; `Fun` is the
//! kind of a type constructor.

// The kind (sort) of a type-level parameter. Most parameters have kind `Type`
// (`*`); a parameter annotated `: Row` ranges over effect rows, so a data-type
// field may reference it in a `! {..}` position (`type Cmd(a, e : Row)`); a
// parameter annotated `: Nat` ranges over type-level natural literals (a
// dimension position, `type Vec(a, n : Nat)`), inhabited by `0`, `1`, `2`, ...
// with unification by literal equality only (no dimension arithmetic). `Fun`
// is the kind of a type constructor once it is applied: `Vec : Type -> Nat ->
// Type` is `Fun(Type, Fun(Nat, Type))`. HKT of a variable head (`f(a)`) is still
// handled structurally by `App`/`Con` unification; an unannotated parameter
// defaults to `Type` so the whole existing corpus is unchanged.
#[derive(Debug, Default)]
pub enum Kind {
    #[default]
    Type,
    Row,
    Shape,
    Nat,
    Fun(Box<Self>, Box<Self>),
}

impl Kind {
    #[must_use]
    pub const fn is_row(&self) -> bool {
        matches!(self, Self::Row | Self::Shape)
    }

    // The arrow kind of a constructor whose parameters have kinds `params` and
    // whose result is `Type`: `[Type, Nat]` becomes `Type -> Nat -> Type`. This
    // is the sole constructor of `Kind::Fun`; the kind checker builds a
    // constructor's kind here and checks each applied argument against the
    // domain it peels off, so an over- or mis-applied constructor is a kind
    // error rather than a downstream unification failure.
    #[must_use]
    pub fn arrow(params: &[Self]) -> Self {
        params.iter().rev().fold(Self::Type, |acc, k| {
            Self::Fun(Box::new(k.clone()), Box::new(acc))
        })
    }

    /// The ground kinds at the leaves, left to right, joined by arrows.
    #[must_use]
    pub fn show(&self) -> String {
        let mut out = String::new();
        let mut pending = vec![self];
        while let Some(kind) = pending.pop() {
            let leaf = match kind {
                Self::Type => "Type",
                Self::Shape => "Shape",
                Self::Row => "Row",
                Self::Nat => "Nat",
                Self::Fun(a, b) => {
                    pending.extend([&**b, &**a]);
                    continue;
                }
            };
            if !out.is_empty() {
                out.push_str(" -> ");
            }
            out.push_str(leaf);
        }
        out
    }

    // A ground kind copies itself, an arrow leaves a shell whose sides the
    // caller fills in.
    fn shell(&self) -> Self {
        match self {
            Self::Type => Self::Type,
            Self::Shape => Self::Shape,
            Self::Row => Self::Row,
            Self::Nat => Self::Nat,
            Self::Fun(..) => Self::Fun(Box::default(), Box::default()),
        }
    }
}

// An arrow is as long as a constructor's parameter list, so copying, comparing
// and freeing one walk a heap work list rather than the native stack.
impl Clone for Kind {
    fn clone(&self) -> Self {
        let mut out = self.shell();
        if let Self::Fun(..) = self {
            let mut pending = vec![(self, &mut out)];
            while let Some(pair) = pending.pop() {
                if let (Self::Fun(a, b), Self::Fun(x, y)) = pair {
                    (**x, **y) = (a.shell(), b.shell());
                    pending.extend([(&**a, &mut **x), (&**b, &mut **y)]);
                }
            }
        }
        out
    }
}

impl PartialEq for Kind {
    fn eq(&self, other: &Self) -> bool {
        let mut pending = Vec::new();
        let mut pair = (self, other);
        loop {
            match pair {
                (Self::Fun(a, b), Self::Fun(x, y)) => pending.extend([(&**a, &**x), (&**b, &**y)]),
                (a, b) if std::mem::discriminant(a) == std::mem::discriminant(b) => {}
                _ => return false,
            }
            let Some(next) = pending.pop() else {
                return true;
            };
            pair = next;
        }
    }
}

impl Eq for Kind {}

impl Drop for Kind {
    fn drop(&mut self) {
        // A kind with no arrow below it has nothing nested to take apart, which
        // is also what ends the teardown of each emptied arrow below.
        let Self::Fun(a, b) = self else { return };
        if !matches!((&**a, &**b), (Self::Fun(..), _) | (_, Self::Fun(..))) {
            return;
        }
        let mut pending = vec![std::mem::take(&mut **a), std::mem::take(&mut **b)];
        while let Some(mut kind) = pending.pop() {
            if let Self::Fun(a, b) = &mut kind {
                pending.extend([std::mem::take(&mut **a), std::mem::take(&mut **b)]);
            }
        }
    }
}
