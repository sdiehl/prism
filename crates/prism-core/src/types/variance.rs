//! Stored occurrences of nominal parameters, independent of runtime layout.
use super::ty::{Kind, Type, ARRAY};
use prism_common::sym::Sym;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Variance {
    Unused,
    Covariant,
    Contravariant,
    #[default]
    Invariant,
}

pub type Variances = BTreeMap<Sym, Vec<Variance>>;

impl Variance {
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Unused | Self::Invariant => "invariant",
            Self::Covariant => "covariant",
            Self::Contravariant => "contravariant",
        }
    }

    #[must_use]
    pub fn join(self, other: Self) -> Self {
        if self == Self::Unused {
            other
        } else if other == Self::Unused || self == other {
            self
        } else {
            Self::Invariant
        }
    }

    #[must_use]
    pub const fn compose(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unused, _) | (_, Self::Unused) => Self::Unused,
            (Self::Invariant, _) | (_, Self::Invariant) => Self::Invariant,
            (Self::Covariant, v) | (v, Self::Covariant) => v,
            (Self::Contravariant, Self::Contravariant) => Self::Covariant,
        }
    }

    #[must_use]
    pub fn at(name: Sym, args: Option<&[Self]>, index: usize) -> Self {
        if name.as_str() == ARRAY && index == 0 {
            return Self::Covariant;
        }
        args.and_then(|s| s.get(index)).copied().unwrap_or_default()
    }
}

/// Infer one round from saturated field types. During convergence an unused
/// edge contributes no sign. Freeze it to invariance before admitting coercions.
pub fn occurrences<'a>(
    fields: impl Iterator<Item = &'a Type>,
    param: Sym,
    kind: &Kind,
    env: &Variances,
) -> Variance {
    if *kind != Kind::Type {
        return Variance::Invariant;
    }
    fields.fold(Variance::Unused, |v, t| v.join(occurs(t, param, env)))
}

// Each node carries the sign of its position, composed down from the root.
// Composition distributes over the join, so joining the signs of the
// occurrences gives the same answer as composing on the way back up.
fn occurs(t: &Type, p: Sym, env: &Variances) -> Variance {
    let mut found = Variance::Unused;
    let mut work = vec![(t, Variance::Covariant)];
    while let Some((t, sign)) = work.pop() {
        match t {
            Type::Var(n) if *n == p => found = found.join(sign),
            Type::Forall(n, _) | Type::RowForall(n, _) if *n == p => {}
            Type::Fun(args, row, result) => {
                work.push((result, sign));
                let flipped = sign.compose(Variance::Contravariant);
                work.extend(args.iter().map(|a| (a, flipped)));
                let fixed = sign.compose(Variance::Invariant);
                row.for_each_arg(&mut |a| work.push((a, fixed)));
            }
            Type::Con(n, args) => work.extend(args.iter().enumerate().map(|(i, a)| {
                let at = Variance::at(*n, env.get(n).map(Vec::as_slice), i);
                (a, sign.compose(at))
            })),
            _ => {
                let fixes = matches!(
                    t,
                    Type::App(..) | Type::Row(..) | Type::Forall(..) | Type::RowForall(..)
                );
                let sign = if fixes {
                    sign.compose(Variance::Invariant)
                } else {
                    sign
                };
                t.each_child(&mut |a| work.push((a, sign)));
            }
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::Variance::{Contravariant as N, Covariant as P, Invariant as I, Unused as U};

    #[test]
    fn exhaustive_sign_tables() {
        let signs = [U, P, N, I];
        let join = [[U, P, N, I], [P, P, I, I], [N, I, N, I], [I, I, I, I]];
        let compose = [[U, U, U, U], [U, P, N, I], [U, N, P, I], [U, I, I, I]];
        for (i, a) in signs.into_iter().enumerate() {
            for (j, b) in signs.into_iter().enumerate() {
                assert_eq!(a.join(b), join[i][j]);
                assert_eq!(a.compose(b), compose[i][j]);
            }
        }
    }
}
