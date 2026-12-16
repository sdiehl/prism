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

fn occurs(t: &Type, p: Sym, env: &Variances) -> Variance {
    match t {
        Type::Var(n) if *n == p => Variance::Covariant,
        Type::Forall(n, _) | Type::RowForall(n, _) if *n == p => Variance::Unused,
        Type::Fun(args, row, result) => {
            let mut v = occurs(result, p, env);
            for a in args {
                v = v.join(Variance::Contravariant.compose(occurs(a, p, env)));
            }
            row.for_each_arg(&mut |a| v = v.join(Variance::Invariant.compose(occurs(a, p, env))));
            v
        }
        Type::Con(n, args) => args.iter().enumerate().fold(Variance::Unused, |v, (i, a)| {
            let sign = Variance::at(*n, env.get(n).map(Vec::as_slice), i);
            v.join(sign.compose(occurs(a, p, env)))
        }),
        _ => {
            let mut v = Variance::Unused;
            t.each_child(&mut |a| v = v.join(occurs(a, p, env)));
            if matches!(
                t,
                Type::App(..) | Type::Row(..) | Type::Forall(..) | Type::RowForall(..)
            ) {
                Variance::Invariant.compose(v)
            } else {
                v
            }
        }
    }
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
