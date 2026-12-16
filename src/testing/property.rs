//! Property-specific context inside the existing assertion failure ABI.
//! All generation, candidate selection and replay checks live in Quickcheck.

use std::fmt;

use serde::Serialize;

use crate::cli::test::TestOptions;

const SCHEMA: &str = "prism-property-v1";

pub(super) fn arguments(options: &TestOptions) -> Vec<String> {
    let Some(seed) = options.seed else {
        return Vec::new();
    };
    // Test.pr parses signed Ints. Carry all 64 seed bits across that boundary.
    vec![
        SCHEMA.into(),
        seed.cast_signed().to_string(),
        options.case.map_or_else(String::new, |i| i.to_string()),
        options.shrink_path.clone().unwrap_or_default(),
    ]
}

pub(super) fn path_length(path: &str) -> Option<usize> {
    if path == "root" {
        return Some(0);
    }
    path.split('.').try_fold(0, |n, index| {
        let child = index.parse::<usize>().ok()?;
        (child.to_string() == index).then_some(n + 1)
    })
}

#[derive(Serialize)]
pub(super) struct Property<'a> {
    original: &'a str,
    shrunk: &'a str,
    seed: u64,
    case_seed: u64,
    iteration: u32,
    size: usize,
    shrinks: usize,
    attempts: usize,
    path: &'a str,
    exhausted: bool,
}

impl<'a> Property<'a> {
    pub(super) fn decode(context: &'a [String]) -> Option<Self> {
        let [tag, original, shrunk, seed, case_seed, iteration, size, path, attempts, exhausted] =
            context
        else {
            return None;
        };
        if tag != SCHEMA {
            return None;
        }
        let shrinks = path_length(path)?;
        Some(Self {
            original,
            shrunk,
            seed: seed.parse().ok()?,
            case_seed: case_seed.parse().ok()?,
            iteration: iteration.parse().ok()?,
            size: size.parse().ok()?,
            shrinks,
            attempts: attempts.parse().ok()?,
            path,
            exhausted: exhausted.parse().ok()?,
        })
    }

    pub(super) fn command(&self, input: &str, id: &str) -> String {
        let quote = |s: &str| format!("'{}'", s.replace('\'', "'\\''"));
        format!(
            "prism test {} {} --exact --seed {} --case {} --shrink-path {}",
            quote(input),
            quote(id),
            self.seed,
            self.iteration,
            self.path
        )
    }
}

impl fmt::Display for Property<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "  Original: {}", self.original)?;
        writeln!(f, "  Shrunk: {}", self.shrunk)?;
        writeln!(f, "  Iteration: {} (size {})", self.iteration, self.size)?;
        writeln!(
            f,
            "  Shrinks: {} ({} candidates checked)",
            self.shrinks, self.attempts
        )?;
        writeln!(f, "  Seed: {} (case seed {})", self.seed, self.case_seed)?;
        if self.exhausted {
            writeln!(f, "  Shrink budget exhausted")?;
        }
        write!(f, "  Path: {}", self.path)
    }
}
