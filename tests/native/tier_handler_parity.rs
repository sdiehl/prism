//! Compare every handler fixture against the interpreter at each optimization level.

use std::path::{Path, PathBuf};
use std::{env, fs};

use prism::default_roots;

use crate::support::{check_native_parity, parallel_check, require_cc};

// The curated corpus: `(name, prelude-free source)`. The harness prepends the
// prelude via `support::source`, mirroring tests/cases/run/*.pr. Each program is
// well-typed, takes no input, and prints only `Int`s, so its output is a pure
// function of the source. The comment on each names the handler shape it exercises.
// An unmarked op is `many` (multishot-capable); `once` resumes exactly once in
// tail position; `never` discards the continuation. A clause may use a grade at
// least as restrictive as the op's declared grade.
const PROGRAMS: &[(&str, &str)] = &[
    // Single-op handler with an explicit-continuation clause and a `return` arm.
    (
        "single_return",
        r"effect Reader
  ask(Unit) : Int
fn use_env(x) : Int ! {Reader} = x + ask(())
fn main() =
  println(handle use_env(10) with {
    ask(u) resume k => k(5),
    return r => r
  })
",
    ),
    // Single-op handler with NO `return` arm (the identity return is implicit);
    // the result type is checked by `run`'s signature.
    (
        "no_return",
        r"effect Reader
  ask(Unit) : Int
fn use_env(x) : Int ! {Reader} = x + ask(())
fn run() : Int =
  handle use_env(10) with {
    ask(u) resume k => k(5)
  }
fn main() = println(run())
",
    ),
    // Multi-op handler: two ops of one effect (get/put), both resumed once.
    (
        "multi_op",
        include_str!("../fixtures/programs/unformatted/tier_handler_parity/multi_op.pr"),
    ),
    // A `once`-graded op: the clause resumes exactly once, in tail position, and
    // the continuation is never named. Two performs, one clause.
    (
        "once_grade",
        include_str!("../fixtures/programs/unformatted/tier_handler_parity/once_grade.pr"),
    ),
    // A `never`-graded op: the clause resumes zero times (the captured
    // continuation is discarded and the clause body becomes the handler result).
    // Exercised on both the taken and untaken abort path.
    (
        "never_grade",
        include_str!("../fixtures/programs/unformatted/tier_handler_parity/never_grade.pr"),
    ),
    // Multishot: the clause resumes its continuation many times (once per
    // candidate) and concatenates the outcomes. `k` is an ordinary closure.
    (
        "multishot",
        include_str!("../fixtures/programs/tier_handler_parity/multishot.pr"),
    ),
    // Multishot with a pruning `reject` arm alongside the resuming `choose` arm:
    // a search that both branches and dead-ends within one handler.
    (
        "multishot_prune",
        include_str!("../fixtures/programs/tier_handler_parity/multishot_prune.pr"),
    ),
    // Nested handlers: an Ask handler wrapping the body, itself inside a Log
    // handler, so each performs to a different enclosing region.
    (
        "nested",
        include_str!("../fixtures/programs/unformatted/tier_handler_parity/nested.pr"),
    ),
    // Nested handlers with non-tail resumption: the inner clause binds the
    // resume's result, prints it, then keeps computing, and its body performs Log
    // known only to the outer handler, so resumptions forward out and back.
    (
        "nested_nontail",
        include_str!("../fixtures/programs/unformatted/tier_handler_parity/nested_nontail.pr"),
    ),
    // A single handler mixing all three grades: `once ask`, a many `double`
    // (explicit tail resume), and `never quit` (discards the continuation).
    (
        "mixed_grades",
        include_str!("../fixtures/programs/unformatted/tier_handler_parity/mixed_grades.pr"),
    ),
    // Parameter-passing state handler: each clause returns a function of the
    // threaded state and the `return` arm closes over it. Exercises the state
    // accumulator lowering (get/put threaded as a parameter).
    (
        "param_state",
        include_str!("../fixtures/programs/tier_handler_parity/param_state.pr"),
    ),
];

// A per-process scratch directory the program `.pr` files are written into,
// removed when the guard drops.
struct Scratch {
    dir: PathBuf,
}

impl Scratch {
    fn new() -> Self {
        let dir = env::temp_dir().join(format!("prism_tier_handler_{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        Self { dir }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

// Compare stdout, exit status and leaks with the interpreter at every
// optimization level.
#[test]
fn handlers_agree_across_tiers() {
    require_cc();
    let scratch = Scratch::new();
    let paths: Vec<PathBuf> = PROGRAMS
        .iter()
        .map(|(name, src)| {
            let path = scratch.dir.join(format!("{name}.pr"));
            fs::write(&path, src).unwrap();
            path
        })
        .collect();
    let roots = default_roots(Path::new("."));

    let mut fails = Vec::new();
    for (label, opt) in crate::LEVELS {
        let cfg = crate::configured(opt, true);
        let tag = format!("tier-handler-{label}");
        let roots = &roots;
        let cfg = &cfg;
        fails.extend(parallel_check(&paths, |case| {
            check_native_parity(case, &tag, |full, bin| {
                prism::build_on(full, roots, bin, cfg)
            })
        }));
    }
    assert!(
        fails.is_empty(),
        "{} of {} (program x tier) handler checks diverged from the interpreter; \
         a tier that disagrees means the effect lowering became observable:\n{}",
        fails.len(),
        PROGRAMS.len() * crate::LEVELS.len(),
        fails.join("\n")
    );
}
