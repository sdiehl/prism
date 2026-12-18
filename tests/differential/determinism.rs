use crate::support::{parallel_each, sharded_corpus, source};
use prism::{DumpPhase, Sym};
use std::collections::BTreeSet;
use std::path::Path;

// Fresh binders guarantee reverse allocation order even in a warm process.
#[test]
fn symbol_order_preserves_spelling_and_binder_identity() {
    let z = Sym::fresh_named(Sym::new("z"));
    let a = Sym::fresh_named(Sym::new("a"));
    let other_a = Sym::fresh_named(a);
    let keys = BTreeSet::from([z, a, other_a]);
    let names: Vec<_> = keys.iter().map(|key| key.as_str()).collect();
    assert_eq!(names, ["a", "a", "z"]);
}

const P: &str = "\
fn compose(f : (b) -> c, g : (a) -> b, x : a) : c = f(g(x))
fn inc(n : Int) : Int = n + 1
fn dbl(n : Int) : Int = n + n
fn main() : Int = compose(inc, dbl, 20)
";

const UNRELATED: &str = "\
type Tree(a) = Leaf | Node(Tree(a), a, Tree(a))
fn sz(t : Tree(a)) : Int =
  match t of
    Leaf => 0
    Node(l, _, r) => sz(l) + 1 + sz(r)
fn main() : Int = sz(Node(Leaf, 7, Node(Leaf, 8, Leaf)))
";

fn core_hash(src: &str) -> String {
    prism::dump(DumpPhase::CoreHash, src).expect("program compiles")
}

// Compiling an unrelated program in between (which advances the global fresh-id
// counter and interns new spellings) must not change P's canonical core hash.
#[test]
fn core_hash_is_independent_of_prior_compilations() {
    let first = core_hash(P);
    let _ = core_hash(UNRELATED);
    let _ = core_hash(UNRELATED);
    let again = core_hash(P);
    assert_eq!(
        first, again,
        "core hash depends on prior-compilation intern/fresh history"
    );
}

// Interleaving the two programs must not change either one's hash: a warm
// process compiling many projects reaches the same canonical result as a cold
// one compiling a single project.
#[test]
fn core_hash_is_independent_of_interleaving() {
    let solo = core_hash(P);
    let _ = core_hash(UNRELATED);
    let _ = core_hash(P);
    let _ = core_hash(UNRELATED);
    let interleaved = core_hash(P);
    assert_eq!(solo, interleaved, "core hash depends on interleaving order");
}

// The stdlib hash is a pure function of the compiler and stdlib source, never of
// what else the process has compiled.
#[test]
fn stdlib_hash_is_independent_of_prior_compilations() {
    let first = prism::stdlib_hash().expect("stdlib compiles").root;
    let _ = core_hash(UNRELATED);
    let _ = core_hash(P);
    let again = prism::stdlib_hash().expect("stdlib compiles").root;
    assert_eq!(first, again, "stdlib root depends on prior compilations");
}

// Independent compilations on many threads (each self-contained on its own
// thread) that also churn the shared interner yield one hash. NOTE: this covers
// only CROSS-compilation parallelism. INTRA-compilation parallelism (one
// compilation spread across `query_threads` workers, where a `Sym` crosses
// worker threads) is exercised by `tests/native/compiler_cache.rs`
// (`query_threads=1` vs `=N`, byte-diffed). Symbol-universe changes must preserve
// BOTH invariants: a thread-local universe passes this test but fails that one.
#[test]
fn core_hash_is_independent_of_parallel_scheduling() {
    let expected = core_hash(P);
    let handles: Vec<_> = (0..8)
        .map(|i| {
            std::thread::spawn(move || {
                // Interleave unrelated allocations with the parallel compilations.
                if i % 2 == 0 {
                    let _ = core_hash(UNRELATED);
                }
                core_hash(P)
            })
        })
        .collect();
    for h in handles {
        assert_eq!(
            h.join().expect("thread"),
            expected,
            "core hash depends on parallel scheduling"
        );
    }
}

// Compare errors too. Some introspection phases only accept particular inputs.
fn check_history(label: &str, src: &str) {
    let _ = core_hash(UNRELATED);
    let render = |&phase| prism::dump(phase, src).map_err(|error| error.to_string());
    let before: Vec<_> = DumpPhase::ALL.iter().map(render).collect();
    let _ = core_hash(P);
    let mut changed = Vec::new();
    for (phase, first) in DumpPhase::ALL.iter().zip(before) {
        let second = render(phase);
        if first != second {
            changed.push(phase);
            if let (Ok(a), Ok(b)) = (first, second) {
                if let Some((left, right)) = a.lines().zip(b.lines()).find(|(x, y)| x != y) {
                    eprintln!("{label} {phase} differs: {left:.140} vs {right:.140}");
                }
            }
        }
    }
    assert!(
        changed.is_empty(),
        "{label} depends on warmup history in {changed:?}"
    );
}

#[test]
fn dumps_and_diagnostics_survive_prior_requests() {
    check_history("valid", P);
    check_history("leaderboard", &source(Path::new("examples/leaderboard.pr")));
    check_history("invalid", "fn main() : Int = true");
}

#[test]
#[ignore = "run with just bootstrap-history for all sentinel dump phases"]
fn corpus_dump_history() {
    let paths = sharded_corpus();
    assert!(!paths.is_empty());
    let (failures, checked) = parallel_each(&paths, |path| {
        check_history(&path.display().to_string(), &source(path));
        Ok(())
    });
    assert!(failures.is_empty(), "{failures:?}");
    assert_eq!(checked.len(), paths.len());
}
