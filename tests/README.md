# Shared behavior suite

Run `PRISM_HOST=/absolute/path/to/bin/prism python3 scripts/behavior.py` with an installed self-hosted image. The default image is `compiler/target/standalone`. Use `--full` for the complete inventory and mutations, `--opt 2 --general` to force general effects, or `--group check|execution|properties` to isolate a gate. Add `--fail-fast` to print the first failure and stop scheduling cases while in-flight jobs finish.

[compiler-differential](../packages/compiler-differential/) executes each program in a fresh directory. The Core evaluator, LLVM, native stack slots and native linear scan must each match pinned stdout, stderr and exit status. The compiler optimization level varies independently of LLVM, which stays at O0. A timeout, evaluator refusal or wrong observation fails the gate.

- [Programs](programs/cases.jsonl) retain interpreter snapshot outputs and non-unit results.
- [Regressions](regressions/cases.jsonl) include the cross-tier corpus observed with the v0.39 interpreter. [Runtime](runtime/cases.jsonl) adds input and failing executions.
- [Positive checks](programs/check.jsonl) must also build an executable. Declaration-only fixtures marked `library` get a temporary main for linking. [Negative cases](negative/cases.jsonl) pin the first error code and byte span and must leave no executable.
- [Controls](toolchain/controls.jsonl) deliberately corrupt observations. [Rebuilds](bootstrap/rebuild.jsonl) compare LLVM from two isolated directories.
- [Campaigns](properties/campaigns.jsonl) use seeded generation and mutation. Replay reduced cases with `compare replay "$driver" "$driver" target/behavior/reduced`.

The [template inventory](toolchain/templates.jsonl) runs under `--group check --full`. It checks the output of fusion and performance examples at fixed small inputs, including the two heat solvers assembled from examples. It also checks individual test outcomes and expected CLI rejections. These are behavior checks, not timing budgets.

All 254 interpreter snapshots are checked against live observations. Nine [example paths](programs/examples.jsonl) supply the missing source links. The 30 historical formatter cases now check output, parsed structure and idempotence in [SyntaxLaws](../compiler/tests/positive/SyntaxLaws.pr).

The 163 former Rust pipeline dumps map to 119 rejections and 44 accepted inputs. We test these decisions directly. The old renderings, four certificate reports, four source diffs, five internal dumps and one export listing remain in Git history at `0cb28e1c`. No coverage is claimed for their exact formatting.

Add one row per source. Review expected outcomes independently of the compiler under test. The inventory rejects duplicate, missing and unclassified files.

## CI

Pull requests build the split test image offline from the [pinned release](../compiler/bootstrap.json) on macOS arm64 and Linux arm64 and x86-64. Each host runs the four routes at O0 and again at O2 with general effects forced. Linux x86-64 also runs the complete O2 corpus, frontend expectations and deterministic generation.

To reproduce the bootstrap from `compiler/` with fresh paths, run

```sh
mkdir -p target
python3 scripts/published_seed.py target/previous
scripts/release-source.sh target/compiler.tar.gz
scripts/offline-build.sh target/compiler.tar.gz target/previous target/standalone --split
```

Scheduled and manually dispatched runs add legacy comparisons, mutations and cold O0–O2 fixed points on all three hosts. Publishing requires a successful manual CI run on the exact main commit, including the stripped LLVM O2 release builds.

## Comparing a replacement runner

Run `python3 scripts/reference_corpus.py "$PRISM" target/reference-corpus.json` to check every pinned example against the reference CLI. Its interpreter prints the return value after guest output. Compiler warnings must match a separate check of the same source. The invalid UTF-8 fixture pins the legacy fatal prefix separately from the native runtime prefix.

Run `python3 scripts/fault_parity.py "$PRISM" "$PRISM_HOST" target/faults.json` to exercise the [paired controls](toolchain/faults.jsonl). A repair must turn a pinned rejection into an acceptance. For an execution fault each route must reproduce both the original and altered outputs and reject the altered program against the original expectation. Count only the named discrepancy.

The [Rust reference suite](https://github.com/sdiehl/prism/tree/v0.39.0/tests) remains available at the final Rust release. The [inventory](toolchain/retained.tsv) pins its six test binaries.

The compiler regression gate runs [generated closure cases](../compiler/tests/faults/Closures.pr) through both checking and Core construction. It pairs permitted calls with aliasing, storage and forwarding violations and compares the accepted programs with independent outputs on the evaluator and both backends. To replay, run `python3 compiler/tests/faults.py path/to/image`.
