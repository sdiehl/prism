# Shared behavior suite

Run `PRISM_HOST=/absolute/path/to/bin/prism python3 scripts/behavior.py` with an installed self-hosted image. The default image is `compiler/target/standalone`. Use `--full` for the complete inventory and mutations, `--opt 2 --general` to force general effects, or `--group check|execution|properties` to isolate a gate. Add `--fail-fast` to print the first failure and stop scheduling cases while in-flight jobs finish.

[compiler-differential](../packages/compiler-differential/) executes each program in a fresh directory. The Core evaluator, LLVM, native stack slots and native linear scan must each match pinned stdout, stderr and exit status. The compiler optimization level varies independently of LLVM, which stays at O0. A timeout, evaluator refusal or wrong observation fails the gate.

- [Programs](programs/cases.jsonl) retain interpreter snapshot outputs and non-unit results.
- [Regressions](regressions/cases.jsonl) include the cross-tier corpus observed with the v0.39 interpreter. [Runtime](runtime/cases.jsonl) adds input and failing executions.
- [Positive checks](programs/check.jsonl) must also build an executable. Declaration-only fixtures marked `library` get a temporary main for linking. [Negative cases](negative/cases.jsonl) pin the first error code and byte span and must leave no executable.
- [Controls](toolchain/controls.jsonl) deliberately corrupt observations. [Rebuilds](bootstrap/rebuild.jsonl) compare LLVM from two isolated directories.
- [Campaigns](properties/campaigns.jsonl) use seeded generation and mutation. Replay reduced cases with `compare replay "$driver" "$driver" target/behavior/reduced`.

Add one row per source and review expected results independently. The [inventory](toolchain/retained.tsv) records the coverage inherited from the [Rust suite](https://github.com/sdiehl/prism/tree/v0.39.0/tests).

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

Set `PRISM` to the reference CLI and `PRISM_HOST` to the candidate. Check the examples and [paired controls](toolchain/faults.jsonl) separately.

```sh
python3 scripts/reference_corpus.py "$PRISM" target/reference-corpus.json
python3 scripts/fault_parity.py "$PRISM" "$PRISM_HOST" target/faults.json
```
