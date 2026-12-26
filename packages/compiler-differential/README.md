# compiler-differential

Compare a reference Prism compiler and a standalone Prism driver on trusted single-file programs. Build from this directory with a compiler that includes the Test.Differential modules.

```sh
prism test .
prism src/Main.pr -o compare
left=$(command -v prism)
right=/absolute/path/to/standalone/bin/prism
./compare check "$left" "$right" Input.pr
./compare generate "$left" "$right" 10
./compare run "$left" "$right" Input.pr 20 > reduced.pr
./tests/smoke.sh "$PWD/compare" "$left" "$right"
```

In the sibling `prism-in-prism` checkout, run `just standalone` once or set `PRISM_HOST` to an installed driver. Rebuild the image after compiler edits. Use `just diff FILE`, `just reduce FILE`, `just replay` and `just sweep` for regressions. `just campaign SEED COUNT` generates inputs and mutates the saved handler and state fixtures. Minimized failures go to `target/regressions`.

- `check` compares compiler exit statuses. Two rejections are inconclusive.
- `generate` executes seeded programs with shadowed bindings and handlers that resume zero, one or two times.
- `run` compares execution status, stdout and stderr. A failed build is inconclusive.
- `routes` compares reference execution with the installed compiler, then compares its default and general effect routes directly. Run `just routes` in the sibling checkout for the full non-filesystem corpus.
- `llvm` compares raw IR, including headers and target metadata.
- `mutate` replaces integer literals with zero and one, skipping duplicate sources.
- `meta-ref` and `meta-host` check whether adding parentheses around a literal preserves execution on one compiler.

Exit 0 means agreement, 1 a reproduced difference and 2 an inconclusive trial or invalid input. The optional final argument bounds reduction proposals. It defaults to zero, or 12 for mutation where it also bounds the mutation search. Generation takes a count and optional starting seed (default 1), with a fixed reduction budget.

The runner deletes line chunks and edits tokens, then replays the selected path. It prints the reduced source to stdout and reports the two BLAKE3 keys, path and failure class on stderr. The same failure class can have multiple causes.

## Regression cases

```sh
DIFF_CORPUS=cases ./compare llvm "$left" "$right" Input.pr 10 > small.pr
./compare replay "$left" "$right" cases
```

From this package in the Prism checkout, run `./tests/dogfood.sh "$left" "$right" ../../../prism-in-prism/src` to build both tools with each compiler, compare their clone reports and replay the cases in `tests/fixtures/compiler-differential`. The compound assignment fixture catches a second call to an effectful index when updating an array inside a record.

Each `.case` file contains the relation, failure class and reduced source. Replay validates all digests before running the cases and reports each as fixed, reproduced, changed or blocked. An empty or corrupt corpus returns 2.

Use trusted inputs only. Each invocation gets a fresh directory, a clean environment with inherited PATH, 30 seconds per compiler, 3 seconds per program and 64 MiB per output stream. Programs can still access the host.

## Optimizer qualification

From the sibling `prism-in-prism` checkout, use a fresh output directory and set `PRISM_HOST` to the installed self-hosted compiler if it lives outside `target/standalone/bin`.

```sh
just optimizer-lab target/lab --suite
just optimizer-lab target/resumptions --resumptions --budget 4
just optimizer-replay path/to/receipt.case
just optimizer-replay path/to/receipt.case --repair
```

Execution disagreement and invalid LLVM fail qualification. LLVM text differences are diagnostic. Inspect per-program counters in `scoreboard.json` and totals in `summary.json`. Use `--baseline OLD/scoreboard.json --guard-costs` to reject allocation or RC growth against a previous Prism run on the same inputs.

Add `--runs 5` on an idle host for alternating native builds and runs. Budgets are advisory unless you pass `--enforce-budgets`. Both the lab and `just scoreboard` accept `--budgets limits.json` with overrides such as `{"clean":0.4,"run":0.9,"rss":2,"size":1.25}`. Time ratios are minimum Rust seconds divided by Prism seconds. Memory and size ratios are maximum Prism usage divided by Rust usage.

For a reproducible execution disagreement it reduces the original comparison, then replays the reduction before storing the case. Replay requires the original compiler fingerprints. Use `--repair` with the replacement tools to require successful agreement. Only replay trusted cases.

For a multi-module lowering refusal, run `python3 scripts/qualification.py REF HOST OUT Input.pr --keys accept lowered-0 --imports Test/Bench.pr`. Supply import paths relative to the entry directory. A different diagnostic or effect row does not count as reproducing the refusal.
