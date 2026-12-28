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
./compare routes "$left" "$right" Input.pr > reduced.pr
./tests/smoke.sh "$PWD/compare" "$left" "$right"
```

In the sibling `prism-in-prism` checkout, run `just standalone` once or set `PRISM_HOST` to an installed driver. Rebuild the image after compiler edits. Use `just diff FILE`, `just reduce FILE`, `just replay` and `just sweep` for regressions. `just campaign SEED COUNT` generates inputs and mutates the saved handler and state fixtures. Minimized failures go to `target/regressions`.

- `check` compares compiler exit statuses. Two rejections are inconclusive.
- `generate` executes seeded programs with shadowed bindings and handlers that resume zero, one or two times.
- `run` compares execution status, stdout and stderr between a reference build and an installed build. A one-sided build failure is a difference.
- `routes` compares the reference interpreter with LLVM, native stack slots and native linear scan from the installed driver. The route name `native` selects `--backend native-stack` so recorded cases keep their original allocator. Run `just routes` in the sibling checkout for the tracked non-filesystem corpus.
- `effects` runs the previous three-build comparison of reference execution, installed default lowering and installed general effect lowering. Existing cases stored under the old `routes` name still replay this comparison.
- `llvm` compares raw IR, including headers and target metadata.
- `mutate` replaces integer literals with zero and one, skipping duplicate sources.
- `meta-ref` and `meta-host` check whether adding parentheses around a literal preserves execution on one compiler.

Exit 0 means agreement, 1 a reproduced difference and 2 an inconclusive trial or invalid input. The optional final argument bounds reduction proposals. The default is 12 for `routes` and `mutate`, and zero for the other file comparisons. For mutation the same budget also bounds the mutation search. Generation takes a count and optional starting seed (default 1), with a fixed reduction budget.

The runner deletes line chunks and edits tokens, then replays the selected path. It prints the reduced source to stdout and reports the two BLAKE3 keys, path and failure class on stderr. The same failure class can have multiple causes.

## Route selection

With no options, `routes` runs all four routes. To choose a subset or pass flags, list at least two different names. Each `--route NAME` starts a group. All arguments up to the next group are literal argv entries for that route. The first selected route is the baseline. The runner supplies the source, output path and backend.

```sh
./compare routes "$left" "$right" Input.pr 40 \
  --route interpreter -O0 \
  --route llvm -O2 --backend-opt 2 \
  --route native -O1 --general \
  --route native-scan -O2

DIFF_CORPUS=cases ./compare routes "$left" "$right" Input.pr \
  --route llvm --route native-scan -O2 > small.pr
./compare replay "$left" "$right" cases
```

`generate` and `mutate` also accept these groups after their positional arguments. Without groups they retain the reference-versus-installed comparison. The reference CLI uses `check` and `run --record` in a private directory. Recording avoids printing the interpreter's return value on stdout. The runner removes the final recording report and matching check diagnostics from stderr, preserving program bytes and explicit exit codes.

If some routes build and others reject the source, the runner shrinks the source while preserving the failing route names and compiler statuses. Shared rejection, timeouts, output limits and unavailable tools are inconclusive. Runtime differences preserve the route pair and the exit statuses or first differing stream byte. A zero budget skips shrinking but still verifies the witness. New route cases store the ordered names and flags, so replay only needs the two tool paths and the corpus directory.

For a self-hosted comparison, build this package with the installed driver and use its bounded Core evaluator. Supply the same absolute driver path in both slots.

```sh
"$right" build src/Main.pr -o compare
./compare routes "$right" "$right" Input.pr \
  --route evaluator --route llvm --route native --route native-scan
```

The evaluator uses `exec interpret --live` for trusted programs. It serves console input and host operations, including filesystem access, in the trial directory. Programs can still access absolute paths. Local teleport uses single-use handles within one evaluation. Wire compatibility requires separate transport tests. A check failure participates in the build comparison. A stopped evaluation, including an unsupported host operation, is inconclusive. Include both `--route interpreter` and `--route evaluator` with separate tool paths to qualify the evaluator against the reference.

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
