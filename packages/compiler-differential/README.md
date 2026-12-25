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
