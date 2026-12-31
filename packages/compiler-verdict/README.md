# compiler-verdict

Replay a measured list-helper decision from a trusted report. This package depends on public Prism libraries and a split compiler. It runs without Python, Lean, compiler internals or a store checkout.

```sh
prism build src/Main.pr -o verdict
./verdict report.json
./verdict "$PRISM" report.json "$REVIEWED_DIGEST"
```

The first invocation prints the BLAKE3 digest of the exact report. Supply the digest retained by the reviewer and an absolute driver path to the second invocation. Only run reports you trust. Replay compiles and executes the bundled Prism sources.

- `Compiler.Analysis` checks each allocation derivation against its source and confirms a single allocation site in the candidate.
- `Compiler.Profile` reads the counters. Matched runs require identical input roots, LLVM and a clean leak report. The two held-out programs each contribute three samples. The client uses median wall and CPU time, maximum peak RSS and repeatable allocation counts.
- `compiler-differential` replays the minimized empty-left regression for all three implementations on LLVM O0 and forced-general native O2. Both must produce the pinned state, list values and cleanup order.

A candidate needs at least 1% less total allocated space or 1% less total wall **and** CPU time across the two held-out builds. Each build, including the single frontend self-rebuild, allows at most 5% regression in time, peak RSS or allocation bytes. The frontend executable may grow by at most 1%. All eligible candidates go to human review. If none qualifies, keep the original.

The report producer checks the separately reviewed proof receipts. This client recomputes the performance decision from recorded samples and runs a focused behavioral replay. It does not repeat the proofs, full route matrix or timings.
