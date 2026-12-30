# REPL measurements

Run from `compiler/` on a quiet macOS arm64 host. Use the published executables for latency. Supply absolute paths to the two binaries and a fresh output directory.

```sh
python3 scripts/repl_bench.py -n 5 "$RUST39" "$SNOWDROP" --output "$OUT/immediate.json"
python3 scripts/repl_bench.py -n 5 --pause 1 "$RUST39" "$SNOWDROP" --output "$OUT/warm.json"
python3 benches/repl_profile.py --previous "$SNOWDROP" "$OUT/probe"
```

The terminal benchmark starts a fresh process for every sample after a discarded warmup. Echo runs from launch through the first visible keystroke. Submission runs from sending the expression through the next prompt after the answer. The pause gives background initialization a one-second head start. The session stays on its default evaluator throughout.

The probe builds a private LLVM O2 compiler from the current prepared sources. To repeat the historical measurement, use the Snowdrop compiler sources at `50535dd4` with the current benchmark files and split emit/link helper in `scripts/single_binary.py`. Run `python3 scripts/successor.py stamp src/Stage0.pr` first. An existing build directory containing `plain/prism.ll` and `resources/` can be supplied with `--prepared DIR` instead.

Counters cover exclusive intervals in one scripted session. Checking starts at entry dispatch and includes cache lookup. Elaboration includes preparation of the executable Core. Execution ends on the first return from the expression to the generated session main. Showing the value also runs on the CEK machine. Display handles the final text and effects. Input, startup and shutdown are accounted separately. The probe checks every answer and effect, expected cache hits, cell and byte totals, and zero leaks. Its instruction counts include instrumentation. Use the unmodified binaries for wall time.

[Historical measurements](repl.csv) were taken on an Apple M5 running macOS arm64. Each latency is the median of five sessions. The pause precedes the first submission and is excluded from the timer. Blank pause values identify the separate instrumented session.

The first experiment compared Rust 0.39 with Snowdrop. The second compared Snowdrop, parent `25eae39f` and a candidate that reused indexes and kept recent bindings in a persistent chain. Both development builds used Snowdrop and LLVM O2.
