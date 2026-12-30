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

## Snowdrop baseline

Apple M5, macOS arm64. Median milliseconds over five sessions per configuration. The two right columns include a one-second pause before the first submission, excluded from the timer.

| Operation           | Rust 0.39 | Prism 0.40 | Rust paused | Prism paused |
| ------------------- | --------: | ---------: | ----------: | -----------: |
| Key echo            |    118.58 |       8.15 |      132.99 |         8.05 |
| First range, 1,000  |      2.48 |     335.70 |       13.29 |       100.51 |
| Repeat range, 1,000 |      2.26 |      32.23 |        8.04 |        32.00 |
| Range, 100          |      1.35 |      28.38 |        3.92 |        28.50 |
| Repeat range, 100   |      1.29 |       3.43 |        3.27 |         3.41 |
| Changed arithmetic  |      1.19 |      23.63 |        2.80 |        23.85 |
| Repeat arithmetic   |      1.15 |       0.11 |        2.76 |         0.10 |
| Changed println     |      1.21 |      24.10 |        2.76 |        24.00 |
| Repeat println      |      1.19 |       0.14 |        2.49 |         0.14 |

The probe attributed 22.73 million cells to startup. On changed arithmetic, checking used 348 million instructions and elaboration used 295 million. Execution and showing the result together used about 200 thousand. Repeating the 1,000-element range removed elaboration, leaving 366 million instructions for evaluation and 545 million to show the value. Focus on frontend reuse for edits and the value renderer for long lists.

## Reusing indexes and local bindings

Five sessions per configuration on the same Apple M5. Both development builds used Snowdrop and LLVM O2. The parent is `25eae39f`. Times are median milliseconds. The paused row excludes one second of typing time.

| Operation           | Snowdrop | Parent | Candidate |
| ------------------- | -------: | -----: | --------: |
| Key echo            |     8.10 |   8.31 |      8.32 |
| First range, 1,000  |   338.20 | 343.59 |    326.70 |
| First range, paused |    99.97 | 101.65 |     66.72 |
| Repeat range, 1,000 |    32.21 |  32.92 |     14.43 |
| Changed arithmetic  |    23.65 |  23.74 |     11.42 |
| Repeat arithmetic   |     0.11 |   0.10 |      0.10 |
| Changed println     |    23.95 |  24.21 |     11.57 |

The session keeps the name, global and constructor indexes until declarations or imports change. Checking changed arithmetic dropped from 348 million to 56 million instructions. Elaboration now dominates at 222 million. The extra setup raised startup instructions by 2%.

The evaluator keeps recent bindings in a short persistent chain. Rendering the repeated range dropped from 546 million to 224 million instructions while still executing the selected Show implementation. Across the entire scripted session the probe counted 32.15 million cells, down from 41.29 million, with zero leaks on both builds.
