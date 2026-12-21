# Bootstrap comparison from source

Run both release binaries against the same checkout. Save the original v0.32.0 executable before rebuilding the candidate.

```sh
just bootstrap-e2e --cli target/v33/base --out target/before.json
just bootstrap-e2e --reference target/before.json --profile --out target/after.json
```

The harness times `bootstrap check --native --json` through process exit. It runs Arena and Json together with a library root, the other 93 modules in a second invocation, and the three checker sources as a separate workload. Each of five repetitions starts each workload with an empty compiler store, then repeats it immediately with the same store. OS file caches remain live. Wall times sum invocations. Peak RSS takes the largest `wait4` high-water mark in the workload. It does not sum concurrent processes.

The JSON records binary and source SHA-256 hashes, individual samples and medians. Each run checks report order, complete coverage, agreement and the exact stdout digest of each batch. Verification in the Python harness and the extra standalone validation in `bootstrap_coverage.py` are outside the timer.

## Results

Apple M5, macOS 26.3.1, Rust 1.100.0, Homebrew clang 22.1.8, release profile. The baseline and inputs come from v0.32.0 (`0e25f9a0`). Other builds shared the machine during some samples. Treat the ratios as indicative, especially for warm runs.

| Workload | Store | v0.32 wall | New wall | Speedup | v0.32 RSS |  New RSS |
| -------- | ----- | ---------: | -------: | ------: | --------: | -------: |
| Library  | cold  |    75.07 s |  35.61 s |   2.11× |  2168 MiB | 1332 MiB |
| Library  | warm  |    19.07 s |  13.12 s |   1.45× |  2386 MiB | 1333 MiB |
| Checker  | cold  |    42.15 s |  16.56 s |   2.54× |  1005 MiB |  918 MiB |
| Checker  | warm  |     3.56 s |   2.85 s |   1.25× |   788 MiB |  772 MiB |

All 98 reports matched byte for byte across all repetitions and the timing probe.

The private worker now builds as one native unit and reuses the executable cache. Ordinary application builds retain their backend settings. One Rust check supplies both the reference verdict and the declaration and resolved syntax packets. Independent dump commands remain available for byte comparisons.

## Phase attribution

Rust loads sources, lexes, lays out, parses, resolves, desugars and typechecks. It selects dependency declarations and primitive signatures, encodes packets, collects reference evidence, builds and launches the native checker, parses its replies, compares evidence and renders JSON. Prism reads and decodes packets, prepares dependencies, infers types and effects, collects evidence and writes the response protocol.

| Stage                                         |     Library |    Checker |
| --------------------------------------------- | ----------: | ---------: |
| Rust source load                              |      7.8 ms |     0.8 ms |
| Rust parse                                    |    294.3 ms |    28.2 ms |
| Rust resolve                                  |    517.0 ms |    56.6 ms |
| Rust desugar                                  |    227.4 ms |    33.2 ms |
| Rust typecheck                                |  2,089.7 ms |   249.3 ms |
| Rust reference evidence                       |  1,013.4 ms |   213.3 ms |
| Rust surface packet                           |    152.1 ms |    50.0 ms |
| Rust support packet encoding                  |    368.7 ms |    70.1 ms |
| Rust declaration and resolved syntax encoding |    148.9 ms |    36.2 ms |
| Rust dependency selection                     |  1,171.1 ms |   167.2 ms |
| Other Rust target work (residual)             |  2,313.9 ms |   239.3 ms |
| Native worker build or cache lookup           | 14,443.6 ms |   227.7 ms |
| Rust packet write                             |    108.7 ms |    22.8 ms |
| Rust comparison                               |     29.2 ms |     8.2 ms |
| Rust render                                   |      8.3 ms |     2.1 ms |
| Prism decode                                  |  2,413.4 ms |   691.8 ms |
| Prism dependencies                            |  1,323.6 ms |   482.0 ms |
| Prism inference                               |    505.7 ms |   261.6 ms |
| Prism evidence                                |    232.9 ms |    32.3 ms |
| Prism protocol                                |    210.1 ms |    81.9 ms |
| Prism launch and exit                         |    226.2 ms |    27.5 ms |
| Packet bytes                                  |  99,143,289 | 19,994,266 |

The optional profile runs once separately with timers in a temporary Prism worker. It checks the same stdout hashes. The checker workload reuses the worker built for the library. Surface encoding includes its own parse. Launch and exit are the worker process duration less its internal timers, including any unmeasured startup and teardown. Packet bytes count UTF-8 payloads passed to the worker.

This measures comparison with a Rust reference. A full compiler rebuild through native linking and an incremental edit trace remain unmeasured.

## Compact worker packets

The same release build settings on Apple M5, now with 100 library modules and three checker sources. The driver writes compact JSON for worker inputs, including the nested syntax trees. Public dumps retain their original formatting.

| Workload | Packet bytes before → after | Decode before → after | Worker instructions before → after |
| -------- | --------------------------: | --------------------: | ---------------------------------: |
| Library  |    103,094,582 → 29,876,508 |  2,434.2 → 1,926.5 ms |                    82.48 → 72.83 B |
| Checker  |      20,941,398 → 5,709,698 |      537.3 → 423.0 ms |                    19.22 → 17.18 B |

One instrumented native worker read both sets of captured packets in alternating order. Times and retired instructions sum five-run medians per input. Decode includes file reads. Worker stdout matched byte for byte for all 103 inputs. Separate counter runs found zero leaked cells and unchanged allocation counts. Allocated cell bytes fell by 177 MB.

Five end-to-end runs per build matched all 103 reports byte for byte. Some baseline runs overlapped Rust compilation, so these wall times include machine load. Use the alternating measurements above to estimate the decoding improvement.

| Workload | Store | Wall before → after | Peak RSS before → after |
| -------- | ----- | ------------------: | ----------------------: |
| Library  | cold  |   27.02 s → 23.01 s |     1415 MiB → 1326 MiB |
| Library  | warm  |    16.63 s → 9.45 s |     1414 MiB → 1326 MiB |
| Checker  | cold  |   19.98 s → 16.60 s |       997 MiB → 961 MiB |
| Checker  | warm  |     2.77 s → 1.71 s |       905 MiB → 771 MiB |
