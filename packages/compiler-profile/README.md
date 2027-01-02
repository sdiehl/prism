# compiler-profile

Rank compiler counters, measure allocation growth and shrink a workload while preserving its cost regression.

```sh
prism build src/Main.pr -o profile
./profile rank sites.json rc_guards_by_owner
./profile growth ./loop 1 100 200 400 800
./profile reduce-bytes ./recursive ./loop 1 1000 1048576
```

| Command                                             | Result                                                             |
| --------------------------------------------------- | ------------------------------------------------------------------ |
| `rank FILE METRIC`                                  | sort a named map of nonnegative integers                           |
| `growth BINARY EXPECTED SIZE...`                    | fit flat, linear or quadratic cost to at least four doubling sizes |
| `reduce-bytes BINARY BASELINE EXPECTED SIZE EXCESS` | find a smaller input that still costs at least `EXCESS` more bytes |

`growth` and `reduce-bytes` pass each size on stdin. The programs must print the expected line, exit successfully and leak nothing. Use trusted executables only. A growth fit describes the sampled sizes, and other series return unknown.

Metrics such as `fresh_by_owner` and `rc_guards_by_owner` come from [bootstrap_sites.py](../../compiler/benches/bootstrap_sites.py). For other inputs, pass a `Test.Reduce` strategy and a measurement oracle to `Test.Performance.reduce_regression`.

<a id="investigate-an-allocation"></a>

## Investigate an allocation

[Hotspots.pr](src/Hotspots.pr) ranks fresh product allocations by their 64-bit runtime charge and explains why each one missed reuse.

```sh
prism build src/Hotspots.pr -o hotspots
./hotspots why.json body.json profile.json
```

| Input          | Source                                                                                                             |
| -------------- | ------------------------------------------------------------------------------------------------------------------ |
| `why.json`     | `prism why-alloc FUNCTION FILE -O0 --json`, with `--profile profile.json` for counts                               |
| `body.json`    | [why_alloc.py](../../compiler/benches/why_alloc.py) with `--installed PRISM --backend prism --ownership body.json` |
| `profile.json` | the `-o` output of the same run, optional                                                                          |

Use the same Prism image throughout. Without a profile, unmeasured sites have null cost. A successful reuse has zero fresh bytes. The bytes exclude other functions, separately allocated payloads and allocator overhead. [Emitter.pr](examples/Emitter.pr) shows insufficient capacity, a live parent, a failed uniqueness check and a successful reuse.

## Replay one decision

From the repository root, use a split image and a fresh output directory.

```sh
just graph-decision target/standalone target/witness
target/standalone/bin/prism build packages/compiler-profile/src/Decision.pr -o target/decision
read -r root projection digest < target/witness/pins
target/decision replay "$root" "$projection" "$digest" target/witness/trace.json
```

The check measures the LLVM emitter and a synthetic program. It removes each checkout before replay and exports only the synthetic trace. Private recordings contain full source, normalized Core, solver queries and machine details.

`Compiler.Decision.replay` rechecks the recorded graph, allocation explanation, ownership tree and measurements in order. It recomputes liveness and compares the result with the saved decision. It never launches the compiler or reruns the benchmark. Preserve the exact trace bytes and keep the pins separately.

To compare two recordings, run `target/decision branch` with the four replay arguments for each recording, original first. The query accepts a single changed function body with stable dependencies and matching toolchain and workload. It identifies the first affected request and the edited file, then checks reverse reachability against changed linked addresses. `same_output` compares the observed output of the successful workloads independently.

`just graph-decision` checks a behavior-preserving edit and a behavior-changing edit. The query is pure on every host. On macOS the test also restricts the replay process with `sandbox-exec`.

## Check

```sh
prism test . --fail-if-no-tests
```
