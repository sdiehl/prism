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

## Check

```sh
prism test . --fail-if-no-tests
```
