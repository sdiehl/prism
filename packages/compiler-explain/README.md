# compiler-explain

Inspect constructor reuse in verified, lowered Prism functions. From this directory, run the following with the development compiler.

```sh
prism why-alloc shrink examples/shrink.pr -O 0
prism why-alloc shrink examples/shrink.pr -O 0 --json --profile rust.json
prism why-slower shrink prism.json --against rust.json
```

The first command compiles the input without running it. Use `-O 0` to keep small functions visible. The source location names the declaration. Paths identify products within its final ownership tree. A reuse attempt can still allocate when the input is shared. A null observation means there was no measurement or the site never executed.

## Capture profiles

With sibling checkouts of `prism` and `prism-in-prism`, run these commands from `prism-in-prism`. The benchmark **executes the program** repeatedly with empty stdin. Use a trusted, deterministic, single-threaded workload.

```sh
export PRISM="$PWD/../prism/target/release/prism"
src=../prism/packages/compiler-explain/examples/shrink.pr
python3 benches/why_alloc.py shrink "$src" --backend rust -o rust.json
python3 benches/why_alloc.py shrink "$src" --backend prism -o prism.json
"$PRISM" why-alloc shrink "$src" -O 0 --profile rust.json
"$PRISM" why-slower shrink prism.json --against rust.json --json
python3 benches/test_why_alloc.py
```

Both runs use the self-hosted LLVM emitter. The backend flag chooses the ownership pass. Each command prints sites ranked by measured fresh cells and writes the full profile, including unattributed runtime totals. The CLI joins reference profiles to a hash of the lowered unit and body.

Timings cover the whole uninstrumented process with runtime statistics enabled. The instrumented run must agree on output and leak no cells. The comparison checks arguments, output, target, toolchain flags and runtime. A unique branch and layout on identical post-effect input is a candidate when structural paths differ. Ambiguous sites remain unmatched. The first difference follows tree order. Confirm causality with a controlled rerun.

## Library

`Compiler.Explain.query` consumes a reference `dump lowered-json` capture. `explain` accepts a projected body, `with_profile` joins observations and `rank_misses` orders executed sites by fresh cells. `Compiler.Compare.compare_runs` takes a function name and two profile strings. Both modules expose text and versioned JSON renderers. Profiles are local measurements, with no authentication or cross-rewrite source history.

## Replay a compiler rebuild

From prism-in-prism, run `just rebuild-evidence BASELINE IMAGE OUT` on a trusted, flattened native bootstrap and an installed candidate. It compares the two frontends on the same input, emits raw Core, checks the instrumented LLVM against the build and saves all four query reports. To replay the finding from this package, run

```sh
prism examples/Rebuild.pr -o reader
./reader OUT/{alloc,effect,rebuild,slower,baseline,current}.json
```

The reader checks the evidence digests and reproduces the comparison. Site counts cover the named function. Whole-run counts include specialized workers.
