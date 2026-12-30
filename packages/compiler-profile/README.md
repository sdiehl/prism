# compiler-profile

Rank compiler counters, measure allocation growth and shrink a workload while preserving its answer and cost regression. From the repository root with a Snowdrop installation:

```sh
export PRISM_LIB="$PWD/lib"
prism test packages/compiler-profile/tests/Laws.pr
prism build packages/compiler-profile/src/Main.pr -o target/profile
target/profile rank sites.json rc_guards_by_owner
target/profile growth ./loop 1 100 200 400 800
target/profile reduce-bytes ./recursive ./loop 1 1000 1048576
```

- `rank` sorts a named map of nonnegative integers. Use `fresh_by_owner` or `rc_guards_by_owner` from `compiler/benches/bootstrap_sites.py`, or `instructions` or `allocated_bytes` from `edit_loop.phases`. Guard visits include checks on immediate values.
- `growth` feeds each size to the executable on stdin. `Test.Complexity` fits flat, linear or quadratic costs to at least four doubling sizes. Other series return unknown. The fit describes those samples only.
- `reduce-bytes` starts at the given size and looks for smaller inputs with at least the given excess over the baseline. It replays the reduction path and reports blocked probes. Both programs must print the expected line, exit successfully and report complete runtime counters with no leaks. Use trusted executables only.

For other inputs supply a `Test.Reduce` strategy and a measurement oracle to `Test.Performance.reduce_regression`. Return an error for any change in observable behavior. For noisy measurements collect repeated paired samples. The median gap must meet both absolute and relative floors and exceed the sum of the median absolute deviations.

Run the buffer experiment with an installed image. Add `--full` for the store-copy probe and additional controls. The probe relinks a separate copy of the LLVM output. Use `--require-linear` on a development compiler to check allocation ceilings. When the default loop meets the budget, reduction compares the general loop with default recursion. The report identifies both routes.

```sh
python3 compiler/benches/buffer_growth.py target/snowdrop/bin/prism --full
```

## Investigate an allocation

Build the client from the repository root with a development compiler. The observer records a checked ownership body alongside the measured profile. Run it only on trusted programs.

```sh
driver=/path/to/image/bin/prism
src=packages/compiler-profile/examples/Emitter.pr
"$driver" build packages/compiler-profile/src/Hotspots.pr -o target/hotspots
python3 compiler/benches/why_alloc.py emit "$src" --installed "$driver" --backend prism \
  --ownership target/body.json --runs 1 -o target/profile.json
"$driver" why-alloc emit "$src" -O0 --profile target/profile.json --json >target/why.json
target/hotspots target/why.json target/body.json target/profile.json
```

For static evidence omit both `--profile target/profile.json` and the final argument to `hotspots`. An unmeasured site has null cost. A successful reuse has zero fresh bytes. The client checks the report, ownership subject and build inputs before ranking fresh product allocations by their 64-bit runtime charge. These bytes exclude other functions, payloads allocated separately and allocator overhead.

Run `python3 compiler/benches/check_hotspots.py "$driver"` to compare the client with `why-alloc` on the example and on two string literals emitted by `Backend.Emit.string_data`. The example distinguishes insufficient capacity, a live parent, a failed runtime uniqueness check and successful reuse.
