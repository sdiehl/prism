# Affected tests in shadow mode

From a prepared `compiler/` checkout with the vendored packages and generated `src/Stage0.pr`, pass an installed driver, a new report file and every changed module relative to this directory.

```sh
python3 scripts/shadow_tests.py target/standalone/bin/prism target/shadow.json src/Driver/Request.pr
```

The selector estimates the impact of edits to existing modules using the transitive source import graph. It includes all matching roots when names overlap. Pass non-module changes too. Unknown paths, missing imports and unrecognised import declarations request the whole suite. The scan is deliberately advisory. It cannot prove coverage of dynamically read data, generated inputs or a newly introduced name that changes resolution.

Every declared test still runs with the same partitions and stress limits as the unsharded successor suite. The report names failures outside the prediction. Any failure exits nonzero. An incomplete stream or compilation failure invalidates the trial. A negative control in `tests/shadow.py` withholds an edit and checks that the missed failure is reported.

Execution estimates use elapsed time between each pair of line-buffered test events, including process startup. Planning is timed separately. The rest of the full run includes discovery, compilation, linking and teardown. No compilation savings are assumed. Shared batches may still need all the same code. These estimates are not a measured speedup or permission to skip tests.

## Reuse executables, run every case

With a development compiler, opt in using a private cache directory. Repeat the command after an edit. Use the same command with `--no-compiler-cache` for a clean comparison.

```sh
prism test --reuse-tests target/test-executables --batch-size 12
just warm-test target/standalone/bin/prism
```

The first command uses normal discovery. The recipe uses the same groups and stress limits as the unsharded compiler suite. Each test still runs in a fresh child with its usual deadline, arguments and output checks. The cache stores no verdicts. A changed runtime input can fail an unchanged executable.

The key covers the worker request, ordered test names, current directory, host compiler and frontend, C driver and triple, runtime archives, optimization and step limit. Package roots are resolved again. The receipt records the prelude, every resolved source and earlier import locations. Missing or changed inputs, partial writes and damaged binaries cause a miss. The driver copies verified bytes into its private working directory before execution.

Use a trusted local cache on a stable host. Never share executable caches with untrusted writers. Clear it when replacing an SDK, system linker, C driver dependencies or wrapper configuration in place. Keep the source and tools stable during compilation. Remove the cache directory when finished. CI correctness gates keep using clean builds.

## Compare grouping policies

From `compiler/` on macOS, use a fresh output directory.

```sh
echo '[[0,0,1]]' > target/proposals.json
just group-search target/standalone/bin/prism target/proposals.json target/group-trial
```

Each proposal assigns a batch number to the direct consumer, the indirect consumer and the coordinated edit. Number batches from zero in first-use order. The example groups both consumers together and leaves the independent pair alone. The runner compares up to five proposals against the same number of partitions in lexical order. It alternates which arm goes first and checks the observed output and cache decision at every step, including a revert. Every proposal gets a fresh home, work directory and cache.

The only proposal input is a partition. The evaluator controls the commands, workload and expected results. It denies network access and restricts writes to the temporary workspace. It uses the candidate lock, a 30-minute allowance per arm and a sampled 8 GiB process-group RSS limit. Sampling may miss short peaks. A failed observation excludes that proposal. The report retains the proposals, pins, raw logs, time, peak memory and ranking. Promotion and independent review remain separate. This is a training exercise, not a transfer measurement.

On macOS arm64, two clean runs of the eight RequestLaws tests took 2.57 and 2.38 seconds. Populating the cache took 2.70 seconds. Hits took 1.24 and 1.15 seconds with identical output. This measures one module only.

In a one-proposal trial the single batch took 3.28 seconds across five edit states. Splitting out the independent pair took 4.32 seconds. Both ran all 15 cases correctly. The split needed five links against four for the single batch, despite more cache hits. Keep the existing grouping.
