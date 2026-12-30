# Measuring an edit

A fast check can still lead to a full rebuild. Run the same four steps with a published compiler, a clean candidate and a candidate with a persistent check cache. Build a fresh executable on every step, then run it.

| Step                   | Leaf | Compiler with `--version` | Main with `--primitives` |
| ---------------------- | ---- | ------------------------- | ------------------------ |
| Initial                | 42   | prism 0.40.0              | name rows                |
| Repeat without writing | 42   | prism 0.40.0              | name rows                |
| Change a private body  | 43   | edited 0.40.0             | entry rows               |
| Revert                 | 42   | prism 0.40.0              | name rows                |

The two-module example edits a private helper in the imported file. The other two edit real compiler entry points from a fixed source tree. The frontend oracle checks the entire packet, including all unchanged primitive signatures. All three tools can agree on a wrong answer and still fail the run.

## Freeze the inputs

Start at the repository root with the verified Snowdrop executable and a separately built single-file candidate. Keep the evaluator, workload, tools and output outside the candidate checkout. On macOS arm64 the [release archive](https://github.com/sdiehl/prism/releases/download/v0.40.0/prism-0.40.0-aarch64-apple-darwin.tar.gz) has SHA-256 `43fca4afea95123a0dad7821a09343870c9a77e36652b1693ea1bde4a722e9d3`. The command below checks the extracted executable. On another host substitute the executable digest from your verified installation.

```sh
work=$(mktemp -d)
git archive 2f1bc4bcca0e3cd86ebfdf57d262901d02fe6f06 compiler | tar -x -C "$work"
cp compiler/benches/{edit_loop.py,edit_profile.py,frontend_passes.py,frontend_probe.c} "$work/compiler/benches/"
cp compiler/scripts/single_binary.py "$work/compiler/scripts/"
cp target/snowdrop/bin/prism "$work/release"
cp target/standalone/bin/prism "$work/candidate"
cd "$work"
python3 compiler/scripts/successor.py stamp compiler/src/Stage0.pr
pin=6592004ec02f15b177976df7d54f21d4b669b79bb96cfe093524a35314d36309
python3 compiler/benches/edit_loop.py release candidate compiler small \
  --baseline-sha256 "$pin" --cases leaf
```

To measure checked imports, add `--reuse-core` and pick a fresh output directory. The warm candidate and optional probe each get a private import cache. The runner counts cache files, bytes, hits, misses and bypasses, requires a hit on the unchanged repeat and compares the warm executable byte for byte with the clean candidate after each step. The build measurement includes reading, validating and updating the cache.

To measure optimized and owned functions, add `--reuse-groups` with or without `--reuse-core`. Each warm run records the group count, optimization hits, ownership hits and cache bytes in `groups`. The unchanged repeat must reuse ownership work. Each executable must match the clean candidate byte for byte. Add `--backend native` to use native code generation for all three roles. LLVM is the default.

Use this same frozen runner for subsequent candidates. Review any changes to the evaluator separately. For a full measurement, build a fourth compiler with timings enabled from the frozen sources. This probe describes that source revision. It never replaces a timed compiler.

```sh
python3 compiler/benches/edit_profile.py release probe
python3 compiler/benches/edit_loop.py release candidate compiler full \
  --baseline-sha256 "$pin" --profile probe/observed/prism
```

Use a fresh output directory. The default runs one sequence at a time. Use `--jobs` for concurrent correctness checks. Repeat serially on a quiet host before comparing elapsed times. The full run builds the compiler entry points many times. Use `--cases driver` or `--cases frontend` for one of them.

## Read the results

- `pins.json` records SHA-256 digests, host, target and build flags. The runner checks for drift before writing its final verdicts.
- `edits.jsonl` has one row per case and edit. Each sample records preparation separately from the edit through the test verdict. Look under `CASE/ROLE/EDIT/` for the executable, result, exact arguments, stdout, stderr and raw timing logs. Every clean sample gets a fresh project, home, temporary directory and check cache. Only the warm and probe sequences keep their own workspaces across edits.
- Both clean roles use `check --no-cache`. Snowdrop has no build artifact cache. If one is added, keep it disabled on these roles. The warm role must hit on repeat and report an unchanged interface for both Leaf edits.
- Stage times are seconds. RSS and file sizes are bytes. Darwin reports retired instructions for the direct child only. Missing counters are null. Clang's CSV separates code generation and linking in microseconds. Both are included in the build time.
- Probe intervals charge work to the last phase entered. Parsing includes loading imports and desugaring. Checking includes inference. The link interval includes feeding LLVM IR to Clang and waiting for it. Allocation counts are cumulative cell bytes requested during each phase. The probe reports process disk bytes where available. Cached reads can count as zero. The probe is a separate run, so keep its times out of speed ratios.

## Reading the phase profile

On macOS, `profile.build.instructions` gives retired instructions per compiler phase. It is null if the counter is unavailable. Compare the sum with the direct process count from the same probe run. Clang and the system linker run separately. Their work appears in the elapsed time and Clang report.

For a warm edit, the checking phases start with `library` for prelude and library preparation, then `environment` for project headers and shared indexes. The `resolution` interval covers planning project files. The `reachability` interval covers project roots and library planning. The `graph_key` interval measures hashing resolved references and looking up the saved plan. The `graph_walk` interval covers computing reachable names on a miss. A warm build can still include a graph walk for a separate configuration request. The `slice` interval starts when the compiler filters library declarations. The `world` interval covers the IO wrapper decision and the `prelude` interval starts when the compiler selects prelude inputs. The `dependencies` interval includes the dependency graph. The `check` interval covers solving declaration groups. The `audit` interval covers method checks and the prelude audit.

To find where Core time goes, compare these intervals on the original and edited builds.

| Interval                               | Work                                                                                        |
| -------------------------------------- | ------------------------------------------------------------------------------------------- |
| `prepare_core`, `elaborate`            | Prepare inputs and widen effects across method implementations.                             |
| `layouts`                              | Select data types and build constructor layouts.                                            |
| `rules`, `providers`, `declared_rules` | Prepare class rules, method implementations and derived instances.                          |
| `hir`, `headers`, `core_setup`         | Build typed inputs, function headers and indexes for body generation.                       |
| `bodies`, `templates`                  | Materialize functions or decode and rebase saved Core.                                      |
| `core_link`                            | Follow method calls, add helpers and resolve visitors.                                      |
| `verify`                               | Check linked Core before optimization. Later checks stay with the pass that requested them. |

The probe switches intervals at function entry. For example, a helper header can interrupt body work and a new body can interrupt linking. A small amount of work between calls lands in the preceding interval. A compiler without template support reports zero for `templates`.

Then look at `optimize`, `lower`, `lift`, `ownership`, `emit` and `render`. The last two measure LLVM IR generation and printing. The `cache_read` interval starts at candidate lookup and ends when inference starts. The `cache_finish` interval starts at the first import outcome after rendering and includes publication and handing the result to the driver. Both stay zero on the frozen compiler without checked imports.

Use the same probe scripts in the candidate and evaluator. Build the probe from the candidate checkout to measure current code. Run the evaluator against the frozen workload. Keep the probe's cache separate because the cache key includes the compiler binary.

## Finding expensive checks

Build the probe with `--groups` from the candidate sources. Run the frozen evaluator with `--reuse-core --profile PATH`, where `PATH` points to that probe. The probe reads the layout of `List((Decl, Bool))` at the entry to `Infer.Project.check_group`. Check the probe against a small example if the compiler changes that representation.

Look in `profile.build.groups` in the probe's `result.json`. Start with `bypass.largest`. Each row names the first declaration in a dependency group. Mutually recursive functions share a row. The runner lists the ten most expensive groups for each cache decision. The `coverage` bucket counts groups that still needed inference. The `hit` bucket counts groups that skipped it. For declaration counts, `reuse_kind` splits hits into `core` for scalar recipes, `body` for elaborated templates, `inference` and `coverage`. The `other` bucket includes the entry point and library checks without an import decision. On macOS the probe ranks groups by retired instructions. When counts are unavailable it ranks by allocated bytes.

A group runs until the next one starts or the method checks begin. Older compilers without a separate audit boundary charge the last group through the start of project emission. This includes resumed work and any intervening bookkeeping. The raw intervals are in `build.err`. Compare speed using the uninstrumented runs.
