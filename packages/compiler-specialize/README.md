# compiler-specialize

Compile a fixed integer expression to a Prism function of one dynamic integer. The package includes a strict interpreter, a bounded partial evaluator and a separate trace checker. It has no dependency on compiler internals.

```sh
prism build examples/Guest.pr -o /tmp/guest
/tmp/guest scale run 6
/tmp/guest scale
```

The first invocation prints `30`. The second prints this function followed by the reduction trace as a comment.

```prism
pub fn residual(x : Int) : Int = (if x < 0 then 0 else (5 * x))
```

The guest interpreter dispatches on every arithmetic node. Specialization folds `2 + 3` and emits the comparison and multiplication directly. Try `repeat` for sharing, `dead` for a statically unreachable fault and `guard` for a division by zero that must still happen on negative inputs.

## Library

```prism
import Compiler.Specialize (Binary, Times, Slot, Input, Budget, specialize)
import Compiler.Specialize.Check (verify)

fn generate() =
  let program = Binary(Times, Slot(0), Input)
  let facts = [(0, 5)]
  let limits = Budget { steps = 100, bytes = 1024 }
  match specialize(program, facts, limits) of
    Err(reason) => Err(show(reason))
    Ok(artifact) => verify(program, facts, limits, artifact)
```

- `Input` remains dynamic. Each free `Slot` needs one fixed integer fact. `Bind` evaluates its right side in the outer scope, then shadows the slot. Only numeric values are substituted. Dynamic bindings stay strict and shared.
- Each fact and source node costs one step, including nodes in discarded arms. The byte limit covers the generated function. The specializer caps depth at 128 and static magnitudes below 2^512. Dynamic inputs remain arbitrary precision. On refusal, keep the original expression and use `Compiler.Specialize.Interpret.interpret(program, facts, x)`.
- The trace is a tree in source evaluation order. Replay checks the operands, arithmetic, selected branches and bindings, reconstructs the residual and compares its text and BLAKE3 digest. The input digest covers the source, ordered facts, budget and format version. Keep those inputs with the artifact.
- Replay shares the input validator, arithmetic primitives and printer. It checks this transformation only. Recheck generated source with `prism check` before building it. The printed trace is for inspection. Replay takes the typed artifact in memory.

## Tests

```sh
prism test tests/Laws.pr
python3 tests/projection.py "$(command -v prism)" --full
```

The full run checks both backends at O0, O1 and O2 under default and general handlers. Without `--full` it runs O2 with default handlers. Successful executions must report zero leaked cells. Fatal guest faults are checked for the expected error and exit status.

## Check a receipt in Lean

```sh
/tmp/guest signed certificate
(cd ../../models && lake build --wfail Spine)
python3 tests/certificates.py "$(command -v prism)"
```

The JSON packet contains the guest tree, ordered facts and artifact. The [Lean checker](../../models/README.md#specialization-certificates) proves agreement of accepted guest trees for all dynamic inputs. This is independent of the Prism trace checker. The `signed` case exercises substitution and truncating division and remainder. The `shadow` case reuses one slot in nested scopes.

## Measure break-even

```sh
python3 tests/benchmark.py "$(command -v prism)" /tmp/guest-costs.json
```

Run on an idle machine. Use `--case scale` for one fixture. The report keeps raw samples. Four LLVM O2 programs use the same batch loop and checksum. One selects the guest at runtime, one embeds its syntax directly for ordinary O2, one calls the checked residual, and one uses handwritten Prism. Each interpreter binds its inputs once outside the loop.

Each process warms up for 4,096 inputs. A monotonic clock brackets only the measured batch. Samples alternate order. An independent evaluator checks the totals and counts guest node visits, a semantic dispatch count rather than a hardware branch count. Separate runs subtract an empty batch to estimate allocations. Binary sizes include the driver and linked runtime. The incremental measurements repeat the build with Core reuse and then change the warmup count.

Break-even assumes an installed interpreter and generator. It charges the entire generator process including trace verification, a separate source check, and the full residual build. Divide the median up-front cost by the median paired saving per input and round up. The result is null if any pair loses or the median saving is at most three median absolute deviations. The optional Lean gate is offline and excluded from these timings. The driver and result handling cost remains visible in the handwritten control.

## Recursive sums of products

[Compiler.Specialize.Spine](src/Compiler/Specialize/Spine.pr) defines one first-order function on a recursive algebraic datatype. Each variant holds integer fields and one tail. The empty case and ordered constructor arms form an exhaustive match. `Input` is the accumulator. `Slot(0)` through `Slot(n - 1)` bind the arm's payload. Fixed configuration must use distinct slots.

```prism
let add = Recur(1, Binary(Plus, Input, Slot(0)))
let stop = Finish(0, Input)
let sum_until_stop = Function(Input, [add, stop])
```

Here tag 0 adds its field and calls the function on the tail. Tag 1 returns immediately. A `Request` supplies the function, facts, a known prefix of tagged payloads, an unfolding limit and a shared budget. `execute` interprets the original. `specialize_spine` emits a typed Prism datatype and a recursive function. `verify_spine` reconstructs the module from the request and checked arm proofs.

```sh
prism build examples/Spines.pr -o /tmp/spines
/tmp/spines 1
/tmp/spines allocation
python3 tests/spines.py "$(command -v prism)" --full
```

With a prefix of add 5 and multiply by 3, unfolding once emits a step for the addition and keeps the multiplication on the dynamic tail. A step limit stops optional unfolding. Exhausting the mandatory budget refuses the module. The dynamic traversal has no artificial depth limit. The guest supports up to 64 arms, 32 integer fields per arm and 64 known prefix nodes. Recursion is structural on a single tail. Unfolding stops before an effectful arm.

## Fixed configuration handlers

[Handlers.pr](examples/Handlers.pr) runs the same traversal with a private map and an outer handler. `LookupKey` uses the answer as the next accumulator. `WriteValue` prints its payload and continues with that value.

```sh
prism build examples/Handlers.pr -o /tmp/handlers
/tmp/handlers fixed
/tmp/handlers live
/tmp/handlers live run 8
```

`specialize_with` accepts up to 64 distinct integer keys. The example pins key 5 to 42 and key 9 to a known miss. A missing answer returns `None` only when reached. Other keys reach the caller through `read_key`. Dynamic keys still consult the private map first. With every lookup resolved, the generated function needs no `Config` capability. No output or external request runs during specialization.

`verify_with` checks the original request, ordered bindings and emitted module. Changing even an unused binding invalidates the receipt. The [execution tests](tests/spines.py) compare the interpreter and generated programs against independent expected traces, including repeated requests and failures after output.

A private read can disappear only after replay of the original key expression, its bindings and its budget yields the exact key. For example, `if 0 < 1 then 5 else 1 / 0` can use the private answer for 5. A dynamic test keeps the lookup live. An unused strict binding that divides by zero must still fault. The [Lean proof](../../models/Spine.lean) uses the finite guest syntax for termination and checks that evaluation produces a value on every input.

Use `specialize_under` and `verify_under` with an explicit stack of handler frames. They accept an empty stack or one `ImmutableReads(keys)` frame. A cleanup frame, a second handler, mutable state or multishot resumption refuses specialization. Keep running the original program on refusal. The stack describes the guest observation boundary supplied by the caller. This API does not infer it from arbitrary Prism source.

## Recorded read prefixes

[Compiler.Specialize.Replay](src/Compiler/Specialize/Replay.pr) specializes a recording of up to 64 `Config.read_key` calls into a cursor-indexed handler. Each `Read(key, answer)` stores a single response. Repeated keys can return different answers. Console output stays live. Private map hits bypass the recording.

```sh
prism build examples/Recorded.pr -o /tmp/recorded
/tmp/recorded open             # print the generated module
/tmp/recorded open 8 8 6 1     # print 12, 34, 56, then ask the caller for key 1
/tmp/recorded closed 8 8 6 1   # stop at exhausted 3 1
/tmp/recorded open 8 6         # stop at mismatch 1 8 6
```

The [example](examples/Recorded.pr) interprets the original when supplied with inputs. In the emitted module call `replay(xs, x)`. Each invocation starts at zero. A matching read advances once, even if the answer is a miss. A mismatched key stops before consuming that frame. An early return leaves unused frames untouched. Each result includes the number consumed.

Choose `Closed` for strict replay or `Forward` to call `read_live` after the last frame. Neither policy forwards mismatches. The ordered recording and policy are inputs to `verify_recorded`. The handler is limited to this guest operation and does not read host replay files.

## Replay a compiler allocation profile

Run the [compiler allocation analysis](examples/Allocation.pr) on a report from `compiler/benches/bootstrap_sites.py`.

```sh
python3 tests/workload.py "$(command -v prism)" /path/to/report.json
```

The runner also accepts ordered site metadata and the matching raw probe TSV as two arguments. Never pair a sorted summary with raw counts. It validates every site against `Compiler.Profile.product_bytes`, the guest interpreter and an independent calculation before measuring full traversals. It checks the total and leak balance too. Direct site charges exclude separate runtime allocations. The timings exclude loading and construction of the respective input representations.

The static 64-bit layout yields a 24-byte header. The residual still subtracts observed reuse hits from calls. Lean checks the integer calculations and recursive traversal for arbitrary payloads. The translation to Prism constructors, printer and native runtime rely on independent execution tests.

## Reuse a checked analysis across builds

[Blocks](src/Compiler/Specialize/Blocks.pr) finds the largest direct allocation charge in one LLVM basic block. Each block supplies the count and payload words of ordinary sites and of reuse attempts. A three-word header and eight-byte words give 24 bytes per header. The fixed policy counts every reuse attempt as fresh (`fresh`) or successful (`reuse`). Both cases are static estimates. Neither includes loop iterations, callees or runtime allocations.

```sh
python3 tests/block_checks.py "$(command -v prism)"
```

The check compiles a small tree program, introduces a branch allocating seven constructors, then reverts it. It compares the original analysis, the generated traversal and an independent sum over individual LLVM sites. One residual must handle all three builds.

[Projection](src/Compiler/Specialize/Projection.pr) separates two BLAKE3 addresses. `input_key` identifies the definition, fixed facts, prefix, limits, target, library, toolchain and specializer. `content_key` identifies the exact serialized request, code and proofs. The replay keys a process-local answer by the verified content address and the SHA-256 of the exact block rows. Equal rows can share the peak charge across different LLVM modules. Each module still gets its own site counts, owner and independent charge check. A changed assumption invalidates the residual itself. A hit records a null traversal time and is excluded from traversal medians.

The local store saves canonical JSON under `objects/<content_key>` and a pointer under `inputs/<input_key>`. On a hit, `restore` checks the requested world and original request and replays the derivation. Only checked source goes to the ordinary compiler. Executables stay in a private directory for one run. These checks assume trusted local tools and input roots.

`examples/Blocks.pr` accepts header words, word bytes, policy, target triple and three build digests. Supply those from the replay report to inspect a stored object. The following prints the multiplication that produced 24 and the comparison that removed the policy branch.

```sh
prism build examples/Blocks.pr -o /tmp/blocks
python3 - "$report" "$store" <<'PY'
import json, pathlib, subprocess, sys
report = json.load(open(sys.argv[1]))
key = report["rows"][0]["modes"]["specialized"]["artifact"]["content"]
packet = pathlib.Path(sys.argv[2]) / "objects" / key
subprocess.run(["/tmp/blocks", *map(str, report["layout"]), *report["world"],
                "why", key, packet], check=True)
PY
```

Use `restore` in place of `why` to print the verified residual. Each decision includes the operand proofs. Slots 4, 5 and 6 supply header words, word width and the reuse policy. The first four slots stay dynamic.

## Check edits to the specializer

From the repository root, run `python3 packages/compiler-specialize/tests/watch_search.py "$DRIVER" "$REFERENCE" report.json`. Supply a watch-enabled Prism executable and an independent released compiler. The search edits a temporary copy of `fits`, compares watch and ordinary checks, then uses the reference compiler to build probes for each well-typed candidate. The report records source digests, rejected controls and timings.

To replay a saved search, keep the exact winning module as `Winner.pr` beside the report. Run `python3 packages/compiler-specialize/tests/replay_guard.py "$REFERENCE" report.json` with the original reference executable and the pinned Lean toolchain. This checks candidate digests, calls each guard directly through native code and rechecks the mathematical bound in Lean.
