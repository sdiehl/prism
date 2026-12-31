# compiler-lean

Extract a Prism function and the definitions it calls into Lean.

```sh
prism extract lean examples/Lists.pr recombine --out Lists.lean
prism extract lean examples/Schedule.pr checksum,latest,occupied --contracts --out Schedule.lean
```

Keep proofs in a separate file. [Laws.lean](tests/Laws.lean) proves that appending `take` and `drop` gives back the list. [MapLaws.lean](tests/MapLaws.lean) relates map insertion to recursive insertion, assuming the comparator follows integer order. It doesn't establish balance or cached heights.

## Supported programs

The extractor accepts first-order functions, structural recursion, datatypes, pure comparators and some state and failure handlers. Integers are mathematical. An unsupported dependency stops extraction. Use `--json` for the input digests and generated source. Extraction alone doesn't run Lean.

## State and failure

In [Handlers.pr](examples/Handlers.pr), `scoped_write(0, 1)` returns `(1, 0)`. The read sees the new value and the caller gets the old one back. [HandlerLaws.lean](tests/HandlerLaws.lean) proves the resumption order.

## Contracts as Lean goals

`--contracts` turns each `requires` into a hypothesis and each `ensures` into a goal. See [ScheduleLaws.lean](tests/ScheduleLaws.lean). Call-site obligations and termination measures stay in Prism.

## Differential checks

With `jq` and the [pinned Lean toolchain](../../models/lean-toolchain), run `bash tests/check.sh /path/to/prism --installed`. This checks the proofs and compares generated Lean with compiled Prism on sample inputs. Add `--handlers-only` to run just the handler checks.
