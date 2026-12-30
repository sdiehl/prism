# compiler-liveness

Compute live values before and after each operation using [compiler-dataflow](../compiler-dataflow/README.md). Supply resolved value IDs and every possible successor. Reads precede writes. Split blocks at uses of interest and put edge-specific uses on their own blocks.

```prism
import Compiler.Liveness (Block, analyze, aliases, usage)

fn example() =
  let store = Block { id = 0, next = [1], reads = [5], writes = [6] }
  let exit = Block { id = 1, next = [], reads = [7], writes = [] }
  let live = analyze([store, exit], 16)?
  usage(live, aliases([(5, 7)]), 0, 5)
```

The result is `Ok(AliasLive(7))`. Value 5 has its final read at the store, but alias 7 is needed on exit. Alias pairs form conservative connected components. A `LastUse` result describes the supplied graph only. Include captures, exits and resumption edges and prove ownership separately before allowing destructive updates.

Run `prism test packages/compiler-liveness/tests/Laws.pr` from the repository root.

`Compiler.Ownership.ownership` builds the graph from the [observer's checked ownership projection](../compiler-profile/README.md#investigate-an-allocation). It resolves local names to distinct identities, connects direct aliases and excludes reference-count bookkeeping from source uses. Query `at_site` with a reported allocation path to find a later read of the matched parent. The witness names the local and the action that reads it. Heap aliases can still prevent reuse when no later local read exists.
