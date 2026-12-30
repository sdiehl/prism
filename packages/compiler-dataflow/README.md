# compiler-dataflow

Solve forward or backward analyses over a finite control-flow graph with `Data.Dataflow`. Use stable block IDs, include all exits and give every block one initial fact. A seed is a lower bound on the output for forward analysis and the input for backward analysis.

```prism
import Compiler.Dataflow (solve, Forward)
import Data.Map (map_from_list)

fn reachable() =
  let edges = [(0, [1]), (1, [1, 2]), (2, [])]
  let seed = map_from_list([(0, true), (1, false), (2, false)])
  solve(Forward, 32, edges, seed, \(_, seen) -> seen)
```

The result contains the facts immediately before and after each block. Use a monotone transfer over a join semilattice. The visit budget includes revisits. Invalid graphs, transfer failure and budget exhaustion return an error without partial facts. Parallel edges are coalesced.

Run `prism test packages/compiler-dataflow/tests/Laws.pr` from the repository root.
