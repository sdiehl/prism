# egraph

A standalone Prism port of [tiny-egraph](https://github.com/sdiehl/tiny-egraph) at b4e2639. Run the arithmetic, Boolean, array and constant folding examples with Prism 0.44.

```sh
prism run examples/Main.pr
prism test tests
prism run tests/Campaign.pr
prism run tests/Operations.pr
```

Add an expression with `add_expr`, call `saturate` and pass the original root to `extract`. Check the stop reason before claiming saturation. The graph tracks parents and repairs only those affected by a merge. It compacts the hash-cons arena when retired keys outnumber live nodes. Symbols are untyped and the example laws assume total operations.

Keep each `ClassId` with the graph that issued it or a descendant. `check_invariants` inspects a snapshot before or after rebuilding. The operations campaign runs it after every step.

Use `run_adaptive` to defer expensive rules and retry them with more probes. The round budget still applies. Pass `\(_) -> false` to require saturation.

The arithmetic demo stops early. A binary tree that needs n distinct variables has at least 2n − 1 nodes. `GoalReached` means the demo found a tree of that size. Only `Saturated` means the rules reached a fixed point.

The campaign compares 512 expressions with exact polynomial arithmetic under both schedules and checks merge order. It shrinks disagreements and replays the reduced case. The tests include a deliberately bad rule.

The optional `oracle/check.sh ../../../tiny-egraph` compares 2,048 expressions with a local Rust checkout. Set `PRISM` to select a compiler.
