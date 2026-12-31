# compiler-specialize

Fix part of a guest program and generate Prism code for the remaining input. A separate checker verifies the reduction.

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

[Guest.pr](examples/Guest.pr) specializes a small expression language. Try the scale example to print the generated function and its trace, then run the original on 6. It prints `30`.

```sh
prism build examples/Guest.pr -o guest
./guest scale
./guest scale run 6
```

## More examples

- [Spine](src/Compiler/Specialize/Spine.pr) unfolds a known list prefix.
- [Recorded](examples/Recorded.pr) answers reads in order. A mismatched key stops before consuming the next answer.
- [Blocks](examples/Blocks.pr) specializes an allocation analysis for LLVM. Restoring a saved result rechecks the derivation.

## Self-application

The [projections](projections/README.md) generate two guest compilers and a compiler generator.

Run `prism test . --fail-if-no-tests` here. The [backend checks](tests) compare the generated functions with the interpreter and check receipts in Lean.
