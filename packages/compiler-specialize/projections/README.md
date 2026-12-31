# Futamura projections

One partial evaluator produces programs, compilers and a compiler generator. The guests are a recursive tree language for writing parsers and a Boolean formula language.

From the repository root, use a 0.42.0 split image and the Lean toolchain pinned in `models/lean-toolchain`.

```sh
just futamura target/standalone --out target/projections
```

This generates the compilers in a fresh output directory and checks them. Omit `--out` to discard the results. Add `--benchmark` to time compiler generation or `--full` to check the initial self-application in Lean, which takes about four minutes and 8 GB.

## Projections

With mixer `m`, interpreter `i`, guest program `p` and a dynamic input hole `dyn`:

| Projection          | Computation            | Result                         |
| ------------------- | ---------------------- | ------------------------------ |
| [First](Direct.pr)  | `run(m, i, P(p, dyn))` | A residual program             |
| [Second](Export.pr) | `run(m, m, P(i, dyn))` | A compiler for the interpreter |
| [Third](Third.pr)   | `run(m, m, P(m, dyn))` | A compiler generator           |

[Machine.pr](Machine.pr) defines the mixer and the tree interpreter in the same tree language. [Binding.pr](Binding.pr) separates static from dynamic operations with `Compiler.Dataflow`. [Generate.pr](Generate.pr) runs the compiler generator on a new interpreter and [Render.pr](Render.pr) prints the result as Prism.

The generator accepts trusted first-order interpreter trees with binding times already assigned. Arbitrary Prism source is outside its scope.

## Checks

[verify.py](verify.py) compares the generated compilers with direct second projection and checks that the generator reproduces itself byte for byte. It then compares 8,128 executions on both backends at O0 and O2, covering truth tables, JSON, balanced parentheses, recursive mirroring and an external grammar.

The [Lean templates](../../../models/Projections) are instantiated with the actual trees. They prove both compiler trees, the fixed point and the residual semantics under a call budget. The proofs exclude binding-time analysis, printing, host compilation and the correctness of particular grammars.
