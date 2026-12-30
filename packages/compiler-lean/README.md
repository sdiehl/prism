# compiler-lean

Generate ordinary Lean definitions from checked Prism Core. Pick the definitions you want by name. The extractor follows their calls and datatype dependencies, so a pure function can live beside an IO entry point.

Run these commands from this package with a self-hosted Prism on your path.

```sh
work=$(mktemp -d)
prism extract lean examples/Lists.pr recombine --out "$work/Lists.lean"
prism extract lean examples/MapCheck.pr Data.Map.map_insert,Data.Map.map_lookup --out "$work/Maps.lean"
(cd ../../models && lake env lean -DwarningAsError=true "$work/Lists.lean")
```

This produces `PrismExtract.recombine` and the actual `Data.List.append`, `take` and `drop` implementations it calls. To extract just one of them, pass `Data.List.append` instead of `recombine`. Keep handwritten proofs in a separate file that imports the generated module. See [Laws.lean](tests/Laws.lean) for an induction proof about the extracted append.

Leave off `--out` to print the module. Pass `--json` to get the source and report together. The first comment in the module carries the same report. It lists the emitted functions, compiler and translator versions, trusted inputs, Lean target and BLAKE3 digests of the raw Core and module body. The body starts after the comment and includes its final newline. Generation never runs Lean. The report says `leanChecked: false` even if you have Lean installed.

The library entry point is `Compiler.Lean.extract(text, roots)`. It returns a `Result(String, String)` without doing IO. The example client writes the module to stdout on success or a diagnostic to stderr on failure. It emits no partial module.

You can still build `src/Extract.pr` and give it the output of `prism dump core --json --opt 0` followed by one or more names. This standalone client prints just the body.

## Proofs

[Laws.lean](tests/Laws.lean) proves that append adds lengths and that appending take and drop gives the original list for every signed cutoff. [MapLaws.lean](tests/MapLaws.lean) proves that rotations preserve the sequence of entries, insertion preserves strict key order and lookup sees the inserted value. The tree can contain any values. Keys are integers and the comparison function must agree in sign with integer order. The proof leaves the equality argument arbitrary. It says nothing about cached heights, AVL balance or which dictionary the compiler selects.

The checks print the actual Lean version and the axioms for each main theorem. The proofs use Lean's bundled library alone. No private axioms are needed.

## State and failure

Try extracting [five small handlers](examples/Handlers.pr) together.

```sh
prism extract lean examples/Handlers.pr write_read,exchange,adjusted,update,recover
```

The extractor follows the actual clauses, including the private cell that holds the state. It expands local resumptions and named first-order helpers until only pure expressions remain. Change the write clause to store one more than its argument and both the next read and the final state change. A failed call in `recover` skips the addition and the return clause.

[HandlerLaws.lean](tests/HandlerLaws.lean) checks the generated definitions against Lean's `StateM` and `Except`. The laws hold for all integer inputs. The test also runs the examples on native and LLVM and compares their output with Lean. This samples the translation itself.

The result must be pure. The supported operations are `Control.State.get`, `Control.State.put`, private cell reads and writes, and `fail`. The handler fragment admits integer arithmetic, branches and single-shot resumptions. It refuses recursive helper calls, forwarding, cleanup and escaping continuations. Both sides of a branch share a budget of 4096 expansion steps per definition.

## Contracts as Lean goals

Run this from the repository root.

```sh
prism extract lean packages/compiler-lean/examples/Schedule.pr checksum,latest,occupied \
  --contracts --out Schedule.lean --json > goals.json
```

Each selected function needs at least one postcondition. The frontend produces raw Core and the logical clauses from the same checked declarations. Each `requires` becomes a hypothesis. Each `ensures` becomes a numbered proposition about the extracted function, such as `PrismContracts.checksum.ensures1`. Import the module from a separate proof file. Generation leaves every goal open. The JSON pairs each goal with its exact SMT query.

This covers the verifier's linear integer and Boolean expressions, including let bindings and nonrecursive logic functions. The executable body must also be extractable and translatable to the solver language. Nonlinear arithmetic, call-site obligations and termination measures are outside this route. A refusal produces no partial module.

[Schedule.pr](examples/Schedule.pr) assigns eleven distinct integers to slots 0 through 10. [ScheduleLaws.lean](tests/ScheduleLaws.lean) proves the assignments form a permutation. Their sum is 55, the latest slot is 10 and every in-range query finds a slot. The proof works for all assignments. It uses Lean's bundled library.

To replay the comparison, install the two pinned solvers in a local environment.

```sh
python3 -m venv target/contract-solvers
target/contract-solvers/bin/python -m pip install -r models/contract-solvers.txt
target/contract-solvers/bin/python models/verify_contracts.py target/standalone/bin/prism \
  --solvers --report target/contract-proofs.json
```

The gate gives each solver 10 seconds per query. It first checks four valid controls and one refutation. A solver failure or malformed response fails the run. The three schedule queries returned `unknown` on timeout with both pins. Solver results live under `proofOracle`. Only a checked theorem with the required type and audited axioms earns `proofChecked`. The claim assumes faithful Core and contract translation. It covers the extracted definitions under their hypotheses. It does not prove every caller satisfies them. Omit `--solvers` for the Lean checks alone.

## Scope

- Pure binary comparison parameters can be passed on or applied explicitly. Both inputs must have the same type and the result must be `Int` or `Bool`.
- Pure first-order functions, type parameters, tuples, algebraic data, pattern matching, conditionals and direct calls. Integer operations use mathematical integers. Division and remainder are refused because a zero divisor can fault.
- Recursive calls must descend through fields of the same parameter on every path. Aliases preserve that relationship. Lean checks the emitted structural termination annotation.
- The extractor checks the shapes of `List` and `Option` before using the Lean types. Other supported datatypes become inductive declarations. Names are scoped under `PrismExtract`. Quoted names such as `«append»` can be referenced as `append` in proofs.
- Unhandled effects, arbitrary closures, mutual recursion, row polymorphism, machine integers, floats and strings are outside the fragment. A refused dependency fails the extraction. No axioms or proof holes stand in for unsupported code.

Use an unoptimized export from the checked compiler. The reader checks the wire shape and selected signatures. It relies on the exporter's typing judgment. Lean checks the generated module and its proofs. Equivalence to the original Prism semantics remains a separate obligation.

## Tests

Run `bash tests/check.sh /absolute/path/to/prism --installed` with `jq` and the installed driver, or omit `--installed` for a standalone package check. Run either with the Lean toolchain pinned in `../../models` installed through elan. The test builds the extractor, regenerates the modules, compiles them and their consumer with warnings denied, and checks refusals. Reordering or repeating roots and renumbering Core locals and type variables must leave the generated bytes unchanged.

## Differential checks

The same test command runs `lake build --wfail` in a temporary project. It extracts the functions reachable from [the probe](examples/Probe.pr) at O0 and builds the original probe at O2 with the native and LLVM backends. Each executable and [the Lean runner](tests/Observe.lean) receive identical rows. The first integer is a cutoff and the remaining integers are list elements.

[The campaign](tests/Differential.pr) uses 256 seeded cases starting at seed 421905 and six boundary cases, including the limits of the signed 63-bit payload. It compares 12 fields separately. For example, a wrong cutoff can leave the recombined list unchanged while changing both halves.

On a mismatch, the campaign replays the row alone and reduces it with `Test.Reduce`. Only a smaller input that still disagrees on the same field can replace the witness. The test prints the original and reduced rows and both values. A value disagreement exits with code 10. A failed process, timeout, incomplete batch or failed replay exits with code 2.

Each negative control builds a separate copy of the extractor with one changed translation rule. The altered Lean module must compile and produce the expected disagreement.

| Changed rule                       | Field        | Reduced row | Prism | Lean  |
| ---------------------------------- | ------------ | ----------- | ----- | ----- |
| Add becomes subtract               | `size`       | `0 0`       | `2`   | `0`   |
| Less than or equal becomes strict  | `take`       | `0 0`       | `[]`  | `[0]` |
| Less than becomes greater than     | `classify`   | `-1`        | `1`   | `-1`  |
| Reverse constructor field bindings | `first_leaf` | `0 -1`      | `-1`  | `0`   |

These checks sample the translation. The proof in `Laws.lean` quantifies over every list in the generated Lean definition.
