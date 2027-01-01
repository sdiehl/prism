# compiler-lean

Extract a Prism function and the definitions it calls into Lean.

```sh
prism extract lean examples/Lists.pr recombine --out Lists.lean
prism extract lean examples/Schedule.pr checksum,latest,occupied --contracts --out Schedule.lean
```

Keep proofs in a separate file. [Laws.lean](tests/Laws.lean) proves that appending `take` and `drop` gives back the list. [MapLaws.lean](tests/MapLaws.lean) relates map insertion to recursive insertion, assuming the comparator follows integer order. It doesn't establish balance or cached heights.

## Supported programs

The extractor handles datatypes, closures, strings, arrays, buffers and selected handlers. Open rows specialize to the empty row. An unsupported dependency stops extraction.

Array updates return a new value and preserve existing aliases. Negative lengths, out-of-range reads and writes, and popping an empty array return `.bounds`. [ArrayLaws.lean](tests/ArrayLaws.lean) proves the fill, update and push/pop rules.

`IntBuf` and `FloatBuf` use Lean arrays of 64-bit words and binary64 values. Creation, length, reads and writes preserve value semantics. `buf_hash` and `blake3` share an unkeyed BLAKE3 implementation over bytes.

Byte slices repair split UTF-8 sequences with U+FFFD. Substrings count Unicode scalar values. Integer parsing accepts an optional sign, decimal digits and surrounding ASCII whitespace.

`Int` uses mathematical integers. `I64` and `U64` use `BitVec 64` with wrapping arithmetic, masked shift counts and signed or unsigned comparisons. Signed division truncates toward zero.

`Float` uses Lean’s binary64 arithmetic and logical model. Literals preserve signed zero and subnormals. Primitive `==` treats NaN as unequal to itself, while `eq` groups NaNs together and `cmp` places them last. Floating `%` truncates the quotient and preserves the dividend’s sign. Dynamic `parse_float` consumes a complete signed decimal, infinity or NaN, returning positive zero on malformed input. Lean rounds decimals once with `Float.Model.ofScientific`.

`show_float` uses the first precision from 1 to 17 digits that rounds back to the input. It prints decimal exponents from −4 through 15 in fixed notation and preserves `-0`. NaN payloads and `show_float_prec` are outside the model.

Literal dimensions use `Fin n` as phantom type arguments. Shape and effect row parameters are erased after Prism checks them. Grid dimensions remain runtime values, and callback results carry their effects. The translation does not prove grid shape invariants.

The extractor groups mutually recursive datatypes and functions with `Data.Graph.graph_scc`. Datatypes in a cycle must use the same type parameters throughout. Rank-2 dictionary arguments retain their type binders and explicit applications. See [the tree and Foldable example](tests/Mutual.pr).

Direct structural recursion produces ordinary Lean definitions. Mutual calls use a depth limit. If any selected definition needs a depth limit, residual failure, checked indexing or a divisor that might be zero, the whole module uses a leading `fuel : Nat` argument and returns either `Except ExtractionStop` or a typed request tree. Each nested definition call gets one less unit of fuel. The outcomes distinguish success, `.bounds`, `.exhausted` and, when applicable, `.failed` and `.divisionByZero`. Contracts require the ordinary translation.

For integer arithmetic, known nonzero constants need no division guard. For a module with an unresolved divisor, each definition `f` gets a proposition `f.«#nonzero»` over its inputs. Proving it rules out division by zero at every fuel depth. Termination and bounds safety are separate questions. [PrimitiveLaws.lean](tests/PrimitiveLaws.lean) proves the obligation for a guarded remainder and refutes it for an unguarded call.

Use `--json` for input digests and generated source. Extraction alone doesn't run Lean.

## State and failure

In [Handlers.pr](examples/Handlers.pr), `scoped_write(0, 1)` returns `(1, 0)`. The read sees the new value and the caller gets the old one back. [HandlerLaws.lean](tests/HandlerLaws.lean) proves the resumption order.

Finite handlers can reduce to ordinary Lean functions, including pattern matches in clauses and requests that pass through an inner handler. Resumptions must be local and single-shot. Cleanup clauses are unsupported.

A `Fail` request that survives expansion produces `.failed`, including inside callbacks and recursive calls. A `never fail()` clause catches only that outcome. [FailureLaws.lean](tests/FailureLaws.lean) checks that bounds errors, division by zero and fuel exhaustion still propagate.

## Seeded randomness and loops

When a request survives expansion, Lean represents the computation as a typed tree. The leaves are results or stops. Resumable operations carry continuations. A decoder failure carries the error and ends that branch. Handlers fold the tree and forward operations they don't handle.

`Quickcheck.run_seeded` uses the extracted SplitMix64 implementation. An unhandled draw stays a request and consumes no host randomness. Loops over private mutable cells use the extracted loop helper and the same call-depth fuel as other recursive functions. Cell payloads must be closed data types.

Reader, State and Writer each support one first-order payload type per definition. [FamilyLaws.lean](tests/FamilyLaws.lean) proves that a local environment is restored while state updates and ordered writes survive. [FocusLaws.lean](tests/FocusLaws.lean) checks a lens whose fields are functions.

[ObserveCodecs.lean](tests/ObserveCodecs.lean) proves that the syntax decoder handler preserves both success and failure. The tests compare all five document decoders with Prism, including the path and reason for malformed input.

[Streams.pr](tests/Streams.pr) combines seeded draws, mutable state and failure. [StreamLaws.lean](tests/StreamLaws.lean) checks fuel and bounds, then compares the observations with compiled Prism.

## Stateful libraries

[RunnerLaws.lean](tests/RunnerLaws.lean) checks fresh names, a virtual clock, validation, solver updates, text output, simulated files and processes together. An arena cell is an opaque token modeled by its requested size. No statement about memory use or address identity follows.

An incremental memo stores a suspended request tree with a fixed byte result. [MemoLaws.lean](tests/MemoLaws.lean) proves both conversions between that tree and ordinary byte computations are inverses. The execution test checks that an unused memo stays dormant and a demanded memo sees input changes. [RowLaws.lean](tests/RowLaws.lean) exercises the mutation and reduction libraries with callbacks stored in records.

## Contracts as Lean goals

`--contracts` turns each `requires` into a hypothesis and each `ensures` into a goal. See [ScheduleLaws.lean](tests/ScheduleLaws.lean). Call-site obligations and termination measures stay in Prism.

## Production typechecker

Run `bash tests/check.sh /absolute/path/to/prism --solver-only` from this package. The suite extracts the compiler's integer predicates and solver from fresh Core. It checks [integer ranges](tests/RangeLaws.lean), [occurs checking](tests/OccursLaws.lean) and [free type metavariable membership](tests/FreeLaws.lean). The collector proof covers the AVL index and distinguishes type variables from row tails.

[Substitution](tests/SubstitutionLaws.lean), [zonking](tests/ZonkLaws.lean) and [union-find](tests/ForestLaws.lean) connect the solver to [Tc](../../models/Tc/README.md). For primitives, allocated type metavariables, tuples and named constructors, [`unify_sound`](tests/UnifyLaws.lean) proves that a successful run of extracted `unify_v` under the modeled handler produces a substitution equating the inputs. The proof starts with a valid type-only forest. It also covers reading both inputs back through the final forest. Fuel exhaustion is allowed.

[Paged-array laws](tests/PageLaws.lean) cover lookup, update, append and persistence across page boundaries. [Handler refinement](tests/HandlerProof.lean) proves that a successful run of the extracted `eval_solve` with the production merge policy implements the modeled requests. For [first-order unification](tests/RequestScope.lean) and [closed rows](tests/RowScope.lean), well-formed inputs over a fresh prefix of type variables suffice. Lean derives request scoping on returning paths. Diagnostic branches that cannot return a value need no scoping premise.

[Mixed storage](tests/MixedStorage.lean) permits allocations between reads, assignments and unions. For clients that write descriptors and join keys of the same sort, every successful read returns a descriptor of the allocated sort. Type and row keys cannot share a root. This is a storage guarantee. The [request rules](tests/HandlerProof.lean) check each assignment and union on returning paths for matching descriptor sorts.

[Closed rows](tests/ClosedRows.lean) can list effects in different orders. For each effect name, successful unification equates the entire ordered list of its argument lists under the resulting substitution. This preserves repeats and their order. Payloads are first-order types.

[One open row](tests/OpenProduction.lean) may appear on either side of a closed row. The solver starts with fresh type variables followed by one fresh row variable. On success, the stored tail is closed, the type substitution remains valid, and adding the residual equates the rows per label, including repeated arguments in order. No type key can share the row root. Payloads must be first-order, so a payload cannot solve the row variable itself. Two flexible tails and row-valued arguments remain outside this theorem.

[SolverAudit](tests/SolverAudit.lean) checks the transitive axiom dependencies of the main solver results. It permits only Lean's propositional extensionality, classical choice and quotient soundness.

[SolverProbe](tests/SolverProbe.pr) compares Lean with both compiled backends under default and general lowering. The eleven cases include aliases, cycles, reordered and repeated labels, interleaved allocation, 1,025 variables, both directions of open-row solving and a refusal when an argument closes the tail. Translation correctness, termination and full inference soundness remain open.

## Differential checks

With `jq` and the [pinned Lean toolchain](../../models/lean-toolchain), run `bash tests/check.sh /path/to/prism --installed`. This checks the proofs and compares generated Lean with compiled Prism on sample inputs. Add `--handlers-only` to run just the handler checks.

[CallbackLaws.lean](tests/CallbackLaws.lean) proves equivalence with Lean's `List.map`, `List.filter` and `List.foldl`. The suite also checks UTF-8, signed arithmetic, bounds and exhaustion.

From this package, run `python3 tests/census.py /path/to/prism ../../target/lean-census` with a compiler matching the checkout's library. Each public function gets its own dependency closure and Lean check. `results.tsv` records total, bounded, refused and failed roots. The command fails on any Lean rejection, any untranslated pure root or a drop below 1,204 pure roots overall or 1,191 taking arguments. The cohort excludes prelude definitions and includes open rows specialized to empty.
