# Reviewing golden changes

[`just accept`](../../scripts/accept.py) collects the families below. A **contract** is compared exactly because a consumer relies on it. A **diagnostic** is a reviewable rendering that may change intentionally. An **incidental** measurement can change without changing the contract. Keep exact comparisons on diagnostics until a separate check covers the behavior they expose.

| Family                                  | Contract fields                                                                                                          | Diagnostic or incidental fields                                     |
| --------------------------------------- | ------------------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------- |
| Interpreter and showcase snapshots      | Result, output bytes and failure behavior                                                                                | Explanatory headings are diagnostic                                 |
| Pipeline, CBPV and prelude snapshots    | Public types, effects, identity, program output and acceptance                                                           | Phase dumps, temporary names, IR spelling and layout are diagnostic |
| API surface and shape snapshots         | Export names, signatures, shape and type digests                                                                         | Section labels are diagnostic                                       |
| Formatter and certificate snapshots     | Formatted bytes, diagnostic code, location and claim outcome                                                             | Error prose and highlighting are diagnostic                         |
| Syntax and resolved syntax              | Schema, tokens, spans, trivia, nodes, binding targets, diagnostic codes and expected tokens                              | Message prose is diagnostic                                         |
| Cursor expectations                     | Input, code, offsets and expected tokens                                                                                 | Explanatory text is diagnostic                                      |
| Frontend and HIR                        | Schema, imports, declarations, evidence, schemes, rows, identities, elaboration inputs, rejection of incompatible frames | Human-readable failure context is diagnostic                        |
| Test runner                             | Binary manifest and failure encoding, event order, fields, JUnit structure, recorded seeds and replay data               | Human-readable messages are diagnostic                              |
| Corpus cost manifest                    | Program membership, valid counters and per-counter upper limits                                                          | Lower step and allocation counts are incidental                     |
| Optimizer fixtures                      | Fixture membership, exact steps, allocated cells and reused cells                                                        | None. Each fixture exercises a particular optimization              |
| Prepared prelude                        | Compiler and library fingerprints, serialized entries                                                                    | None                                                                |
| Standard library and package references | Exported declarations, signatures, hashes and links                                                                      | Rendered prose and page layout are diagnostic                       |
| Doctests                                | Example output and expected failures                                                                                     | Surrounding documentation is diagnostic                             |
| Book figures                            | Source examples and observed results                                                                                     | Displayed intermediate forms and layout are diagnostic              |
| Lean manifest                           | Fixture, source digest, definition count, main hash, hash-list digest, Core JSON digest and result                       | None                                                                |

The frozen parser corpus is checked separately against its pinned oracle. Acceptance cannot update it.

## Cost budgets

Each program has independent interpreter-step and native-allocation budgets. The limit for each is twice the recorded count plus 64. Missing rows fail the ordinary gate. General acceptance adds and removes programs, preserves existing budgets and rejects regressions. Output parity, leaks and the focused optimizer fixtures remain independently checked.

To tighten budgets after a measured improvement or review an intentional cost increase, run a full cold measurement from a clean environment with sharding, the sentinel subset and the gate cache unset.

```sh
PRISM_COMPILER_CACHE=0 PRISM_ACCEPT_COST_MANIFEST=1 cargo test --release --test native parity::native_matches_interpreter -- --exact
```

Review the changed rows and run `just sentinel --check` because sentinel selection uses the recorded magnitudes.
