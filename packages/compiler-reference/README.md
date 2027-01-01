# compiler-reference

Run a small Prism program directly from its syntax tree. `Reference.run_reference` tries match arms in order, suspends operations as continuations and resolves dictionaries from surface declarations. It returns the result, captured output and step count without going through Core.

```sh
prism build src/Main.pr -o reference
./reference ../../tests/fixtures/tier_cross/signed_zero.pr
```

Use well-typed, single-file programs without imports. Missing type evidence and unsupported operations exit with 2. Exhausting the step budget exits with 3.

Compare a range of seeds with Core. A disagreement writes a reduced program to stdout.

```sh
prism build src/Campaign.pr -o campaign
./campaign prism 0 256 > case.pr
# After a disagreement
./campaign prism replay case.pr
```
