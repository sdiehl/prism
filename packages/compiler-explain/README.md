# compiler-explain

Explain why a Prism function allocates and which constructor sites reuse memory. This library backs `prism why-alloc` and `prism why-slower`.

```sh
prism why-alloc shrink examples/shrink.pr -O 0
```

```text
shrink  examples/shrink.pr bytes 43..123  [prism ownership]
  root/arm0/rest/body/reuse  tag 1 (fields 1, capacity 2)  reuse selected, subject to runtime uniqueness  [release root/arm0/rest]
  root/arm1/rest/body/reuse  tag 1 (fields 1, capacity 1)  reuse selected, subject to runtime uniqueness  [release root/arm1/rest]
```

The command compiles the program without running it. Each path names a constructor in the function's final ownership tree. Use `-O 0` to keep small functions visible. A reuse attempt still allocates when the input is shared.

## Profiles

Add measured counts with a profile, or compare two profiles of the same function.

```sh
prism why-alloc shrink examples/shrink.pr -O 0 --profile rust.json
prism why-slower shrink prism.json --against rust.json
```

Record profiles with [why_alloc.py](../../compiler/benches/why_alloc.py). It **executes the program** repeatedly with empty stdin, so use a trusted, deterministic, single-threaded workload. A null observation means there was no measurement or the site never executed.

The comparison requires matching arguments, output, target, toolchain flags and runtime. Ambiguous sites remain unmatched. Confirm the cause of a difference with a controlled rerun.

## Library

| Function                        | Purpose                                  |
| ------------------------------- | ---------------------------------------- |
| `Compiler.Explain.query`        | read a `dump lowered-json` capture       |
| `Compiler.Explain.explain`      | report on a projected body               |
| `Compiler.Explain.with_profile` | add measured counts                      |
| `Compiler.Explain.rank_misses`  | order executed sites by fresh cells      |
| `Compiler.Compare.compare_runs` | compare two profiles of a named function |

Both modules render text and versioned JSON. [Rebuild.pr](examples/Rebuild.pr) reads the evidence saved by the compiler's `just rebuild-evidence` recipe, checks its digests and reproduces the comparison.

## Check

```sh
prism test . --fail-if-no-tests
```
