# Browser compiler

Build from the compiler checkout with a standalone installation containing the current WebAssembly selector.

```sh
python3 scripts/browser.py "$image" target/site
python3 -m http.server --directory target/site 8000
```

Open `http://localhost:8000/play/` for the minimal worker test page. The full playground is built with the book below. The worker loads the compiler, runtime and bundled standard library from `/pkg/`. The browser needs WebAssembly memory64 and tail calls. The compiler checks each program, lowers it with bounded recursion and emits a Wasm module in memory. The worker decodes the module from the compiler's base64 output and calls `WebAssembly.compile`. Each execution gets a fresh runtime and memory. Pure, non-unit entry results are printed automatically.

The playground precompiles the initial example and each dropdown selection without executing it. Run joins an outstanding compilation. Editing or switching examples cancels pending work.

Each worker caches up to eight compiled programs keyed by exact source and package contents, with an 8 MiB budget for keys and module bytes. Edits trigger recompilation. Stopping a run terminates the worker and drops the cache. Compiler output and program output are each capped at 8 MiB. Inline examples have a 15-second timeout. The full playground allows 90 seconds for long numerical examples and provides a Stop button.

Run the worker, editor and inline API tests with the absolute path to Chrome or Firefox.

```sh
PYTHONPATH=scripts python3 tests/browser.py target/site "$browser"
node --stack-size=160 tests/wasm/compiler-stack.mjs target/site/pkg
```

## Documentation examples

Pass the generated Markdown files directly, or use the same runner as an mdBook preprocessor after `links` expands includes.

```sh
python3 scripts/doc_examples.py --image "$image" --cache target/doc-cache ../prism/docs/src/stdlib/*.md
```

Run twice to compare cold and warm timings with a fresh cache directory. Omit `--cache` to recompute every result. The runner reports checks and executions separately and compares every expected output, including on a cache hit. Use `--jobs` to change the default of two workers and `--timeout` to set the per-program limit in seconds.

The production book uses this preprocessor after mdBook expands includes. Its playground runs programs through the self-hosted worker. The same compiler provides tokens, diagnostics, formatting, type signatures, HIR and Core. The native frontend checks the library as a single import graph. `scripts/reference.py` renders the resulting schemes, syntax and spans into the reference chapters and viewer index. The shared `prism-source-v1` digests identify source declarations separately from Core addresses. Building the full site requires pnpm, mdBook and mdbook-tabs. With the two checkouts side by side, run from the compiler checkout:

~~~sh
export PRISM_DOC_COMPILER="$PWD"
export PRISM_DOC_IMAGE="$image"  # absolute path
../prism/docs/scripts/build-book.sh build
PYTHONPATH=scripts python3 tests/browser.py ../prism/docs/book "$browser"
PYTHONPATH=scripts python3 tests/playground.py ../prism/docs/book ../prism/web "$browser"
~~~

Use `check` to skip the browser build or `serve` for live preview. Strict mode checks the generated module pages and hand-written chapters together. The frontend returns inferred expression types with UTF-8 byte ranges. Hidden setup stays in the editable program and is excluded from the displayed ranges. Package references include the local dependency sources used by the editor.

The catalog test runs every generated editor example through the self-hosted compiler and compares its output with the Rust Wasm interpreter. It reports compilation and execution times separately. Append example IDs such as `simd lu stencil` to select a subset.
