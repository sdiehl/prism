# Browser compiler

From `compiler/`, set `image` to the absolute path of a split install and `browser` to a browser executable with WebAssembly memory64 and tail calls.

```sh
python3 scripts/browser.py "$image" target/site
python3 -m http.server --directory target/site 8000
```

Open [the worker test page](http://localhost:8000/play/). The worker compiles each program to Wasm and runs it with fresh memory. The playground compiles examples when you select them. Stop terminates the worker and clears its cache.

```sh
PYTHONPATH=scripts python3 tests/browser.py target/site "$browser"
node --stack-size=160 tests/wasm/compiler-stack.mjs target/site/pkg
```

## Documentation examples

Run the example checker twice to see the cache at work. It compares expected output even on a cache hit.

```sh
python3 scripts/doc_examples.py --image "$image" --cache target/doc-cache ../docs/src/stdlib/*.md
```

For the full playground and book, install pnpm, mdBook and mdbook-tabs.

```sh
export PRISM_DOC_IMAGE="$image"
../docs/scripts/build-book.sh build
PYTHONPATH=scripts python3 tests/browser.py ../docs/book "$browser"
PYTHONPATH=scripts python3 tests/playground.py ../docs/book ../web "$browser"
```

Use `check` to skip the browser build or `serve` for a local preview.
