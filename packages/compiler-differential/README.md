# compiler-differential

Compare two compilers and shrink a disagreement. Set `REF` and `HOST` to absolute paths. Use trusted inputs only. Programs can access the host.

```sh
prism build src/Main.pr -o compare
./compare run "$REF" "$HOST" Input.pr 20 > reduced.pr
```

The last argument limits reduction attempts. The reduced program goes to stdout and the failure class goes to stderr. Exit 0 means agreement, 1 a reproduced difference and 2 an inconclusive run or invalid input.

## Route selection

`routes` compares the interpreter, LLVM and both native allocators. To select a subset, put flags after each route. The first is the baseline.

```sh
./compare routes "$REF" "$HOST" Input.pr 40 \
  --route interpreter -O0 \
  --route llvm -O2 --backend-opt 2 \
  --route native-scan -O2
```

`native` selects stack slots and `native-scan` selects linear scan. A one-sided build failure counts as a difference. Timeouts and missing tools are inconclusive.

## Regression cases

Set `DIFF_CORPUS` to save failures for replay. The generated cases check handler event order, ownership and datatype layouts against independent answers.

```sh
DIFF_CORPUS=cases ./compare handlers "$HOST" "$HOST" 2 1 > handler.pr
DIFF_CORPUS=cases ./compare ownership "$HOST" "$HOST" 2 1 > heap.pr
DIFF_CORPUS=cases ./compare shapes "$HOST" "$HOST" 4 1 > reduced.pr
./compare replay "$HOST" "$HOST" cases
```

Run `prism test . --fail-if-no-tests`, then `tests/smoke.sh "$PWD/compare" "$REF" "$HOST"`.
