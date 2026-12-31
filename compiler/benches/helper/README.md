# Checking a compiler helper

Start with a [recovered compiler](../../tests/graph-offline.md) and run from the repository root. The example profiles `Data.List.append` during a frontend rebuild. See `result.json` for the rankings and `callers.txt` for direct callers.

```sh
g=target/graph-offline
h=compiler/benches/helper
python3 "$h/profile_helper.py" "$g/bundle" "$(cat "$g/root")" "$g/recovered" target/profile
```

## Check a proposal

Run the judge from a trusted checkout. Give the proposer write access only to the proposal directory.

```sh
python3 "$h/judge.py" "$g/recovered" compiler/benches/proposals/empty-right.pr
python3 "$h/test_helper.py" "$g/recovered"
```

## Search and review

The search tries two orders for the empty-list checks and one deliberately wrong base case. Keep the receipt digest separately from the candidate files. Supply it as `trusted_receipt_digest` when reviewing the result.

```sh
root=$(cat "$g/root")
python3 "$h/search.py" "$g" "$root" target/search
python3 "$h/search.py" "$g" "$root" target/search --review "$trusted_receipt_digest"
```

## Measure reviewed helpers

Use the two approved digests below. The measurement ends at LLVM emission, before linking. Keep the report and its digest for the [independent verdict](../../../packages/compiler-verdict/README.md).

```sh
python3 "$h/measure.py" "$g" "$root" target/search \
  "$EMPTY_RIGHT_DIGEST" "$LEFT_FIRST_DIGEST" target/held
"$g/recovered/bin/prism" build packages/compiler-verdict/src/Main.pr -o target/verdict
target/verdict target/held/report.json
target/verdict "$PWD/$g/recovered/bin/prism" target/held/report.json "$REVIEWED_DIGEST"
```
