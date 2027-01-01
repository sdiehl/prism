#!/usr/bin/env bash
# Run from the repository root. Requires a C compiler and SQLite development files.
set -euo pipefail
prism=${1:-prism}
guest=examples/guest
sqlite=packages/sqlite
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

"$prism" fmt --check "$guest"/src/*.pr "$guest"/tests/*.pr "$guest"/prism.pr \
    "$sqlite"/src/*.pr "$sqlite"/tests/*.pr "$sqlite"/prism.pr
"$prism" lint "$guest/src" "$sqlite/src"
"$prism" test "$guest/tests/Laws.pr" --backend-opt 0

cc=${CC:-cc}
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -Icompiler/src/Runtime \
    -c "$sqlite/c/sqlite.c" -o "$work/sqlite.o"
"$cc" -std=c11 -Icompiler/src/Runtime "$sqlite/c/tests/transaction.c" \
    "$work/sqlite.o" -lsqlite3 -lm -o "$work/adapter"
"$work/adapter"
link=(--foreign-object "$work/sqlite.o" --link-library sqlite3)

# A separate executable proves that replay has no live database dependency.
"$prism" build "$guest/src/Replay.pr" --backend-opt 0 -o "$work/replay"
deps() {
    if [[ $(uname) == Darwin ]]; then otool -L "$1"; else readelf -d "$1"; fi
}
deps "$work/replay" > "$work/offline-deps"
if grep -q 'libsqlite3' "$work/offline-deps"; then exit 1; fi
for backend in llvm native; do
    for mode in default general; do
        flags=(--backend "$backend" --backend-opt 0 -O2)
        if [[ $mode == general ]]; then flags+=(--general); fi
        "$prism" build "$guest/src/Main.pr" "${flags[@]}" -o "$work/guest"
        test "$("$work/guest")" = "5 values, 3 slots, result 56"
        "$prism" build "$sqlite/tests/Transactions.pr" "${flags[@]}" "${link[@]}" -o "$work/tests"
        test "$(PATH=/nonexistent "$work/tests")" = "SQLite transactions passed"
        "$prism" build "$guest/src/Live.pr" "${flags[@]}" "${link[@]}" -o "$work/report"
        deps "$work/report" > "$work/live-deps"
        grep -q 'libsqlite3' "$work/live-deps"
        PATH=/nonexistent "$work/report" > "$work/live"
        PATH=/nonexistent "$work/replay" "$work/live" > "$work/replayed"
        cmp "$work/live" "$work/replayed"
        grep -Fq '"row":{"programs":3,"saved":4}' "$work/live"
        if [[ ! -f "$work/first" ]]; then cp "$work/live" "$work/first"; fi
        cmp "$work/first" "$work/live"
        echo "$backend $mode passed"
    done
done

refuse() {
    sed "$1" "$work/live" > "$work/bad"
    if PATH=/nonexistent "$work/replay" "$work/bad" > "$work/out" 2> "$work/err"; then
        echo "accepted altered recording" >&2
        exit 1
    fi
    grep -Fxq "$2" "$work/err"
    test ! -s "$work/out"
}
refuse 's/"request":"/"request":"changed/' 'query changed'
refuse 's/"saved":4/"saved":5/' 'summary disagrees with guest analysis'
cat "$work/live"
