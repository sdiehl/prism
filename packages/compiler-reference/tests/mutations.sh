#!/bin/sh
# Build both independent faults in a scratch frontend. Each witness uses
# only one feature. A diagnostic, crash or timeout cannot kill a mutant.
set -eu
root=$(cd "$(dirname "$0")/../../.." && pwd)
image=$(cd "${1:?expected a split installation directory}" && pwd)
prism=$image/bin/prism
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -RL "$root/compiler/src" "$tmp/src"
mutate() {
    path=$tmp/src/Elaborate/$1.pr
    test "$(grep -Fc "$2" "$path")" = 1
    sed "s|$2|$3|" "$path" > "$path.new"
    mv "$path.new" "$path"
}
mutate Expression 'comp(masked.result, Mask(skipped, masked))' 'masked'
mutate Dictionary 'Some(name) => r.owner == name' 'Some(_) => not(r.standby)'
"$image/bin/frontend" machine --opt 1 --lib "$image/lib" "$tmp/src/Main.pr" > "$tmp/mutant.ll"
clang -O0 -Wno-override-module "$tmp/mutant.ll" "$image/runtime/libprism_rt.a" \
    "$image/runtime/libprism_libm.a" -lm -pthread -o "$tmp/frontend"
"$prism" build "$root/packages/compiler-reference/src/Campaign.pr" --backend-opt 0 -o "$tmp/campaign"

kill_mutant() {
    seed=$1
    witness=$tmp/reduced.pr
    "$tmp/campaign" "$prism" "$seed" 1 > "$tmp/control"
    test ! -s "$tmp/control"
    status=0
    PRISM_FRONTEND="$tmp/frontend" "$tmp/campaign" "$prism" "$seed" 1 \
        > "$witness" 2> "$tmp/log" || status=$?
    cat "$tmp/log" >&2
    test "$status" = 1
    grep -q '^disagreement stdout,' "$tmp/log"
    grep -Fq "$2" "$witness"
    if grep -Fq "$3" "$witness"; then exit 1; fi
    "$tmp/campaign" "$prism" replay "$witness"
    status=0
    PRISM_FRONTEND="$tmp/frontend" "$tmp/campaign" "$prism" replay "$witness" \
        2> "$tmp/replay" || status=$?
    test "$status" = 1
    grep -qx stdout "$tmp/replay"
}

kill_mutant 9 'mask<Offset>' 'using otherScore'
kill_mutant 11 'using otherScore' 'mask<Offset>'
