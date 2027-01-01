#!/usr/bin/env bash
# No SQLite dependency. Exercise the linked capability on a counted byte view.
set -euo pipefail
ulimit -c 0
prism=${1:-prism}
root=compiler/tests/foreign
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -Icompiler/src/Runtime \
    -c "$root/adapter.c" -o "$work/binding.o"
refuse() {
    local pattern=$1
    shift
    local status=0
    "$@" >"$work/out" 2>"$work/err" || status=$?
    if [[ $status != 1 ]] || ! grep -Eiq "$pattern" "$work/err"; then
        cat "$work/err" >&2
        echo "expected refusal ($pattern) from $*" >&2
        exit 1
    fi
}
for path in "$root"/{Pure,Alias,Shadow}.pr.in; do
    cp "$path" "$work/Main.pr"
    refuse 'E5004' "$prism" check "$work/Main.pr"
done
cp "$root/Stack.pr.in" "$work/Main.pr"
refuse 'E6084' "$prism" check "$work/Main.pr"
mkdir -p "$work/project/src"
cp "$root/Manifest.pr.in" "$work/project/prism.pr"
echo 'fn main() = ()' > "$work/project/src/Main.pr"
refuse 'config.*Foreign' "$prism" check "$work/project/src/Main.pr"
src=$root/Call.pr
refuse 'prism_foreign_v1' "$prism" build "$src" -o "$work/absent"
refuse 'foreign' "$prism" run "$src" --record "$work/trace"
printf '1 4\n2 0\n3 4\ntrue\n' > "$work/expected"
for backend in llvm native; do
    for opt in -O0 -O2; do
        flags=(--backend "$backend" "$opt" --backend-opt 0 --foreign-object "$work/binding.o")
        "$prism" build "$src" "${flags[@]}" -o "$work/echo"
        "$work/echo" > "$work/out"
        cmp "$work/expected" "$work/out"
        "$prism" build "$src" "${flags[@]}" --general -o "$work/general"
        "$work/general" > "$work/out"
        cmp "$work/expected" "$work/out"
    done
done
for mode in none twice bad; do
    if "$work/echo" "$mode" 2>"$work/err"; then exit 1; fi
    grep -q '^Foreign:' "$work/err"
done
