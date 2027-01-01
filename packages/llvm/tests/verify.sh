#!/usr/bin/env bash
# Run from any directory. The consumer uses only the public package import.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
prism=${PRISM:-prism}
assembler=${LLVM_AS:-llvm-as}
cc=${PRISM_CC:-clang}
readobj=${LLVM_READOBJ:-llvm-readobj}
"$assembler" --version | grep -Eq 'LLVM version 22\.' || {
    echo 'LLVM 22 llvm-as is required' >&2
    exit 1
}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$root/src/." "$tmp/"
verify_module() {
    local name=$1
    shift
    cp "$root/tests/$name.pr" "$tmp/"
    "$prism" "$tmp/$name.pr" -o "$tmp/emit"
    "$tmp/emit" "$@" > "$tmp/program.ll"
    "$tmp/emit" "$@" > "$tmp/repeat.ll"
    cmp "$tmp/program.ll" "$tmp/repeat.ll"
    "$assembler" "$tmp/program.ll" -o "$tmp/program.bc"
    for level in 0 2; do
        "$cc" -Wno-override-module "-O$level" "$tmp/program.bc" -o "$tmp/program"
        "$tmp/program" > "$tmp/actual"
        cmp "$tmp/expected" "$tmp/actual"
    done
}

printf '42\n' > "$tmp/expected"
verify_module Emit

cp "$root/tests/Cleanup.pr" "$tmp/"
"$prism" "$tmp/Cleanup.pr" -o "$tmp/cleanup"
"$tmp/cleanup" > "$tmp/actual"
printf 'cleanup\nbuilt\n' > "$tmp/expected"
cmp "$tmp/expected" "$tmp/actual"

case "$(uname -s)" in
    Darwin) section=__DATA,__llvm_test ;;
    *) section=.llvm_test ;;
esac
: > "$tmp/expected"
verify_module Wide "$section"
grep -Fq "nounwind uwtable" "$tmp/program.ll"
"$readobj" --sections "$tmp/program" > "$tmp/sections"
grep -Fq "Name: ${section##*,} " "$tmp/sections"
echo 'LLVM 22 assembly, native execution and section retention passed'

dis=${LLVM_DIS:-llvm-dis}
cp "$root/tests/Toolchain.pr" "$tmp/"
"$prism" "$tmp/Toolchain.pr" -o "$tmp/tools"
result=$("$tmp/tools" "$assembler" "${LLVM_OPT:-opt}" "$dis" "${LLVM_LLC:-llc}" \
    "$tmp/main.bc" "$tmp/optimized.o" "$tmp/plain.o")
[[ $result == true ]] || { echo "LLVM.Tools failed: $result" >&2; exit 1; }
"$dis" "$tmp/main.bc" -o "$tmp/main.ll"
grep -Fq 'ret i32 42' "$tmp/main.ll"
for obj in "$tmp/optimized.o" "$tmp/plain.o"; do
    "$cc" "$obj" -o "$tmp/main"
    status=0
    "$tmp/main" || status=$?
    [[ $status == 42 ]]
done
echo 'LLVM.Tools verification, optimization, bitcode and native objects passed'
