#!/bin/sh
# Test the CLI, reducer and serialized relation using deterministic test doubles.
set -eu
runner=${1:?absolute path to compare}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset DIFF_CORPUS
cat >"$tmp/ref" <<'SH'
#!/bin/sh
grep -q 'fn main' Input.pr || exit 1
printf 'compiler warning\n' >&2
if [ "$1" = check ]; then exit 0; fi
test "$1" = run && test "$2" = --record || exit 9
printf 'ok\000=> ()\n'
printf 'error\000recorded 1 observations to %s\n' "$3" >&2
SH
cat >"$tmp/host" <<'SH'
#!/bin/sh
grep -q 'fn main' Input.pr || exit 1
if [ "$1" = check ]; then exit 0; fi
if [ "$1" = exec ]; then
  test "$2" = interpret && test "$3" = --live || exit 9
  if [ "$4" = "--unsupported" ]; then echo "Input.pr: error[unsupported]" >&2; exit 1; fi
  printf 'ok\000=> ()\n'
  printf 'error\000' >&2
  exit 0
fi
test "$1" = build && test "$2" = --backend || exit 8
case "$3" in
  native-scan)
    if [ "$4" = "--general" ] && [ "$5" = "-O2" ]; then exit 7; fi
    ;;
  native-stack)
    if [ "$4" = "--general" ]; then
      printf '#!/bin/sh\necho bad\n' >program
      chmod +x program
      exit 0
    fi
    ;;
  llvm) ;;
  *) exit 9 ;;
esac
cat >program <<'PROGRAM'
#!/bin/sh
printf 'ok\000=> ()\n'
printf 'error\000' >&2
PROGRAM
chmod +x program
SH
chmod +x "$tmp/ref" "$tmp/host"
src="$tmp/Input.pr"
printf 'fn unused() = 13\nfn main() = println(42)\n' >"$src"
expect() {
  want=$1
  shift
  code=0
  "$runner" "$@" >"$tmp/out" 2>"$tmp/err" || code=$?
  if [ "$code" != "$want" ]; then
    cat "$tmp/err" >&2
    echo "expected $want, got $code for $*" >&2
    exit 1
  fi
}
routes() {
  code=$1
  shift
  expect "$code" routes "$tmp/ref" "$tmp/host" "$src" "$@"
}
routes 0
routes 0 --route evaluator --route llvm --route native --route native-scan
routes 2 --route evaluator --unsupported --route llvm
routes 2 --route native --route native
routes 2 --route llvm
routes 2 --route llvm --route unknown
expect 2 routes "$tmp/ref" "$tmp/missing" "$src"
export DIFF_CORPUS="$tmp/compile"
routes 1 --route interpreter --route llvm -O1 --route native --route native-scan --general -O2
grep -q 'build failed native-scan .*Exited(7)' "$tmp/err"
grep -q 'fn main' "$tmp/out"
! grep -q unused "$tmp/out"
test "$(wc -c <"$tmp/out")" -lt "$(wc -c <"$src")"
expect 1 replay "$tmp/ref" "$tmp/host" "$DIFF_CORPUS"
grep -q Reproduced "$tmp/err"
sed 's/exit 7/exit 6/' "$tmp/host" >"$tmp/changed"
chmod +x "$tmp/changed"
expect 1 replay "$tmp/ref" "$tmp/changed" "$DIFF_CORPUS"
grep -q Changed "$tmp/err"
sed 's/exit 7/:/' "$tmp/host" >"$tmp/fixed"
chmod +x "$tmp/fixed"
expect 0 replay "$tmp/ref" "$tmp/fixed" "$DIFF_CORPUS"
grep -q Fixed "$tmp/err"
export DIFF_CORPUS="$tmp/runtime"
routes 1 --route llvm --route native --general
grep -q 'llvm / native stdout .*byte 0' "$tmp/err"
grep -q 'fn main' "$tmp/out"
! grep -q unused "$tmp/out"
expect 1 replay "$tmp/ref" "$tmp/host" "$DIFF_CORPUS"
grep -q Reproduced "$tmp/err"
unset DIFF_CORPUS
routes 1 0 --route native-scan --general -O2 --route llvm
printf 'bad input\n' >"$src"
routes 2
echo 'four-route reduction and replay passed'

# The host double gives every route the same wrong answer. Agreement among
# routes alone cannot satisfy an independently computed observation.
export DIFF_CORPUS="$tmp/shapes"
expect 1 shapes "$tmp/ref" "$tmp/host" 1 2
grep -q '^different evaluator stdout' "$tmp/err"
grep -q '^scan .*Different' "$tmp/err"
grep -q 'This(())' "$tmp/out"
expect 1 replay "$tmp/ref" "$tmp/host" "$DIFF_CORPUS"
grep -q Reproduced "$tmp/err"
# A compiler refusal cannot reproduce an output mismatch.
printf '#!/bin/sh\nexit 1\n' >"$tmp/reject"
chmod +x "$tmp/reject"
expect 1 replay "$tmp/ref" "$tmp/reject" "$DIFF_CORPUS"
grep -q Changed "$tmp/err"
! grep -q Reproduced "$tmp/err"
expect 2 replay "$tmp/ref" "$tmp/missing" "$DIFF_CORPUS"
grep -q Blocked "$tmp/err"
echo 'independent datatype oracle and replay passed'

for mode in handlers ownership; do
    export DIFF_CORPUS="$tmp/$mode"
    expect 1 "$mode" "$tmp/ref" "$tmp/host" 1 1
    grep -q '^different evaluator stdout' "$tmp/err"
    expect 1 replay "$tmp/ref" "$tmp/host" "$DIFF_CORPUS"
    grep -q Reproduced "$tmp/err"
done
echo 'handler and ownership counterexamples reproduced'
