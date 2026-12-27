#!/bin/sh
# Exercise trusted compilers with the same sample in fresh working directories.
set -eu
runner=${1:?runner path}
left=${2:?absolute reference compiler path}
right=${3:?absolute standalone compiler path}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset DIFF_CORPUS
sample="$tmp/Input.pr"
printf 'fn unused() = 13\nfn main() = println(42)\n' > "$sample"
trial() { "$runner" "$1" "$left" "$right" "$2" "$3"; }
expect_code() {
  expected=$1
  shift
  actual=0
  "$@" || actual=$?
  if [ "$actual" != "$expected" ]; then
    echo "expected $expected, got $actual for $*" >&2
    exit 1
  fi
}
sh "$(dirname "$0")/routes.sh" "$runner"
trial check "$sample" 0
trial run "$sample" 0
trial routes "$sample" 0
# A divergence confined to the general route must survive replay. Change
# only the observed byte and require the runner to notice the new failure.
(
  export DIFF_CORPUS="$tmp/routes"
  cat > "$tmp/host" <<'SH'
#!/bin/sh
if [ "$2" = --general ]; then
  echo '#!/bin/sh' > program
  echo 'echo 43' >> program
  chmod +x program
else
  echo '#!/bin/sh' > program
  echo 'echo 42' >> program
  chmod +x program
fi
SH
  chmod +x "$tmp/host"
  expect_code 1 "$runner" effects "$left" "$tmp/host" "$sample" 0 > /dev/null
  grep -q 'general .*byte 1 50/51' "$DIFF_CORPUS"/*.case
  expect_code 1 "$runner" replay "$left" "$tmp/host" "$DIFF_CORPUS"
  sed 's/echo 43/echo 44/' "$tmp/host" > "$tmp/changed"
  chmod +x "$tmp/changed"
  expect_code 1 "$runner" replay "$left" "$tmp/changed" "$DIFF_CORPUS" 2>"$tmp/verdict"
  grep -q '50/52' "$tmp/verdict"
)
trial generate 3 0
expect_code 2 trial check "$sample.missing" 0
expect_code 2 "$runner" check "$left" "$tmp/missing" "$sample"
printf 'fn main() = println("(42)") -- 73\n' > "$tmp/quoted.pr"
expect_code 2 trial meta-ref "$tmp/quoted.pr" 0
expect_code 2 trial mutate "$tmp/quoted.pr" 4
expect_code 2 trial replay "$tmp" 0
trial meta-ref "$sample" 0
trial meta-host "$sample" 0
trial mutate "$sample" 4
export DIFF_CORPUS="$tmp/corpus"
code=0
trial llvm "$sample" 10 > "$tmp/reduced.pr" || code=$?
if [ "$code" = 0 ]; then
  echo 'LLVM identical, no difference to replay'
  exit 0
fi
test "$code" = 1
test -s "$tmp/reduced.pr"
test "$(wc -c <"$tmp/reduced.pr")" -lt "$(wc -c <"$sample")"
trial check "$tmp/reduced.pr" 0
expect_code 1 trial llvm "$tmp/reduced.pr" 0 > "$tmp/again.pr"
cmp "$tmp/reduced.pr" "$tmp/again.pr"
set -- "$DIFF_CORPUS"/*.case
test "$#" = 1
expect_code 1 trial replay "$DIFF_CORPUS" 0
"$runner" replay "$left" "$left" "$DIFF_CORPUS"
printf 'damaged' > "$1"
expect_code 2 trial replay "$DIFF_CORPUS" 0
echo 'suite smoke passed'
