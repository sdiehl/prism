#!/bin/sh
# Both compilers must build the tools, agree on the scan and pass the same corpus.
set -eu
left=${1:?absolute reference compiler path}
right=${2:?absolute standalone driver path}
tree=${3:?compiler source directory}
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
unset DIFF_CORPUS
for tool in compiler-differential compiler-clones; do
  source="$root/packages/$tool/src/Main.pr"
  "$left" "$source" -o "$work/ref-$tool"
  "$right" build "$source" -o "$work/host-$tool"
done
for side in ref host; do
  "$work/$side-compiler-clones" "$tree" 12 50 > "$work/$side.txt"
  "$work/$side-compiler-differential" replay "$left" "$right" "$root/tests/fixtures/compiler-differential"
done
cmp "$work/ref.txt" "$work/host.txt"
echo 'Both scans agree and both runners pass the regression corpus.'
