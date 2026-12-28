#!/bin/bash
# macOS installed-toolchain gate. Pass the installation prefix and the
# source archive produced by scripts/release-source.sh.
set -euo pipefail

if [[ $# != 2 || $(uname -s) != Darwin ]]; then
    echo "usage on macOS: $0 INSTALL_PREFIX SOURCE_ARCHIVE" >&2
    exit 2
fi
repo=$(cd "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d /private/tmp/prism-release.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
mkdir "$work"/{home,tmp,tools}
tar -xzf "$2" -C "$work"
test -s "$work/prism-in-prism/prism.lock"
test -d "$work/prism-in-prism/vendor"
cp -R "$1" "$work/install"
for tool in clang ld as xcrun dsymutil; do
    ln -s "$(command -v "$tool")" "$work/tools/$tool"
done

# Deny even absolute paths back into the development trees.
run() {
    /usr/bin/env -i HOME="$work/home" TMPDIR="$work/tmp" LC_ALL=C TZ=UTC \
        PATH="$work/install/bin:$work/tools" /usr/bin/sandbox-exec \
        -D "SOURCE=$repo" -D "REFERENCE=${repo%/*}/prism" -p '
        (version 1)
        (allow default)
        (deny network*)
        (deny file-read* (subpath (param "SOURCE")) (subpath (param "REFERENCE")))
        (deny process-exec (regex #"/(python[0-9.]*|rustc|cargo)$"))' "$@"
}

cd "$work/prism-in-prism"
run prism --version
run prism build
mv a.out "$work/original"
run "$work/original" --primitives >"$work/names"
run prism test

# Exercise a reachable dependency in the rebuilt binary and the test runner.
module=src/Runtime/Primitives.pr
cp "$module" "$work/original.pr"
sed 's/^      "Arena\.Cell",/      "Arena.Probe",/' "$work/original.pr" >"$module"
cat >tests/positive/ReleaseProbe.pr <<'PRISM'
import Runtime.Primitives (primitive_names)
import Test (expect_equal)

test fn edited_primitive_is_visible() =
  match primitive_names() of
    name :: _ => expect_equal("Arena.Probe", name)
    [] => fail()
PRISM
run prism build
run ./a.out --primitives >"$work/edited"
sed '/^name[[:space:]]/s/Arena\.Cell$/Arena.Probe/' "$work/names" >"$work/expected"
grep -Fq 'Arena.Probe' "$work/expected"
cmp "$work/expected" "$work/edited"
run prism test tests/positive/ReleaseProbe.pr

# Replace the first string with an integer. Check the actual source bytes,
# independently of line numbers and of the entry file shown by the driver.
sed 's/^      "Arena\.Cell",/      42,/' "$work/original.pr" >"$module"
rm a.out
offset=$(LC_ALL=C grep -bom1 '42,' "$module" | cut -d: -f1)
test -n "$offset"
if run prism build >"$work/out" 2>"$work/diagnostic"; then
    echo "accepted invalid primitive type" >&2
    exit 1
fi
cat "$work/diagnostic"
test ! -s "$work/out"
test ! -e a.out
grep -Fq 'Runtime.Primitives.primitive_names' "$work/diagnostic"
grep -Fq "E1022 at bytes $offset..$((offset + 2))" "$work/diagnostic"

mv "$work/original.pr" "$module"
rm tests/positive/ReleaseProbe.pr
run prism build
cmp "$work/original" a.out
echo "Restored compiler is byte-identical"
run prism bootstrap
for stage in stage2 stage3; do
    cmp prism.lock target/prism-bootstrap.*/"$stage"/prism.lock
    for bundle in vendor/*.bundle; do
        cmp "$bundle" target/prism-bootstrap.*/"$stage"/"$bundle"
    done
done
