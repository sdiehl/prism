#!/usr/bin/env bash
# Exercise mdBook's include expansion and the production strict preprocessor.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PRISM_DOC_CACHE="$work/cache" PRISM_MDBOOK_STRICT=1
cd "$work"
mkdir src
ln -s "$root/docs/scripts" scripts
cat > book.toml <<'BOOK'
[book]
title = "Example checks"
[preprocessor.prism]
command = "scripts/mdbook-prism.sh"
after = ["links"]
BOOK
printf '# Summary\n- [Example](example.md)\n' > src/SUMMARY.md
cat >src/example.md <<'MD'
```prism
{{#include value.pr}}
```
```output
42
```
MD
echo '41 + 1' > src/value.pr
mdbook build
cp book/example.html cold.html
mdbook build 2>log
grep '1 cached' log
cmp cold.html book/example.html
sed 's/^42$/43/' src/example.md > changed
mv changed src/example.md
if mdbook build 2>log; then exit 1; fi
grep '1 cached' log
grep 'example.md:2: expected' log
echo 'missing_function()' >src/value.pr
if mdbook build 2>log; then exit 1; fi
grep -q 'missing_function' log
