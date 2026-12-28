#!/usr/bin/env bash
# mdBook starts this process in the book root after expanding includes.
set -euo pipefail
root=$(cd "$(dirname "$(realpath "$0")")/../.." && pwd)
compiler=${PRISM_DOC_COMPILER:-"$root/compiler"}
image=${PRISM_DOC_IMAGE:-"$compiler/target/standalone"}
# Match the sources used by reference.py and the browser, including edits
# made after the compiler was built. Leave the cached toolchain untouched.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
image=$(cd "$image" && pwd)
ln -s "$image/bin" "$work/bin"
ln -s "$image/runtime" "$work/runtime"
mkdir "$work/lib"
ln -s "$root/lib/std" "$work/lib/std"
ln -s "$root/lib/prelude.pr" "$work/lib/prelude.pr"
ln -s "$image/lib/packages" "$work/lib/packages"
cache=()
if [[ ${PRISM_DOC_CACHE:-} != off ]]; then
    cache=(--cache "${PRISM_DOC_CACHE:-$root/target/doc-cache}")
fi
python3 "$compiler/scripts/doc_examples.py" --mdbook --image "$work" \
    "${cache[@]}" --jobs "${PRISM_DOC_JOBS:-4}" --timeout "${PRISM_DOC_TIMEOUT:-30}" "$@"
