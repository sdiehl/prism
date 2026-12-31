#!/bin/bash
# Package a working source tree, including the generated compiler version.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd -P)
if [[ $# != 1 || -e "$1" ]]; then
    echo "usage: $0 NEW_ARCHIVE.tar.gz" >&2
    exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/prism-in-prism"
(
    cd "$repo"
    COPYFILE_DISABLE=1 tar --exclude=__pycache__ --exclude='*.pyc' -cf - \
      README.md bootstrap.json prism-version compiler-version prism.pr prism.lock justfile vendor/*.bundle \
      single terminal vendor/linenoise vendor/release vendor/seed.tar.gz vendor/prism_runtime.wasm vendor/int_to_float.inc tests fixtures scripts assets benches
) | tar -xf - -C "$work/prism-in-prism"
cp "$repo/../LICENSE" "$work/prism-in-prism/LICENSE"
# The compiler shares Lean extraction modules with packages/compiler-lean.
# Materialize source links while the checkout is still available.
cp -RL "$repo/src" "$work/prism-in-prism/src"
# The justfile imports its recipes from the checkout root.
mkdir -p "$work/dev/just"
cp -R "$repo/../dev/just/compiler" "$work/dev/just/compiler"
python3 -B "$work/prism-in-prism/scripts/successor.py" stamp "$work/prism-in-prism/src/Stage0.pr"
COPYFILE_DISABLE=1 tar -czf "$1" -C "$work" prism-in-prism dev
