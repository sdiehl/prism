#!/usr/bin/env bash
# Assemble the book and editor with the self-hosted browser compiler.
# Usage: docs/scripts/build-site.sh [output-dir]   (default: ./public)
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$root"
out="${1:-$root/public}"

docs/scripts/build-book.sh

# The book includes all web entry points and their shared assets.
rm -rf "$out"
mkdir -p "$out"
cp -R docs/book/. "$out/"
cp web/dist/prism.png "$out/"

# The unverified semantics sketch is generated from its tracked Typst source
# straight into the Pages artifact. The PDF is never committed.
typst compile --root "$root" \
  models/semantics/semantics.typ "$out/semantics.pdf"

# The shell installer, served at /install.sh for `curl ... | sh`, and the
# released-version manifest prismup reads at /versions.txt.
cp -f scripts/install.sh "$out/install.sh"
cp -f scripts/versions.txt "$out/versions.txt"

echo "Site assembled at $out with the book, playground, code viewer and debugger"
