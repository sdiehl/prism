#!/usr/bin/env bash
# Compile the worker once, then use the same image for the book's typed examples.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
export PRISM_DOC_COMPILER="${PRISM_DOC_COMPILER:-$root/compiler}"
export PRISM_DOC_IMAGE="${PRISM_DOC_IMAGE:-$PRISM_DOC_COMPILER/target/standalone}"
export PRISM_MDBOOK_STRICT=1
if [[ ! -x "$PRISM_DOC_IMAGE/bin/frontend" ]]; then
    echo "Build the docs compiler with just standalone in $PRISM_DOC_COMPILER or set PRISM_DOC_IMAGE." >&2
    exit 1
fi
export PRISM_DOC_REFERENCE="$root/target/reference"
reference=(python3 "$PRISM_DOC_COMPILER/scripts/reference.py" --frontend "$PRISM_DOC_IMAGE/bin/frontend" --lib lib)
if [[ ${1:-build} != index && ${1:-build} != web ]]; then
    python3 compiler/tests/grammar.py "$PRISM_DOC_IMAGE/bin/frontend"
    python3 docs/scripts/core-examples.py "$PRISM_DOC_IMAGE/bin/frontend"
    python3 compiler/tests/book_cli.py "$PRISM_DOC_IMAGE/bin/prism"
fi
case ${1:-build} in
    index) exec "${reference[@]}" --index web/public/stdlib-index.json ;;
    check) "${reference[@]}" --out "$PRISM_DOC_REFERENCE/stdlib"
           exec mdbook build docs ;;
    serve|build|web) ;;
    *) echo "usage: $0 [build|serve|check|index|web]" >&2; exit 2 ;;
esac
"${reference[@]}" --out "$PRISM_DOC_REFERENCE/stdlib" --index web/public/stdlib-index.json
python3 "$PRISM_DOC_COMPILER/scripts/browser.py" "$PRISM_DOC_IMAGE" docs/src --packages packages --lib lib
(cd web && pnpm install --frozen-lockfile && pnpm run build)
# Remove legacy worker files and stale hashed chunks from previous builds.
rm -f docs/src/pkg/{prism.js,prism_bg.wasm,warm.js,worker.js}
if [[ ${1:-build} == web ]]; then
    cp -R docs/src/pkg web/dist/
    # The standalone preview serves all entry points from the same directory.
    for page in index.html viewer.html debug.html; do
        sed 's|href="../play/"|href="./"|g; s|href="../viewer/"|href="./viewer.html"|g; s|href="../debug/"|href="./debug.html"|g' \
            "web/dist/$page" > "web/dist/$page.tmp"
        mv "web/dist/$page.tmp" "web/dist/$page"
    done
    exit 0
fi
rm -rf docs/src/play/assets
mkdir -p docs/src/play
cp web/dist/index.html web/dist/prism.png docs/src/play/
cp -R web/dist/assets docs/src/play/
# Share the playground's assets across all three tools.
for tool in viewer debug; do
    mkdir -p "docs/src/$tool"
    sed 's|\./assets/|../play/assets/|g' "web/dist/$tool.html" > "docs/src/$tool/index.html"
    cp web/dist/prism.png "docs/src/$tool/"
done
cp web/dist/stdlib-index.json docs/src/viewer/
if [[ ${1:-build} == serve ]]; then
    exec mdbook serve docs --open
fi
mdbook build docs
