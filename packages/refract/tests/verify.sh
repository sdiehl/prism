#!/usr/bin/env bash
# Regenerate the committed parsers and compare. Refract's own parser is one of
# them, so this is also the self-hosting check.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
prism=${PRISM:-prism}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$prism" build "$root/src/Main.pr" -o "$tmp/refract"
for name in Grammar:Parser Example/Calc Example/Template Example/Outline \
    Prism/Lexer Prism/Grammar:Prism/Parser; do
    "$tmp/refract" "$root/src/Refract/${name%%:*}.lr" "$tmp/out.pr"
    "$prism" fmt "$tmp/out.pr"
    cmp "$tmp/out.pr" "$root/src/Refract/${name##*:}.pr"
done
echo 'generated parsers are up to date'
