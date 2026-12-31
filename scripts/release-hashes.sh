#!/usr/bin/env bash
# SHA256SUMS over every asset in the target dir, then one release Merkle root
# (sha256 of the sorted manifest). Verify with `sha256sum -c SHA256SUMS`.
set -euo pipefail
dir="${1:-dist}"
cd "$dir"
# Bash expands the glob in locale order. Keep it identical on macOS and Linux.
export LC_ALL=C
: > SHA256SUMS
for f in *; do
  case "$f" in SHA256SUMS|release-merkle-root.txt|*.sha256) continue ;; esac
  if [[ -f "$f" ]]; then
    sha256sum -- "$f" >> SHA256SUMS
  fi
done
[[ -s SHA256SUMS ]] || { echo "No release assets to checksum" >&2; exit 1; }
cat SHA256SUMS
root="$(sha256sum SHA256SUMS | awk '{print $1}')"
printf '%s\n' "$root" > release-merkle-root.txt
echo "release Merkle root: $root"
