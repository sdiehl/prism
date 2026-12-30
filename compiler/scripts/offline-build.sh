#!/usr/bin/env bash
# Rehearse the release from just a predecessor and a source archive. The build
# runs without network access. On hosted Linux only namespace setup needs sudo.
set -euo pipefail
if [[ $# -lt 3 || $# -gt 4 || -e "$3" || ( $# == 4 && "${4:-}" != --split ) ]]; then
    echo "usage: $0 ARCHIVE PREVIOUS NEW_DIRECTORY [--split]" >&2
    exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/tools"
cp -R "$2" "$work/previous"
tar -xzf "$1" -C "$work"
for name in ld as xcrun dsymutil llvm-ar ar strip; do
    if tool=$(command -v "$name"); then
        ln -s "$tool" "$work/tools/$name"
    fi
done
cc=$(command -v "${PRISM_CC:-clang}")
python=$(command -v python3)
clean=(/usr/bin/env -i HOME="$work" TMPDIR="$work" LC_ALL=C TZ=UTC PATH="$work/tools" PRISM_CC="$cc")
case $(uname -s) in
    Darwin)
        isolate=("${clean[@]}" /usr/bin/sandbox-exec -D "CHECKOUT=$(cd "$(dirname "$0")/.." && pwd -P)" -p '
          (version 1)
          (allow default)
          (deny network*)
          (deny file-read* (subpath (param "CHECKOUT")))
          (deny process-exec (regex #"/(rustc|rustup|cargo)$"))')
        ;;
    Linux)
        if [[ ${GITHUB_ACTIONS:-} == true ]]; then
            isolate=(sudo -n unshare --net -- setpriv --reuid="$(id -u)" --regid="$(id -g)" --init-groups "${clean[@]}")
        else
            isolate=(unshare --user --map-root-user --net -- "${clean[@]}")
        fi
        ;;
    *) echo "unsupported build host" >&2; exit 2 ;;
esac
(
    cd "$work/prism-in-prism"
    # Clang probes its diagnostic descriptor. Give it a pipe even if the
    # caller redirected output to a file under the excluded checkout.
    "${isolate[@]}" "$python" -B scripts/successor.py build "$work/previous" "$work/image" "${@:4}" 2>&1 | cat
)
mkdir -p "$(dirname "$3")"
mv "$work/image" "$3"
