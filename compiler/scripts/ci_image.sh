#!/usr/bin/env bash
# Job outputs travel separately from the tarball. Verify before extracting
# anything, including on a partial retry that reuses an earlier attempt.
set -euo pipefail
action=${1:?pack or restore}
kind=${2:?image name}
archive="$kind.tar"
shift 2

case "$action" in
  pack)
    COPYFILE_DISABLE=1 tar -cf "$archive" -- "$@"
    ;;
  restore)
    : "${EXPECTED_SHA256:?missing producer digest}"
    ;;
  *) exit 2 ;;
esac

digest=$(shasum -a 256 "$archive" | cut -d' ' -f1)
if [[ $action == pack ]]; then
  echo "sha256=$digest" >> "$GITHUB_OUTPUT"
elif [[ $digest != "$EXPECTED_SHA256" ]]; then
  echo "Wrong $archive digest. Expected $EXPECTED_SHA256, got $digest" >&2
  exit 1
else
  tar -xf "$archive"
fi
printf '%s %s at %s on %s/%s, SHA-256 %s\n\n' \
  "$action" "$kind" "$GITHUB_SHA" "$RUNNER_OS" "$RUNNER_ARCH" "$digest" >> "$GITHUB_STEP_SUMMARY"
