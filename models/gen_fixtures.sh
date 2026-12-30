#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
(cd models && lake build --wfail)
exec python3 models/compare.py --refresh "$@"
