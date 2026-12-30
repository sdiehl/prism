#!/bin/sh
# Run the installed successor suite on any change. --full adds the
# complete fixture inventory, execution matrix and generated properties.
# Usage: gate-route.sh [--print] [--full] [--diff REF] [PATH...]
#   PATH...     route these paths as-is (for exercising the table directly)
#   --diff REF  route `git diff --name-only REF` plus untracked files
#   --print     print the selected gates, one per line, without running
#   --full      run the complete behavior suite after the smoke tests
# With no PATHs and no --diff, defaults to --diff HEAD.

set -eu

print_only=0
cold=0
ref=""
paths=""

while [ $# -gt 0 ]; do
    case "$1" in
        --print)
            print_only=1
            ;;
        --full)
            cold=1
            ;;
        --diff)
            shift
            if [ $# -eq 0 ]; then
                echo "gate-route: --diff needs a ref" >&2
                exit 2
            fi
            ref="$1"
            ;;
        -h|--help)
            echo "usage: gate-route.sh [--print] [--full] [--diff REF] [PATH...]"
            exit 0
            ;;
        *)
            paths="$paths$1
"
            ;;
    esac
    shift
done

if [ -z "$paths" ] && [ -z "$ref" ]; then
    ref=HEAD
fi
if [ -n "$ref" ]; then
    paths="$paths$(git diff --name-only "$ref" --)
$(git ls-files --others --exclude-standard)
"
fi

if [ -z "$paths" ]; then
    echo "gate-route: no changed files; nothing to run"
    exit 0
fi
if [ "$print_only" -eq 1 ]; then
    echo test
    if [ "$cold" -eq 1 ]; then echo 'python3 scripts/behavior.py --full'; fi
    exit 0
fi
image=${PRISM_IMAGE:-target/standalone}
just test "$image"
if [ "$cold" -eq 1 ]; then
    PRISM_HOST="$image/bin/prism" python3 scripts/behavior.py --full
fi
