#!/bin/sh
# Map changed files to the just gate targets that must run. Each path class
# selects the local gates it can affect, and any unknown path is treated as a
# compiler change. Every gate is reported as run or skipped, with the path or
# the reason that decided it, so a skip is never silent.
#
# A compiler change runs the cached sentinel gate here. The cold full matrix
# belongs to CI; --full runs it locally instead.
#
# Usage: gate-route.sh [--print] [--full] [--diff REF] [PATH...]
#   PATH...     route these paths as-is (for exercising the table directly)
#   --diff REF  route `git diff --name-only REF` plus untracked files
#   --print     print the selected just targets, one per line, without running
#   --full      run the cold full gate where the sentinel gate would run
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

# Path classes, most demanding first. Anything compiled into the compiler or
# feeding an oracle corpus is a compiler change: every native gate is affected.
# Unknown paths fall through to that class on purpose. Each class remembers the
# first path that selected it.
full=""
docs=""
tooling=""
n=0

classify() {
    case "$1" in
        src/*|crates/*|packages/*|bin/*|lib/*|runtime/*|tests/*|examples/*|*.pr|Cargo.toml|Cargo.lock|build.rs|justfile|just/*)
            full="${full:-$1}"
            ;;
        docs/*|web/*|*.md)
            docs="${docs:-$1}"
            ;;
        scripts/*|.github/*|packaging/*|syntax/*|.gitignore|LICENSE*)
            tooling="${tooling:-$1}"
            ;;
        *)
            full="${full:-$1}"
            ;;
    esac
}

old_ifs=$IFS
IFS='
'
for p in $paths; do
    if [ -n "$p" ]; then
        classify "$p"
        n=$((n + 1))
    fi
done
IFS=$old_ifs

if [ "$n" -eq 0 ]; then
    echo "gate-route: no changed files; nothing to run"
    exit 0
fi

targets=""
echo "gate-route: $n changed path(s)" >&2

choose() {
    targets="$targets $1"
    printf '  run   %-13s %s\n' "$1" "$2" >&2
}

skip() {
    printf '  skip  %-13s %s\n' "$1" "$2" >&2
}

no_compiler="no compiler, library, runtime, test, or example path changed"

# `gate-dev` already checks Rust formatting, and both compiler gates subsume
# its test targets.
if [ -n "$full" ]; then
    choose fmt-check "$full"
    choose fmt-examples "$full"
    if [ "$cold" -eq 1 ]; then
        skip gate-dev "covered by gate"
        skip gate-fast "replaced by gate (--full)"
        choose gate "$full"
    else
        skip gate-dev "covered by gate-fast"
        choose gate-fast "$full"
        skip gate "the cold full matrix runs in CI; --full runs it here"
    fi
else
    if [ -n "$tooling" ]; then
        skip fmt-check "covered by gate-dev"
        choose gate-dev "$tooling"
    else
        choose fmt-check "$docs"
        skip gate-dev "no script, workflow, packaging, or editor path changed"
    fi
    if [ -n "$docs" ]; then
        choose fmt-examples "$docs"
    else
        skip fmt-examples "no documentation path changed"
    fi
    skip gate-fast "$no_compiler"
    skip gate "$no_compiler"
fi

if [ "$print_only" -eq 1 ]; then
    for t in $targets; do
        echo "$t"
    done
    exit 0
fi
for t in $targets; do
    echo "gate-route: running just $t" >&2
    just "$t"
done
