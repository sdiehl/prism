#!/bin/sh
set -eu

prism=${PRISM:-prism}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
root=$(cd "$(dirname "$0")/../../.." && pwd)
package=$root/packages/compiler-reference

# The standalone tool needs only the standard library. Also run its evaluator
# after the real desugarer, without making the compiler a package dependency.
cp -R "$package/src" "$tmp/src"
cp "$package/tests/Expanded.pr" "$tmp/src/"
for dir in Common Desugar Frontend; do
    ln -s "$root/compiler/src/$dir" "$tmp/src/$dir"
done
"$prism" build "$package/src/Main.pr" --backend-opt 0 -o "$tmp/reference"
"$prism" build "$tmp/src/Expanded.pr" --backend-opt 0 -o "$tmp/expanded"

programs=$root/tests/cases/run
tier=$root/tests/fixtures/tier_cross
cleanup=$root/tests/fixtures/language/finally
for file in "$tier/signed_zero.pr" \
            "$tier/masked_ask.pr" "$tier/masked_resume.pr" \
            "$tier/abort_after_resume.pr" "$tier/stored_resume_consumer.pr" \
            "$tier/instance_scope.pr" "$programs/mask.pr" \
            "$programs/handler_partial_forward.pr" "$programs/handler_funval.pr" \
            "$programs/named_handlers.pr" "$programs/handler_implicit_return.pr" \
            "$cleanup/delayed.pr" "$cleanup/catcher_aborts.pr" "$cleanup/reentered_many.pr" \
            "$programs/classes.pr" "$programs/class_named.pr" \
            "$programs/class_context.pr" "$programs/class_effects.pr" \
            "$programs/num_float_ieee.pr" "$programs/param_patterns.pr" \
            "$programs/guards.pr" "$programs/nested_patterns.pr" \
            "$programs/record_pattern_rest.pr" "$programs/shadowed_field_binder.pr" \
            "$programs/shadow_prelude.pr" "$programs/block_match.pr" \
            "$package"/tests/cases/*.pr; do
    echo "checking ${file##*/}"
    "$tmp/reference" "$file" > "$tmp/expected"
    "$tmp/expanded" "$file" > "$tmp/expanded.out"
    diff -u "$tmp/expected" "$tmp/expanded.out"
    "$prism" exec interpret --live "$file" > "$tmp/core"
    diff -u "$tmp/expected" "$tmp/core"
    "$prism" run --general --opt 2 --backend-opt 0 "$file" > "$tmp/general"
    diff -u "$tmp/expected" "$tmp/general"
done

# Refusals must never fall back to compiled execution or swallow earlier output.
printf 'started\n' > "$tmp/before"
check_stop() {
    status=0
    "$tmp/reference" "$package/tests/controls/$1.pr" 100 > "$tmp/out" 2> "$tmp/err" || status=$?
    test "$status" = "$2"
    grep -q "^$3" "$tmp/err"
    diff -u "$tmp/before" "$tmp/out"
}
check_stop limit 3 "step budget exhausted"
check_stop unsupported 2 "unsupported:"
check_stop fault 1 "failed: division by zero"
check_stop unhandled 1 "failed: unhandled Ask.ask"
check_stop ambiguous 2 "unsupported: ambiguous instance for Rank"
