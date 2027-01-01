#!/usr/bin/env bash
# Run in a fresh directory from check.sh. The copied production sources
# retain their module names. Only the entry point is a test fixture.
set -euo pipefail
prism=$1
package=$2
models="$package/../../models"
source_root="$package/../../compiler/src"
mkdir -p src-probe/Infer src-probe/Core
cp "$source_root/Core/Unboxed.pr" src-probe/Core/
cp "$source_root/Infer/IntegerRange.pr" src-probe/Infer/
cp "$source_root/Solve.pr" "$package/tests/SolverProbe.pr" src-probe/
entry=src-probe/SolverProbe.pr

"$prism" dump core --json --opt 0 "$entry" > Solver.json
# A matching operation name under another effect must still be refused.
sed 's/"Solve.tc_abort","Solve.TcFail"/"Solve.tc_abort","IO"/' Solver.json > WrongOwner.json
if ./extract WrongOwner.json Solve.tc_fail > wrong.lean 2> wrong.err; then
    echo "Accepted tc_abort under the wrong effect" >&2
    exit 1
fi
test ! -s wrong.lean
grep -Fq 'unsupported request Solve.tc_abort for IO' wrong.err
(cd "$models" && lake --wfail build Tc)
export LEAN_PATH=".:$models/.lake/build/lib/lean"
check() {
    local module=$1
    shift
    ./extract Solver.json "$@" > "$module.lean"
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
}
prove() {
    lean -DwarningAsError=true -R "$package/tests" -o "$1.olean" "$package/tests/$1.lean"
}
# Separate modules keep the generated result types independent. For
# instance, the occurs check has no solver requests in its own closure.
check Ranges Infer.IntegerRange.fits_signed Infer.IntegerRange.fits_unsigned Infer.IntegerRange.fits_immediate
prove RangeLaws
check Occurs Solve.occurs_v Solve.free_ty_metas_v
prove OccursLaws
prove FreeLaws
check Substitution Solve.apply_v
prove SubstitutionLaws
check Zonk Solve.unify_v Solve.unify_row Solve.run_tc Solve.merge_sol
prove ZonkLaws
prove ForestLaws
prove UnifyLaws
prove PageLaws
prove NoReturn
prove HandlerProof
prove MixedStorage
prove RequestScope
prove ClosedRows
prove RowScope
prove RowCollector
prove RowFrame
prove RowSplit
prove RowAssignment
prove OpenRows
prove OpenProduction
prove SolverAudit

roots=()
while read -r name; do roots+=("Solve.$name"); done < <(
    sed -nE 's/^pub fn ([a-zA-Z0-9_]+)\(.*/\1/p' src-probe/Solve.pr
)
if (( ${#roots[@]} < 48 )); then
    echo "Expected at least 48 public solver functions, found ${#roots[@]}" >&2
    exit 1
fi
echo "Checking ${#roots[@]} production solver functions"
check AllSolver observe "${roots[@]}"
lean -DwarningAsError=true --run "$package/tests/SolverCases.lean" > expected-solver
for backend in native llvm; do
    for mode in default general; do
        flags=(--opt 2 --backend "$backend")
        if [[ $mode == general ]]; then flags+=(--general); fi
        "$prism" build "$entry" "${flags[@]}" -o solver
        ./solver > observed-solver
        cmp expected-solver observed-solver
    done
done
