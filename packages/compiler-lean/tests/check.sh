#!/usr/bin/env bash
# Run with the absolute path to a self-hosted Prism executable.
set -euo pipefail
prism=${1:?supply a self-hosted prism executable}
cd "$(dirname "$0")/.."
package=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"$prism" build src/Extract.pr -o "$work/extract"
for file in examples/Lists examples/Structures examples/Probe examples/MapCheck examples/Handlers tests/HandlerRefusals tests/Refuse; do
    "$prism" dump core --json --opt 0 "$file.pr" > "$work/${file##*/}.json"
done
"$prism" build tests/Differential.pr -o "$work/compare"
for route in native llvm; do
    "$prism" build examples/Handlers.pr --opt 2 --backend "$route" -o "$work/handlers-$route"
    "$prism" build examples/Probe.pr --opt 2 --backend "$route" -o "$work/$route"
done
cp tests/{Laws.lean,MapLaws.lean,HandlerLaws.lean,ObserveHandlers.lean,Observe.lean,lakefile.toml} ../../models/lean-toolchain "$work/"
cp -R src "$work/"
original="$PWD/src/Compiler/Lean/Emit.pr"
cd "$work"
./extract Handlers.json write_read exchange adjusted update recover > Handlers.lean
./extract Lists.json recombine > Lists.lean
./extract MapCheck.json Data.Map.map_insert Data.Map.map_lookup > Maps.lean
./extract Structures.json size first_leaf swap_pair keep_left classify singleton box_leaf increment > Structures.lean

# Change every local ID and type variable, reorder roots and repeat one.
sed -E 's/local@([0-9]+)/local@99\1/g; s/"t([0-9]+)"/"t88\1"/g' Structures.json > Renamed.json
./extract Renamed.json increment singleton box_leaf classify keep_left swap_pair first_leaf size size > Again.lean
cmp Structures.lean Again.lean
./extract Lists.json Data.List.append > Append.lean
if grep -Eq 'take|drop|recombine|main' Append.lean; then exit 1; fi
./extract Refuse.json identity_number > Pure.lean
roots=(Lists.recombine Structures.size Structures.singleton Structures.first_leaf
       Structures.classify Structures.swap_pair Structures.keep_left Structures.increment Structures.box_leaf)
./extract Probe.json "${roots[@]}" > Subject.lean
"$prism" --version
lean --version
if [[ ${2:-} == --installed ]]; then
    # Have the downstream proofs import the installed driver's exact output.
    "$prism" extract lean "$package/examples/Handlers.pr" write_read,exchange,adjusted,update,recover > Driver.lean
    tail -n +2 Driver.lean | cmp Handlers.lean -
    mv Driver.lean Handlers.lean
    "$prism" extract lean "$package/examples/Lists.pr" recombine > Driver.lean
    tail -n +2 Driver.lean | cmp Lists.lean -
    mv Driver.lean Lists.lean
    "$prism" extract lean "$package/examples/MapCheck.pr" Data.Map.map_lookup,Data.Map.map_insert \
        --json --out Driver.lean > report.json
    tail -n +2 Driver.lean | cmp Maps.lean -
    jq -j .module report.json | cmp Driver.lean -
    jq -e '.report as $r | ($r == (.module | split("\n")[0] | ltrimstr("-- ") | fromjson))
        and ($r.leanChecked == false) and ($r.axiomReplacements == [])
        and ($r.definitions | contains(["Data.Map.map_lookup","Data.Map.map_insert","Data.Map.map_balance"]))
        and ($r.translator == "compiler-lean/1") and ($r.target == "Lean 4.31.0 / Init")
        and ([$r.bodyBlake3, $r.coreBlake3] | all(test("^[0-9a-f]{64}$")))' report.json
    jq .report report.json
    if "$prism" extract lean "$package/tests/Refuse.pr" safe_ratio --out Driver.lean > out 2> err; then
        exit 1
    fi
    test ! -s out
    grep -F 'divide: Div can fault' err
    jq -j .module report.json | cmp Driver.lean -
    mv Driver.lean Maps.lean
fi
lake build --wfail 2>&1 | tee proofs.log
if grep -Fq sorryAx proofs.log; then exit 1; fi
observer=.lake/build/bin/observe
samples=({-8..8} -4611686018427387904 4611686018427387903)
.lake/build/bin/observeHandlers "${samples[@]}" > expected-handlers
test "$(wc -l < expected-handlers)" -eq "$((${#samples[@]} ** 2))"
for route in native llvm; do
    echo "Checking $route"
    "./handlers-$route" "${samples[@]}" > observed-handlers
    cmp expected-handlers observed-handlers
    ./compare "./$route" "$observer"
done

refuses() {
    if ./extract "$1" "$2" > out 2> err; then
        echo "Unexpected acceptance of $2" >&2
        exit 1
    fi
    test ! -s out
    grep -F -- "$3" err
}
refuses Handlers.json replace 'replace: effect Control.State.State'
refuses Handlers.json checked 'checked: effect Fail'
refuses HandlerRefusals.json twice 'multishot resumption'
refuses HandlerRefusals.json recursive 'recursive handler call to again'
refuses HandlerRefusals.json cleanup 'handler cleanup is unsupported'
refuses HandlerRefusals.json unsafe_ratio "unsafe handler primitive Div"
sed 's/"Control.State.get","Control.State.State"/"Control.State.get","IO"/' Handlers.json > WrongEffect.json
refuses WrongEffect.json write_read 'unsupported handler operation Control.State.get for IO'
refuses MapCheck.json lookup_insert 'lookup_insert: unsupported value Thunk'
refuses Refuse.json keep_nest 'non-uniform recursive datatype'
refuses Refuse.json main 'main: effect IO'
refuses Refuse.json apply_to 'apply_to: higher-order'
refuses Refuse.json again 'again: recursive calls'
refuses Refuse.json wrong_branch 'wrong_branch: recursive calls'
refuses Refuse.json even_test 'mutually recursive'
refuses Refuse.json safe_ratio 'divide: Div can fault'
refuses Refuse.json report 'report: unsupported type'
refuses Lists.json missing 'missing: missing definition'
sed 's/prism.typed-core/prism.unknown/' Lists.json > Unknown.json
refuses Unknown.json recombine 'unknown typed Core schema'
sed 's/"Data.List.append"/"bad»name"/g' Lists.json > Invalid.json
refuses Invalid.json recombine 'unsupported identifier'
sed 's/"Identity"/"Unknown"/g' Lists.json > Malformed.json
refuses Malformed.json recombine 'expected Identity'

# Only complete, replayable disagreements may stand in for a wrong translation.
for runner in /usr/bin/false /usr/bin/true; do
    code=0
    ./compare ./native "$runner" 2> err || code=$?
    test "$code" = 2
done

# Change one emitter rule at a time in the private build tree. Require the
# mutated extractor and its output to compile before testing the witness.
mutant() {
    sed "$1" "$original" > src/Compiler/Lean/Emit.pr
    "$prism" build src/Extract.pr -o mutant
    ./mutant Probe.json "${roots[@]}" > Subject.lean
    lake build --wfail observe
    local code=0
    ./compare ./native "$observer" 2> err || code=$?
    cat err
    test "$code" = 10
    grep -Fq "Reduced $2 input '$3'" err
    grep -Fq 'inconclusive=0 exhausted=false' err
    ./native "$3" > expected
    "$observer" "$3" > observed
    if cmp -s expected observed; then exit 1; fi
}
mutant 's/("Add", "+")/("Add", "-")/' size '0 0'
mutant 's/("Le", "≤")/("Le", "<")/' take '0 0'
mutant 's/("Lt", "<")/("Lt", ">")/' classify '-1'
mutant 's/import Data.List (append,/import Data.List (reverse, append,/;s/ctor_name(owner, key) :: names/ctor_name(owner, key) :: reverse(names)/' first_leaf '0 -1'
