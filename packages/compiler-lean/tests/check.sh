#!/usr/bin/env bash
# Run with the absolute path to a self-hosted Prism executable.
set -euo pipefail
prism=${1:?supply a self-hosted prism executable}
shift
installed=false
handlers_only=false
solver_only=false
for flag in "$@"; do
    case "$flag" in
        --installed) installed=true ;;
        --solver-only) solver_only=true ;;
        --handlers-only) handlers_only=true ;;
        *) echo "Unknown option $flag" >&2; exit 2 ;;
    esac
done
cd "$(dirname "$0")/.."
package=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"$prism" build src/Extract.pr -o "$work/extract"
cp ../../models/lean-toolchain "$work/"
if ! "$handlers_only" || "$solver_only"; then
    (cd "$work" && bash "$package/tests/solver.sh" "$prism" "$package")
fi
if "$solver_only"; then exit 0; fi
cp tests/{HandlerLaws.lean,ObserveHandlers.lean,lakefile.toml} "$work/"
"$prism" dump core --json --opt 0 examples/Handlers.pr > "$work/Handlers.json"
"$prism" dump core --json --opt 0 tests/HandlerRefusals.pr > "$work/HandlerRefusals.json"
(
    cd "$work"
    "$prism" dump core --json --opt 0 "$package/tests/Streams.pr" > Streams.json
    ./extract Streams.json sample pair_sum squares draws cells text_digest raw_digest > Streams.lean
    lean -DwarningAsError=true -o Streams.olean Streams.lean
    # The raw buffer appends 0xff. Exercise block and uneven tree boundaries.
    messages=("" abc "雪")
    for n in 63 64 65 1023 1024 1025 2048 4097; do
        messages+=("$(printf '%0*d' "$n" 0)")
    done
    LEAN_PATH=. lean -DwarningAsError=true --run "$package/tests/StreamLaws.lean" "${messages[@]}" > expected-streams
    grep -q '^af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262 ' expected-streams
    "$prism" dump core --json --opt 0 "$package/tests/Families.pr" > Families.json
    for suite in Runners Memos Rows; do
        "$prism" dump core --json --opt 0 "$package/tests/$suite.pr" > "$suite.json"
        ./extract "$suite.json" observe > "$suite.lean"
        lean -DwarningAsError=true -o "$suite.olean" "$suite.lean"
        LEAN_PATH=. lean -DwarningAsError=true --run "$package/tests/${suite%s}Laws.lean" > "expected-$suite"
    done
    ./extract Families.json observe > Families.lean
    lean -DwarningAsError=true -o Families.olean Families.lean
    LEAN_PATH=. lean -DwarningAsError=true --run "$package/tests/FamilyLaws.lean" > expected-families
    "$prism" dump core --json --opt 0 "$package/tests/Lens.pr" > Lens.json
    ./extract Lens.json focus > Lens.lean
    lean -DwarningAsError=true -o Lens.olean Lens.lean
    LEAN_PATH=. lean -DwarningAsError=true "$package/tests/FocusLaws.lean"
    "$prism" dump core --json --opt 0 "$package/tests/Codecs.pr" > Codecs.json
    ./extract Codecs.json observe > Codecs.lean
    lean -DwarningAsError=true -o Codecs.olean Codecs.lean
    header='"compiler":"test","source":{"text":"λ","digest":"test"}'
    documents=(
        '{"schema":"prism-syntax-tokens-v1",'"$header"',"raw":[],"parse":[],"trivia":[]}'
        '{"schema":"prism-surface-syntax-v2",'"$header"',"items":[]}'
        '{"schema":"prism-syntax-diagnostics-v1",'"$header"',"diagnostics":[]}'
        '{"schema":"prism-resolved-syntax-v2",'"$header"',"functions":[],"bindings":[]}'
        '{"schema":"prism-tc-input-v1","compiler":"test","imports":[],"types":[],"effects":[],"classes":[],"instances":[],"functions":[]}'
        '{"schema":"prism-surface-syntax-v1",'"$header"',"items":[]}'
        '{"schema":"prism-syntax-tokens-v1",'"$header"',"raw":[{}],"parse":[],"trivia":[]}'
        '{"schema":"wrong"}' '{}' '['
    )
    LEAN_PATH=. lean -DwarningAsError=true --run "$package/tests/ObserveCodecs.lean" "${documents[@]}" > expected-codecs
    test "$(wc -l < expected-codecs)" -eq "$((5 * ${#documents[@]}))"
    test "$(grep -c '^prism-' expected-codecs)" -eq 6
    grep -Fxq '$.raw[0]: missing field `kind`' expected-codecs
    handlers=(write_read exchange adjusted update recover scoped_write resume_trace matched forwarded)
    ./extract Handlers.json "${handlers[@]}" > Handlers.lean
    if "$installed"; then
        roots=$(IFS=,; echo "${handlers[*]}")
        "$prism" extract lean "$package/examples/Handlers.pr" "$roots" > Driver.lean
        tail -n +2 Driver.lean | cmp Handlers.lean -
        mv Driver.lean Handlers.lean
    fi
    lake build --wfail HandlerLaws observeHandlers 2>&1 | tee handlers.log
    if grep -Fq sorryAx handlers.log; then exit 1; fi
    ./extract HandlerRefusals.json recursive unsafe_ratio try_callback checked_scalar > Failures.lean
    lean -DwarningAsError=true -o Failures.olean Failures.lean
    LEAN_PATH=. lean -DwarningAsError=true --run "$package/tests/FailureLaws.lean" > expected-failures
    samples=({-8..8} -4611686018427387904 4611686018427387903)
    .lake/build/bin/observeHandlers "${samples[@]}" > expected-handlers
    test "$(wc -l < expected-handlers)" -eq "$((${#samples[@]} ** 2))"
    for route in native native-stack llvm; do
        for mode in default general; do
            echo "Checking handlers on $route ($mode)"
            flags=(--opt 2 --backend "$route")
            if [[ $mode == general ]]; then flags+=(--general); fi
            "$prism" build "$package/examples/Handlers.pr" "${flags[@]}" -o handlers
            ./handlers "${samples[@]}" > observed-handlers
            cmp expected-handlers observed-handlers
            "$prism" build "$package/tests/HandlerRefusals.pr" "${flags[@]}" -o failures
            ./failures > observed-failures
            cmp expected-failures observed-failures
            code=0
            ./failures invalid > observed-failures 2> scalar-err || code=$?
            test "$code" = 1
            cmp expected-failures observed-failures
            grep -Fq 'chr: invalid Unicode scalar value' scalar-err
            "$prism" build "$package/tests/Streams.pr" "${flags[@]}" -o streams
            ./streams "${messages[@]}" > observed-streams
            cmp expected-streams observed-streams
            "$prism" build "$package/tests/Families.pr" "${flags[@]}" -o families
            ./families > observed-families
            cmp expected-families observed-families
            for suite in Runners Memos Rows; do
                "$prism" build "$package/tests/$suite.pr" "${flags[@]}" -o "$suite"
                "./$suite" > "observed-$suite"
                cmp "expected-$suite" "observed-$suite"
            done
            "$prism" build "$package/tests/Codecs.pr" "${flags[@]}" -o codecs
            ./codecs "${documents[@]}" > observed-codecs
            cmp expected-codecs observed-codecs
        done
    done
)
if "$handlers_only"; then exit 0; fi

for file in examples/Lists examples/Structures examples/Probe examples/MapCheck tests/Refuse tests/Callbacks tests/Mutual tests/Primitives tests/Floats tests/Arrays; do
    "$prism" dump core --json --opt 0 "$file.pr" > "$work/${file##*/}.json"
done
"$prism" build tests/Differential.pr -o "$work/compare"
for route in native llvm; do
    "$prism" build examples/Probe.pr --opt 2 --backend "$route" -o "$work/$route"
done
for route in native llvm; do
    "$prism" build tests/Arrays.pr --opt 2 --backend "$route" -o "$work/arrays-$route"
    "$prism" build tests/Floats.pr --opt 2 --backend "$route" -o "$work/floats-$route"
    "$prism" build tests/Primitives.pr --opt 2 --backend "$route" -o "$work/primitives-$route"
    "$prism" build tests/Mutual.pr --opt 2 --backend "$route" -o "$work/mutual-$route"
    "$prism" build tests/Callbacks.pr --opt 2 --backend "$route" -o "$work/callbacks-$route"
done
cp tests/{Laws.lean,MapLaws.lean,Observe.lean,CallbackLaws.lean,MutualLaws.lean,PrimitiveLaws.lean,FloatLaws.lean,ArrayLaws.lean} "$work/"
cp -R src "$work/"
original="$PWD/src/Compiler/Lean/Emit.pr"
cd "$work"
./extract Lists.json recombine > Lists.lean
./extract MapCheck.json Data.Map.map_insert Data.Map.map_lookup > Maps.lean
./extract Structures.json size first_leaf swap_pair keep_left classify singleton box_leaf increment > Structures.lean

# Change every local ID and type variable, reorder roots and repeat one.
sed -E 's/local@([0-9]+)/local@99\1/g; s/"t([0-9]+)"/"t88\1"/g' Structures.json > Renamed.json
./extract Renamed.json increment singleton box_leaf classify keep_left swap_pair first_leaf size size > Again.lean
cmp Structures.lean Again.lean
./extract Lists.json Data.List.append > Append.lean
if grep -Eq 'take|drop|recombine|main' Append.lean; then exit 1; fi
./extract Refuse.json identity_number apply_to report > Pure.lean
./extract MapCheck.json lookup_insert > Lookup.lean
lean -DwarningAsError=true Lookup.lean
./extract Refuse.json again wrong_branch even_test walk safe_ratio > Stops.lean
echo 'example : ¬ PrismExtract.safe_ratio.«#nonzero» 0 := fun h => h 2 rfl' >> Stops.lean
echo 'example : PrismExtract.again 5 1 = .error .exhausted := rfl' >> Stops.lean
echo 'example : PrismExtract.even_test 4 3 = .ok false := rfl' >> Stops.lean
echo 'example : PrismExtract.walk 3 (5, 2) = .ok 7 := rfl' >> Stops.lean
lean -DwarningAsError=true Stops.lean
./extract Arrays.json filled replace shorten observe > Arrays.lean
lean -DwarningAsError=true -o Arrays.olean Arrays.lean
LEAN_PATH=. lean -DwarningAsError=true --run ArrayLaws.lean > array-values
./extract Floats.json arithmetic relations samples dynamic decimal > Floats.lean
lean -DwarningAsError=true -o Floats.olean Floats.lean
decimals=("" " " "." "-." "1." ".5" "-.5E+2" "1.e2" "1e" "-1e+" "1e2x" "1_2"
          "0x10" "-0x1p4" "nan(payload)" "nAn" "+Inf" "-InFiNiTy" "1.2.3" "++1"
          $'\t +6.25\r\n' $'\f-7.25\t' $'\v1' $'\xc2\xa0''1' "-0" "-0e99999" "1e99999" "-1e-99999"
          "0.1" "1e-4" "1e-5" "1e15" "1e16" "9007199254740993" "9007199254740995" "5e-324" "2.4703282292062327e-324"
          "2.4703282292062328e-324" "2.2250738585072014e-308" "1.7976931348623157e308"
          "1.7976931348623159e308" "1.00000000000000011102230246251565404236316680908203125")
LEAN_PATH=. lean -DwarningAsError=true --run FloatLaws.lean "${decimals[@]}" > float-values
test "$(wc -l < float-values)" -eq "$((17 * 17 * 3 + 2 * ${#decimals[@]}))"
./extract Primitives.json signed_order unsigned_order slice_bytes slice_chars decode_bytes valid_bytes single_byte signed_shift unsigned_shift wrap decimal > TextWords.lean
./extract Primitives.json signed_pair unsigned_pair guarded > Divide.lean
lean -DwarningAsError=true -o TextWords.olean TextWords.lean
lean -DwarningAsError=true -o Divide.olean Divide.lean
LEAN_PATH=. lean -DwarningAsError=true --run PrimitiveLaws.lean > primitive-values
./extract Mutual.json size > Trees.lean
./extract Mutual.json count_forest size > TreesAgain.lean
cmp Trees.lean TreesAgain.lean
./extract Mutual.json measure > Measure.lean
lean -DwarningAsError=true -o Trees.olean Trees.lean
lean -DwarningAsError=true -o Measure.olean Measure.lean
LEAN_PATH=. lean -DwarningAsError=true --run MutualLaws.lean > mutual-values
./extract Callbacks.json transform text signed > Callbacks.lean
./extract Callbacks.json read_at countdown > Bounded.lean
lean -DwarningAsError=true -o Callbacks.olean Callbacks.lean
lean -DwarningAsError=true -o Bounded.olean Bounded.lean
LEAN_PATH=. lean -DwarningAsError=true --run CallbackLaws.lean > callback-values
for route in native llvm; do
    "./arrays-$route" > observed
    cmp array-values observed
    for invalid in length negative past empty; do
        code=0
        "./arrays-$route" "$invalid" > observed 2> err || code=$?
        test "$code" = 1
        test ! -s observed
        grep -Fxq 'fatal: array index out of bounds' err
    done
    "./floats-$route" "${decimals[@]}" | python3 "$package/tests/float_bits.py" > observed
    cmp float-values observed
    "./primitives-$route" > observed
    cmp primitive-values observed
    "./mutual-$route" > observed
    cmp mutual-values observed
    "./callbacks-$route" > observed
    cmp callback-values observed
done
roots=(Lists.recombine Structures.size Structures.singleton Structures.first_leaf
       Structures.classify Structures.swap_pair Structures.keep_left Structures.increment Structures.box_leaf)
./extract Probe.json "${roots[@]}" > Subject.lean
"$prism" --version
lean --version
if "$installed"; then
    "$prism" extract lean "$package/examples/Lists.pr" recombine > Driver.lean
    tail -n +2 Driver.lean | cmp Lists.lean -
    mv Driver.lean Lists.lean
    "$prism" extract lean "$package/examples/MapCheck.pr" Data.Map.map_lookup,Data.Map.map_insert \
        --json --out Driver.lean > report.json
    tail -n +2 Driver.lean | cmp Maps.lean -
    jq -j .module report.json | cmp Driver.lean -
    jq -e '.report as $r | ($r == (.module | split("\n")[0] | ltrimstr("-- ") | fromjson))
        and ($r.leanChecked == false) and ($r.axiomReplacements == [])
        and ($r.definitions | contains(["Data.Map.map_lookup","Data.Map.map_insert",
            "Data.Map.insert_path","Data.Map.rebuild_insert","Data.Map.balance_by"]))
        and ($r.translator == "compiler-lean/1") and ($r.target == "Lean 4.37.0 / Init")
        and ([$r.bodyBlake3, $r.coreBlake3] | all(test("^[0-9a-f]{64}$")))' report.json
    jq .report report.json
    if "$prism" extract lean "$package/tests/Refuse.pr" keep_nest --out Driver.lean > out 2> err; then
        exit 1
    fi
    test ! -s out
    grep -F 'non-uniform recursive datatype' err
    jq -j .module report.json | cmp Driver.lean -
    mv Driver.lean Maps.lean
fi
lake build --wfail 2>&1 | tee proofs.log
if grep -Fq sorryAx proofs.log; then exit 1; fi
observer=.lake/build/bin/observe
for route in native llvm; do
    echo "Checking $route"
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
sed 's/"Control.Fresh.fresh","Control.Fresh.Fresh"/"Control.Fresh.fresh","IO"/' Runners.json > WrongFresh.json
refuses WrongFresh.json observe 'unsupported request Control.Fresh.fresh for IO'
sed 's/"rng_rand","Random"/"rng_rand","IO"/' Streams.json > WrongRandom.json
refuses WrongRandom.json sample 'unsupported request rng_rand for IO'
./extract Handlers.json replace > Replace.lean
lean -DwarningAsError=true Replace.lean
sed 's/"Syntax.Codec.Error.fail_decode","Syntax.Codec.Error.Decode"/"Syntax.Codec.Error.fail_decode","IO"/' Codecs.json > WrongDecode.json
refuses WrongDecode.json observe 'unsupported request Syntax.Codec.Error.fail_decode for IO'
sed 's/"fail","Fail"/"fail","IO"/' Handlers.json > WrongFail.json
refuses WrongFail.json checked 'undeclared Fail operation'
refuses HandlerRefusals.json mixed 'effect IO'
refuses HandlerRefusals.json twice 'multishot resumption'
refuses HandlerRefusals.json cleanup 'handler cleanup is unsupported'
sed 's/"Control.State.get","Control.State.State"/"Control.State.get","IO"/' Handlers.json > WrongEffect.json
refuses WrongEffect.json write_read 'unsupported handler operation Control.State.get for IO'
refuses Refuse.json nonuniform 'non-uniform recursive datatype LeftSide'
refuses Refuse.json keep_nest 'non-uniform recursive datatype'
refuses Callbacks.json noisy 'effect IO'
refuses Refuse.json main 'main: effect IO'
refuses Lists.json missing 'missing: missing definition'
sed 's/prism.typed-core/prism.unknown/' Lists.json > Unknown.json
refuses Unknown.json recombine 'unknown typed Core schema'
sed 's/"Data.List.append"/"bad»name"/g' Lists.json > Invalid.json
refuses Invalid.json recombine 'unsupported identifier'
# Only the private datatype separator is special. Neither side can
# introduce Lean syntax, empty components or a second separator.
for bad in 'Data.Map@bad»name' 'Data.Map@' 'Data.Map@@Path' 'Data..Map@Path' 'Data.Map@A.B'; do
    sed "s/Data[.]Map@InsertPath/$bad/g" MapCheck.json > InvalidPath.json
    refuses InvalidPath.json Data.Map.map_insert 'unsupported identifier'
done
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
