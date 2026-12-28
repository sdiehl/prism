# Called by just bootstrap with a cleared environment and fixed toolchain.
set -euo pipefail
umask 022
compiler=$1
checkout=$2
bridge="$PWD/$checkout/target/release/examples/core-native"
case "$compiler" in
    /*) ;;
    *) compiler="$PWD/$compiler" ;;
esac

mkdir -p target
work=$(mktemp -d "$PWD/target/bootstrap.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
out="$work/results"
# The native metadata records the command spelling. Expose only the selected
# compiler, under its basename, without inheriting the caller’s search path.
mkdir "$out" "$work/bin"
cc=${PRISM_CC##*/}
ln -s "$PRISM_CC" "$work/bin/$cc"
export PATH="$work/bin:$PATH" PRISM_CC="$cc"

# Only the compiler executable crosses from one working tree to the next.
for stage in 1 2; do
    tree="$work/build$stage"
    mkdir -p "$tree/home" "$tree/tmp"
    cp -R src prism.pr prism.lock vendor "$tree/"
    cp tests/differential/CoreWire.pr "$tree/src/"
    cp -R "$checkout/lib" "$tree/lib"
    (
        cd "$tree"
        export HOME="$tree/home" TMPDIR="$tree/tmp"
        if [[ $stage == 1 ]]; then
            "$compiler" src/Main.pr -o "$out/stage1"
        fi
        for entry in Main CoreWire; do
            report="$out/$entry.stage$stage"
            "$out/stage$stage" coverage --lib lib "src/$entry.pr" > "$report"
            if [[ $stage == 2 ]]; then
                cmp "$out/$entry.stage1" "$report"
                tail -1 "$report"
            fi
        done
        "$out/stage$stage" core --lib lib src/Main.pr > "$out/stage$stage.json"
        if [[ $stage == 2 ]]; then
            cmp "$out/stage1.json" "$out/stage2.json"
            echo "Stages 1 and 2 emitted identical Typed Core"
        fi
        "$bridge" "$out/stage$((stage + 1))" < "$out/stage$stage.json"
    )
done
cmp "$out/stage2" "$out/stage3"
echo "Stages 2 and 3 are byte-identical"
mkdir -p target/bootstrap
mv "$out"/* target/bootstrap/
