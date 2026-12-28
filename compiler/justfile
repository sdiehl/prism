checkout := "../prism"
compiler := env("PRISM", `command -v prism || echo prism`)
backend := env("PRISM_SCC_BACKEND", "1")

# Tools built in the sibling checkout, and the image made by just standalone.
reference := checkout + "/target/release/prism"
bridge := checkout + "/target/release/examples/core-native"
host := "${PRISM_HOST:-target/standalone/bin/prism}"
regression := "python3 scripts/regression.py"

# List the recipes by group.
[private]
default:
    @just --list

# ---------------------------------------------------------------------------
# Build
# ---------------------------------------------------------------------------

# Validate the installed release and all offline inputs.
[group('build')]
stage0:
    #!/usr/bin/env bash
    set -euo pipefail
    stamp=$("{{compiler}}" --version)
    if [[ ! "$stamp" =~ ^prism[[:space:]][0-9]+\.[0-9]+\.[0-9]+$ ]]; then
        echo "Invalid Prism version: $stamp" >&2
        exit 1
    fi
    expected=$(cat prism-version)
    if [[ "$stamp" != "prism $expected" ]]; then
        echo "Expected prism $expected, got $stamp" >&2
        exit 1
    fi
    python3 scripts/successor.py stamp src/Stage0.pr
    python3 scripts/seed.py "{{compiler}}"
    echo "Stage 0: {{compiler}} ($stamp)"

# Build the frontend with the stage-zero compiler.
[group('build')]
build: stage0
    mkdir -p target
    PRISM_SCC_BACKEND={{backend}} "{{compiler}}" src/Main.pr -o target/prism-in-prism

# The native bridge consumes only a verified interchange document.
[group('build')]
core-backend:
    cd "{{checkout}}" && cargo build --locked --release --example core-native

[private]
parity-tools:
    cd "{{checkout}}" && cargo build --locked --release --bin prism --example core-native

# Build the Prism driver, the frontend it calls and the C runtime.
[group('build')]
native-tools: stage0
    python3 scripts/runtime.py
    python3 scripts/build.py

# Build an offline toolchain in a new directory. It can be moved as a unit.
[group('build')]
[positional-arguments]
standalone prefix="target/standalone": stage0
    PRISM="{{compiler}}" python3 scripts/distribution.py "$1"

# Compile one program through the frontend and the reference bridge.
[group('build')]
native source output: build core-backend
    #!/usr/bin/env bash
    set -euo pipefail
    target/prism-in-prism core --lib "{{checkout}}/lib" "{{source}}" | "{{bridge}}" "{{output}}"

# Compile with the already-built Prism tools. Keep intermediate files beside output.
[group('build')]
native-prism source output:
    PRISM_FRONTEND="$PWD/target/prism-in-prism" target/native/driver build "{{source}}" "{{checkout}}/lib" target/native/runtime-libs "{{output}}" "${PRISM_CC:-clang}" -O2

# ---------------------------------------------------------------------------
# Source checks
# ---------------------------------------------------------------------------

# Check that compiler sources are formatted.
[group('check')]
fmt-check: stage0
    "{{compiler}}" fmt --check src

# Check compiler sources, including the generated stage-zero version.
[group('check')]
lint: stage0
    "{{compiler}}" lint src

# Check all compiler unit tests with the installed self-hosted runner.
[group('check')]
[positional-arguments]
self-test driver=(env("PRISM_HOST", "target/single/prism")) batch="12":
    python3 scripts/successor_tests.py "$1" 1 1 --profile --batch-size "$2"

# Run the unit tests, then compare the frontend with the reference compiler.
[group('check')]
test: build
    "{{compiler}}" test --fail-if-no-tests
    python3 tests/differential/compare.py "{{compiler}}"

# Compare compiler-authored definitions across modules by namespace digest.
[group('check')]
dupes: stage0
    python3 tests/differential/test_dupes.py "{{compiler}}"
    python3 tests/differential/dupes.py "{{compiler}}"

# Rank exact, alpha-equivalent and near matches for manual review.
[group('check')]
[positional-arguments]
clones limit="50":
    mkdir -p target
    "{{compiler}}" "{{checkout}}/packages/compiler-clones/src/Main.pr" -o target/compiler-clones
    target/compiler-clones src 12 "$1"

# Show only groups that differ in local binder spelling.
[group('check')]
alpha:
    #!/usr/bin/env bash
    set -euo pipefail
    just clones 10000 | awk '/^(alpha|exact|near) / { keep = $1 == "alpha" } keep'

# ---------------------------------------------------------------------------
# Comparisons with the reference compiler
# ---------------------------------------------------------------------------

# Compare the built frontend with the Rust library from the same checkout.
[group('reference')]
schemes:
    python3 scripts/store_tags.py --check
    python3 tests/differential/structured.py "{{compiler}}"

# Report code and location gaps separately from the elaboration verdict gate.
[group('reference')]
diagnostic-audit:
    python3 tests/differential/diagnostic_audit.py

# Compare specification witnesses or pass --all for the runnable corpus.
[group('reference')]
parity *flags: parity-tools
    python3 tests/differential/parity.py "{{reference}}" {{flags}}

# Exercise colliding declarations and imports before and after diagnostic pruning.
[group('reference')]
module-campaign *flags: build parity-tools
    python3 tests/differential/modules.py "{{reference}}" {{flags}}

# Measure the library, examples and program corpus of the checkout, build every
# program both ways, and hold each entry to the table. `--write` rewrites it.
[group('reference')]
corpus *flags: build core-backend
    python3 tests/differential/corpus.py "{{compiler}}" "{{bridge}}" {{flags}}

# A file the reference rejects must not elaborate; the table only shrinks.
[group('reference')]
rejection *flags: build
    python3 tests/differential/rejection.py "{{compiler}}" {{flags}}

# Run the frontend on sources alone, link its output and compare every case.
[group('reference')]
core-test: build core-backend
    python3 tests/differential/core.py "{{compiler}}" "{{bridge}}"

# Reuse built tools. Select fixtures, core, effects, link, order, names or .pr paths.
[group('reference')]
[positional-arguments]
differential *cases:
    python3 tests/differential/core.py "{{compiler}}" "{{bridge}}" --focus "$@"

# Run every optimizer stage through the Rust verifier and the native bridge.
[group('reference')]
optimizer-check *flags: build core-backend
    python3 tests/optimizer/check.py {{flags}}

# Compare the Prism emitter with the reference backend on captured programs.
[group('reference')]
backend-check *flags: stage0
    python3 tests/backend/check.py {{flags}}

# ---------------------------------------------------------------------------
# Lowering and ownership
# ---------------------------------------------------------------------------

# Compare the Prism ABI to the reference compiler and run the native suite.
[group('lowering')]
native-check: native-tools
    python3 tests/lowering/check_passes.py
    python3 tests/lowering/abi.py
    python3 tests/lowering/test.py --suite

# Compare every ownership convention on both lowering routes.
[group('lowering')]
ownership-check: native-tools
    python3 benches/test_bootstrap_sites.py
    python3 tests/lowering/check_passes.py
    python3 tests/lowering/test.py --suite --ownership-matrix
    python3 tests/lowering/check_probes.py

# Pass one or more saved .lowered files after native-tools.
[group('lowering')]
ownership-profile +captures:
    python3 benches/ownership.py {{captures}}

# ---------------------------------------------------------------------------
# Machine backend
# ---------------------------------------------------------------------------

# Run the machine backend's encoder, printer and verifier tests.
[group('machine')]
machine-test: stage0
    #!/usr/bin/env bash
    set -euo pipefail
    for file in tests/machine/*.pr; do "{{compiler}}" test "$file"; done

# Hold all three code generators to the same output on every core fixture.
[group('machine')]
backends *cases:
    python3 tests/differential/backends.py "{{host}}" {{cases}}

# Run a hand-built module, then deep recursion in a Node worker and any browsers given.
[group('machine')]
[positional-arguments]
wasm-test *browsers:
    mkdir -p target
    "{{host}}" build tests/wasm/Handbuilt.pr -o target/handbuilt
    target/handbuilt target/handbuilt.wasm
    node tests/wasm/handbuilt.mjs target/handbuilt.wasm
    python3 scripts/wasm_stack.py "{{host}}" "$(dirname "{{host}}")/../runtime" "$@"

# Rebuild the vendored wasm runtime, or compare it with its sources: --check.
[group('machine')]
wasm-runtime *flags:
    python3 scripts/wasm.py {{flags}}

# On macOS arm64. Pass --keep DIR to bundle the Linux programs with a run.sh.
# Cross-compile with `prism build --target`, then run x86-64 under Rosetta.
[group('machine')]
[positional-arguments]
cross-check image="target/standalone" *options:
    python3 tests/cross.py "$@"

# Move a closure over loopback between two copies of the same executable.
[group('machine')]
[positional-arguments]
teleport-tcp *flags:
    python3 tests/differential/teleport_tcp.py "{{host}}" "$@"

# Rebuild the compiler with itself through the native backend on a frozen copy.
[group('machine')]
native-fixed-point *flags: stage0
    PRISM="{{compiler}}" python3 scripts/native_fixed_point.py {{flags}}

# ---------------------------------------------------------------------------
# Comparisons with the installed image made by just standalone
# ---------------------------------------------------------------------------

# Compare execution using the installed image made by just standalone.
[group('installed')]
[positional-arguments]
diff file:
    {{regression}} "{{compiler}}" run "$1" 0

# Print the smallest reproducer found and save its replay record.
[group('installed')]
[positional-arguments]
reduce file budget="48":
    {{regression}} "{{compiler}}" run "$1" "$2"

# Replay every saved reduction in the differential corpus.
[group('installed')]
replay:
    {{regression}} "{{compiler}}" replay

# Compare execution of the cross-tier and numeric fixtures.
[group('installed')]
sweep:
    {{regression}} "{{compiler}}" sweep

# Compare the interpreter, LLVM and both native backends on the tracked corpus.
[group('installed')]
[positional-arguments]
routes *options:
    {{regression}} "{{compiler}}" routes "$@"

# Compare reference execution with default and general effect lowering.
[group('installed')]
effect-routes:
    {{regression}} "{{compiler}}" effects

# Both compilers must build the tools, agree on the scan and pass the same corpus.
[group('installed')]
dogfood:
    {{regression}} "{{compiler}}" dogfood

# Compare generated programs, count of them from one seed.
[group('installed')]
[positional-arguments]
fuzz count="100" seed="1":
    {{regression}} "{{compiler}}" generate "$1" "$2"

# Compare literal mutations of one program within a budget.
[group('installed')]
[positional-arguments]
mutate file budget="12":
    {{regression}} "{{compiler}}" mutate "$1" "$2"

# Compare generated programs, then mutations of four terminating fixtures.
[group('installed')]
[positional-arguments]
campaign seed="1" count="100":
    {{regression}} "{{compiler}}" campaign "$1" "$2"

# Use a fresh directory. Keep both raw modules and every observation.
# Pass --alpha for generated multi-module shadowing and capture controls.
[group('installed')]
matrix output *cases:
    python3 scripts/native_matrix.py "{{compiler}}" "{{host}}" "{{output}}" {{cases}}

# Inventory printed LLVM differences in a matrix directory.
[group('installed')]
llvm-audit output:
    python3 scripts/llvm_audit.py "{{compiler}}" "{{output}}"

# Replay trusted matrix pairs with one runtime and report RC traffic as JSON.
[group('installed')]
rc-audit output runtime="target/standalone/runtime":
    python3 benches/rc_audit.py "{{output}}" "{{runtime}}"

# Check optimizer fixtures across routes, then compare LLVM and runtime costs.
[group('installed')]
optimizer-lab output *flags:
    python3 benches/optimizer_lab.py "{{compiler}}" "{{host}}" "{{output}}" {{flags}}

# Replay trusted optimizer receipts with the original tools or --repair.
[group('installed')]
optimizer-replay file *flags:
    python3 scripts/qualification.py "{{compiler}}" "{{host}}" target/optimizer-replay "{{file}}" {{flags}}

# ---------------------------------------------------------------------------
# Bootstrap and release
# ---------------------------------------------------------------------------

# Rebuild the frontend twice from its own verified Core.
[group('bootstrap')]
bootstrap: stage0 core-backend
    #!/usr/bin/env bash
    set -euo pipefail
    cc=$(command -v "${PRISM_CC:-clang}")
    [[ "$cc" = /* ]] || cc="$PWD/$cc"
    env -i PATH=/usr/bin:/bin LC_ALL=C TZ=UTC PRISM_CC="$cc" \
        PRISM_SCC_BACKEND="{{backend}}" /bin/bash scripts/bootstrap.sh \
        "{{compiler}}" "{{checkout}}"

# Rebuild the native compiler twice without the Rust Core bridge.
[group('bootstrap')]
native-bootstrap: native-tools
    python3 scripts/native_bootstrap.py

# Build from an installed Prism image and pinned local sources.
[group('bootstrap')]
[positional-arguments]
successor previous prefix="target/successor":
    python3 scripts/successor.py build "$1" "$2"

# Accept a split installation or a standalone compiler file as the seed.
[group('bootstrap')]
[positional-arguments]
single-successor previous prefix="target/single-successor":
    python3 scripts/successor.py build --single "$1" "$2"

# Check one commit in an exported tree and record the verdict.
[group('bootstrap')]
candidate *args:
    python3 scripts/candidate.py {{args}}

# ---------------------------------------------------------------------------
# Measurement
# ---------------------------------------------------------------------------

# Run after just build and just schemes. Select rust, stage1, incremental, frontend or all.
[group('measure')]
benchmark phase="frontend" runs="3":
    PRISM_SCC_BACKEND={{backend}} python3 benches/bootstrap.py "{{phase}}" --runs "{{runs}}"

# Record cold builds, warm edits, program output and raw LLVM differences.
[group('measure')]
scoreboard *args: stage0
    PRISM="{{compiler}}" python3 benches/scoreboard.py {{args}}

# Compare clean compiler rebuilds across LLVM and both native allocators.
[group('measure')]
[positional-arguments]
compiler-scoreboard image output *args:
    python3 benches/compiler_scoreboard.py "$@"

# Attribute native driver instructions and cell requests on Darwin arm64.
[group('measure')]
[positional-arguments]
native-profile scoreboard runtime output *args:
    python3 benches/native_profile.py "$@"

# Build one relocatable executable using an existing bootstrap image.
[group('build')]
[positional-arguments]
single-binary image="target/standalone" output="target/single/prism" *flags:
    python3 scripts/single_binary.py "$@"

# Reproduce the split bootstrap and unified executable, retaining release symbols.
[group('build')]
[positional-arguments]
release-image image="target/standalone" qualification="target/llvm-o2" output="target/release-image":
    python3 scripts/qualify_successor.py "$1" "$2" --levels 2 --backend-opt 2
    python3 scripts/release_image.py "$2" "$3"
    python3 scripts/archive.py "$3/image" "$3/dist"

# Exercise the installed evaluator, diagnostics, documentation and solver (requires Z3).
handover-test image="target/standalone":
    python3 tests/diagnostics.py "{{image}}"
    python3 tests/console.py "{{image}}"
    python3 tests/execution_control.py "{{image}}"
    python3 tests/cli_parity.py "{{image}}"
    python3 tests/doc_examples.py "{{image}}"
    python3 tests/verify.py "{{image}}"

# Compare installed command snapshots and audit successful executions.
surface image="target/standalone":
    mkdir -p target
    "{{compiler}}" tests/surface/Surface.pr -o target/surface-check
    target/surface-check "$(cd "{{image}}" && pwd)" "$(command -v "{{compiler}}")"

# Compare seeds on the same frontend and driver, then run both installations.
[group('measure')]
assembly *args: stage0
    PRISM="{{compiler}}" python3 benches/assembly.py {{args}}

# Measure clean rebuilds of both tools from a frozen stage-two directory.
[group('measure')]
native-rebuild stage2 runs="5" opt="0" *args:
    python3 scripts/rebuild.py "{{stage2}}" --runs "{{runs}}" --opt "{{opt}}" {{args}}

# Attribute allocations in the installed native compiler on a frozen input.
[group('measure')]
bootstrap-sites stage2 *args:
    python3 benches/bootstrap_sites.py "{{stage2}}" {{args}}

# Reproduce a frontend allocation finding with four installed queries.
[group('measure')]
rebuild-evidence baseline image out *args:
    python3 benches/rebuild_evidence.py "{{baseline}}" "{{image}}" "{{out}}" {{args}}
