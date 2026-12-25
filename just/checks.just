# The cap keeps one red test from cancelling the rest of an hour-long suite,
# while still stopping a wholesale break early.
# Run nextest and doctests.
[group('tests')]
test:
    PRISM_COMPILER_CACHE=0 cargo nextest run --all --max-fail 10
    PRISM_COMPILER_CACHE=0 cargo test --workspace --doc

# Run the native parity tests.
[group('tests')]
parity:
    PRISM_COMPILER_CACHE=0 cargo test --test native parity::

# Run the live generated parser-mutation parity gate.
[group('tests')]
parser-mutation:
    PRISM_COMPILER_CACHE=0 cargo test --test compiler parser_parity::parity_generated_mutation_lanes -- --exact

# Compare the corpus across all optimizer configurations.
[group('tests')]
opt-equiv *FLAGS:
    PRISM_COMPILER_CACHE=0 PRISM_CORE_LINT=1 PRISM_QUIET=1 cargo test {{ FLAGS }} --test differential gate::optimizer_configurations_have_identical_observation_traces -- --exact

# Compare the corpus across lowered Core at each optimization level.
[group('tests')]
tier-equiv *FLAGS:
    PRISM_COMPILER_CACHE=0 PRISM_CORE_LINT=1 PRISM_QUIET=1 cargo test {{ FLAGS }} --test differential tier_gate::tier_configurations_have_identical_observation_traces -- --exact

# Run native performance gates.
[group('tests')]
perf:
    PRISM_COMPILER_CACHE=0 cargo test --test native perf_gate::

# Run snapshot tests.
[group('tests')]
snapshots:
    cargo test --test snapshots

# Format Rust sources.
[group('quality')]
fmt:
    cargo fmt --all
    python3 scripts/dev_tasks.py format-justfiles

# Check Rust formatting.
[group('quality')]
fmt-check:
    cargo fmt --all --check
    python3 scripts/dev_tasks.py format-justfiles --check

# Lint the workspace with warnings denied.
[group('quality')]
clippy:
    cargo clippy --workspace --all-targets -- -D warnings

# Check native, wasm, MLIR, and mimalloc configurations.
[group('quality')]
feature-matrix:
    cargo check --all-targets -p prism -p prism-compiler -p prism-cli
    cargo clippy --no-default-features --features project -p prism -p prism-compiler -p prism-cli --lib -- -D warnings
    cargo clippy --no-default-features --features wasm -p prism -p prism-compiler --target wasm32-unknown-unknown --lib -- -D warnings
    # cargo check omits cfg(test), so compile the wasm lib test harness too.
    cargo test --no-default-features --features wasm --target wasm32-unknown-unknown --lib --no-run
    cargo check --features mlir
    cargo check --features mimalloc

# Fail when tracked files changed during a test run.
[group('quality')]
no-drift:
    git diff --exit-code
    git diff --cached --exit-code

[private]
_gate *FLAGS:
    python3 scripts/gate.py oracles {{ FLAGS }}

# Run the authoritative release-profile correctness gate.
[group('gates')]
gate:
    @just _gate --release
    @just opt-equiv --release
    @just tier-equiv --release

# Run the correctness gate in the debug profile.
[group('gates')]
gate-debug:
    @just _gate

# Run the cached release gate on the sentinel corpus; use gate for the full matrix.
[group('gates')]
gate-fast:
    @PRISM_GATE_CACHE=1 PRISM_SENTINEL_CORPUS=1 just _gate --release

# Run the fast development subset of the correctness gate.
[group('gates')]
gate-dev:
    python3 scripts/gate.py development

# Add a deterministic native parity slice to gate-dev.
[group('gates')]
gate-dev-native: gate-dev
    python3 scripts/gate.py native-slice

# Choose gates from changed paths and report each one run or skipped; `--full` runs the cold gate.
[group('gates')]
gate-routed REF="HEAD" *FLAGS:
    ./scripts/gate-route.sh {{ FLAGS }} --diff "{{ REF }}"

# Check formatting of every Prism example.
[group('quality')]
fmt-examples: build-release
    ./target/release/prism fmt --check

# Strictly validate the package world.
[group('quality')]
package-world: build-release
    ./target/release/prism pkg check-world packages --strict --strict-usage

# Judge the stdlib and packages against the house style rules, then report the
# examples advisory-only (their count, never a failure).
[group('quality')]
lint: build-release
    #!/usr/bin/env bash
    set -euo pipefail
    ./target/release/prism lint lib/std packages
    ./target/release/prism lint --advisory examples | tail -n 1

# Mirror the complete CI check set locally.
[group('gates')]
ci: fmt-check clippy stack-check stub-check test-programs doc-check feature-matrix test fmt-examples package-world lint artifacts-check

# Check embedded Prism inputs and the scanner's regression cases.
[group('quality')]
test-programs:
    python3 -m unittest scripts/test_bisect_passes.py
    python3 scripts/test_check_test_programs.py
    python3 scripts/check_test_programs.py

# Reject placeholder markers in production sources.
[group('quality')]
stub-check:
    python3 scripts/check_stubs.py

# Build workspace documentation with warnings denied.
[group('quality')]
doc-check:
    RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --workspace --quiet

# Check every late pass on every standard library module and example.
[group('tests')]
verify-opt: build-release
    python3 scripts/verify-opt.py

# Check worker stack sizes and remaining stack growth sites.
[group('quality')]
stack-check:
    python3 scripts/check_stack.py

# Check tracked Rust sources against the reviewed line budgets.
[group('quality')]
budget:
    python3 scripts/line_budget.py

# Lower Rust line budgets to match the current tree.
[group('quality')]
budget-ratchet:
    python3 scripts/line_budget.py --ratchet
