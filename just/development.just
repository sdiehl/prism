# Build the debug binary.
[group('build')]
build:
    cargo build

# Build the optimized binary.
[group('build')]
build-release:
    cargo build --release

# Run the Prism CLI through Cargo.
[group('build')]
prism *ARGS:
    cargo run -- {{ ARGS }}

# Run a Prism source file.
[group('build')]
run FILE:
    cargo run -- run "{{ FILE }}"

# Check a Prism source file.
[group('build')]
check FILE:
    cargo run -- check "{{ FILE }}"

# Run the Prism-written checker from live compiler-owned package sources. The
# release binary avoids making workbench execution pay debug-interpreter cost.
[group('development')]
tc +FILES: build-release
    PRISM_TOOL_PACKAGES_ROOT=packages ./target/release/prism bootstrap check {{ FILES }} --json

# Report all checker gaps and exit nonzero until every source agrees.
[group('development')]
tc-coverage: build-release
    @python3 scripts/bootstrap_coverage.py

# Run the full test suite with compact output.
[group('development')]
t:
    PRISM_COMPILER_CACHE=0 cargo nextest run --all
    PRISM_COMPILER_CACHE=0 cargo test --workspace --doc

# Run tests without optimization, for stepping through the compiler in a debugger.
[group('development')]
t-unoptimized *ARGS:
    PRISM_COMPILER_CACHE=0 cargo nextest run --cargo-profile dev {{ ARGS }}

# Run one test target or filter with compact output.
[group('development')]
t1 FILTER:
    python3 scripts/dev_tasks.py test "{{ FILTER }}"

# Regenerate snapshots, optionally matching FILTER.
[group('development')]
snap FILTER="":
    python3 scripts/dev_tasks.py snapshots "{{ FILTER }}"

# Review pending snapshots interactively.
[group('development')]
review:
    cargo insta review

# Check the byte-exact checked-HIR fixtures.
[group('development')]
hir-check:
    PRISM_COMPILER_CACHE=0 cargo test --test compiler hir_fixture_goldens_hold

# Accept reviewed checked-HIR fixture changes.
[group('development')]
hir-accept:
    PRISM_COMPILER_CACHE=0 PRISM_ACCEPT_HIR_FIXTURES=1 cargo test --test compiler hir_fixture_goldens_hold
    git status --short tests/fixtures/hir

# Format Prism source files in place; defaults to the whole tree.
[group('development')]
fmtw *FILES:
    cargo run --quiet -- fmt {{ FILES }}

# Build and show diagnostics only.
[group('development')]
b:
    python3 scripts/dev_tasks.py build

# Check all targets and show diagnostics only.
[group('development')]
c:
    python3 scripts/dev_tasks.py check all

# Check the compiler middle end and show diagnostics only.
[group('development')]
ccore:
    python3 scripts/dev_tasks.py check core

# Check surface syntax and show diagnostics only.
[group('development')]
csyn:
    python3 scripts/dev_tasks.py check syntax

# Run compile-time benchmarks; pass Criterion flags after `--`.
[group('benchmarks')]
bench *ARGS:
    cargo bench --bench compile -- {{ ARGS }}

# Replay a native Prism dead-let sweep on captured typed simplifier inputs.
[group('benchmarks')]
coreprobe: build-release
    PRISM_COMPILER_CACHE=0 target/release/prism benches/coreprobe.pr -o target/coreprobe
    cargo test --release -p prism-compiler --lib native_core_probe -- --ignored --nocapture

# Measure Prism lexer throughput and peak memory.
[group('benchmarks')]
lexperf *ARGS: build-release
    ./scripts/lexperf.py {{ ARGS }}

# Compile and run one source file as a native-code smoke test.
[group('development')]
smoke1 FILE:
    python3 scripts/dev_tasks.py smoke "{{ FILE }}"

# Run every example with the debug binary.
[group('development')]
smoke: build
    ./target/debug/prism run --examples

# Measure native syntax, checker and typed rewrite workloads.
[group('benchmarks')]
bootstrap-perf *ARGS:
    python3 scripts/bootstrap_perf.py {{ ARGS }}

# Compare full source-to-report timings on isolated cold and warm stores.
[group('benchmarks')]
bootstrap-e2e *ARGS: build-release
    python3 scripts/bootstrap_e2e.py {{ ARGS }}

# Recompile sentinel sources with distinct preceding requests.
[group('gates')]
bootstrap-history:
    PRISM_COMPILER_CACHE=0 PRISM_SENTINEL_CORPUS=1 cargo test --release --test differential corpus_dump_history -- --ignored

# Compare native token and AST artifacts in two clean worker sessions.
[group('gates')]
bootstrap-shadow *ARGS: build-release
    python3 scripts/bootstrap_shadow.py {{ ARGS }}

# Rebuild the syntax worker using its own verified native token streams.
[group('gates')]
bootstrap-build: build-release
    python3 scripts/bootstrap_mixed.py build

# Compare the rebuilt worker to the pinned build and Rust oracle.
[group('gates')]
bootstrap-compare:
    python3 scripts/bootstrap_mixed.py compare

# Compile current Prism compiler sources with the pinned previous release.
[group('gates')]
bootstrap-check:
    python3 scripts/bootstrap_check.py
