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

# Bound the code emitted for wide tuple matches and check their clause order.
[group('machine')]
match-growth:
    python3 tests/match_growth.py "{{host}}"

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

# Compare both RISC-V allocators against the host using --runner, or just link.
[group('machine')]
[positional-arguments]
riscv-check image *options:
    image="$1"; shift; python3 tests/machine/riscv.py "$image/bin/prism" "$@"
