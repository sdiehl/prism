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

# Check arena allocation, promotion and cleanup with the installed compiler.
[group('installed')]
[positional-arguments]
arena *options:
    python3 tests/arena.py "{{compiler}}" "$@"

# Check cell layout and use, region lifetime, both exits and release balance.
[group('installed')]
arena-check:
    #!/usr/bin/env bash
    set -eu
    for suite in verification/RegionLaws verification/LoweredLaws machine/VerifyLaws; do
        "{{compiler}}" test "tests/$suite.pr" --opt 2 --backend-opt 0
    done
    for backend in llvm native native-stack; do
        python3 tests/arena.py "{{compiler}}" --backend "$backend"
        python3 tests/arena.py "{{compiler}}" --backend "$backend" --general
    done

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

# Exercise the installed evaluator, diagnostics, documentation and solver (requires Z3).
[group('installed')]
handover-test image="target/standalone":
    python3 tests/diagnostics.py "{{image}}"
    python3 tests/console.py "{{image}}"
    python3 tests/execution_control.py "{{image}}"
    python3 tests/cli_parity.py "{{image}}"
    python3 tests/doc_examples.py "{{image}}"
    python3 tests/grammar.py "{{image}}/bin/frontend"
    python3 tests/book_cli.py "{{image}}/bin/prism"
    python3 tests/verify.py "{{image}}"

# Compare installed command snapshots and audit successful executions.
[group('installed')]
surface image="target/standalone":
    mkdir -p target
    "{{compiler}}" tests/surface/Surface.pr -o target/surface-check
    target/surface-check "$(cd "{{image}}" && pwd)" "$(command -v "{{compiler}}")"
