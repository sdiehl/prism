# Apply the candidate compiler's default lint policy to the same sources as CI.
lint image="target/standalone":
    "{{absolute_path(image)}}/bin/prism" lint compiler/src compiler/scripts/Ambient.pr compiler/scripts/BootstrapInputs.pr lib/std packages

# Check store compatibility, effect contracts and both compiler entry points.
compiler-smoke image="target/standalone":
    python3 scripts/compiler_smoke.py "{{absolute_path(image)}}/bin/prism"

test image="target/standalone":
    python3 compiler/tests/faults.py "{{absolute_path(image)}}"
    python3 compiler/tests/library_cases.py "{{absolute_path(image)}}" --source
    python3 compiler/tests/commands.py "{{absolute_path(image)}}"
    PRISM_HOST="{{absolute_path(image)}}/bin/prism" python3 scripts/behavior.py --group execution --opt 2

# Check unoptimized typed Core in Lean against both optimized LLVM routes.
lean-oracle image="target/standalone" cases="256":
    cd models && lake build --wfail
    bash packages/compiler-lean/tests/check.sh "{{absolute_path(image)}}/bin/prism" --installed
    python3 models/verify_contracts.py "{{absolute_path(image)}}/bin/prism" --report target/contract-proofs.json
    python3 models/verify_scheduled.py "{{absolute_path(image)}}/bin/prism" --report target/scheduled.json
    python3 models/verify_rewrites.py "{{absolute_path(image)}}/bin/prism" --report target/core-rewrites.json
    python3 packages/compiler-specialize/tests/certificates.py "{{absolute_path(image)}}/bin/prism"
    python3 models/compare.py --prism "{{absolute_path(image)}}/bin/prism" --cases "{{cases}}"

# Generate two guest compilers and check their residual programs.
futamura image="target/standalone" *options:
    python3 packages/compiler-specialize/projections/verify.py "{{absolute_path(image)}}/bin/prism" {{options}}
