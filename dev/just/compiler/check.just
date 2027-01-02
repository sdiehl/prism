# Check that compiler sources are formatted.
[group('check')]
fmt-check: stage0
    "{{compiler}}" fmt --check src

# Lint with a host that knows Project.License. The stage-zero compiler predates it.
[group('check')]
lint driver=(env("PRISM_HOST", "prism")): stage0
    "{{driver}}" lint src

# Check all compiler unit tests with the installed self-hosted runner.
[group('check')]
[positional-arguments]
self-test driver=(env("PRISM_HOST", "target/single/prism")) batch="12":
    python3 scripts/successor_tests.py "$1" 1 1 --profile --batch-size "$2"

# Reuse linked test batches locally while running every case.
[group('check')]
[positional-arguments]
warm-test driver=(env("PRISM_HOST", "target/single/prism")) batch="12":
    python3 scripts/successor_tests.py "$1" 1 1 --profile --batch-size "$2" --reuse-tests target/test-executables

# Run the unit tests, then compare the frontend with the reference compiler.
[group('check')]
test: build
    "{{compiler}}" test --fail-if-no-tests
    python3 tests/differential/compare.py "{{compiler}}"

# Compare compiler-authored definitions across modules by namespace digest.
[group('check')]
dupes: stage0
    python3 tests/differential/test_dupes.py "{{compiler}}"
    python3 scripts/legacy.py "{{compiler}}" duplicates

# Rank exact, alpha-equivalent and near matches for manual review.
[group('check')]
[positional-arguments]
clones limit="50" *kind:
    mkdir -p target
    "{{compiler}}" ../packages/compiler-clones/src/Main.pr -o target/compiler-clones
    target/compiler-clones src 12 "$@"

# Show only groups that differ in local binder spelling.
[group('check')]
alpha: (clones "10000" "alpha")
