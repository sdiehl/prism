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
