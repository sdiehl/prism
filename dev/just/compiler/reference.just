# Compare the built frontend with the reference compiler.
[group('reference')]
schemes:
    python3 scripts/store_tags.py --check
    python3 tests/differential/structured.py "{{compiler}}"

# Report code and location gaps separately from the elaboration verdict gate.
[group('reference')]
diagnostic-audit:
    python3 tests/differential/diagnostic_audit.py

# A file the reference rejects must not elaborate; the table only shrinks.
[group('reference')]
rejection *flags: build
    python3 tests/differential/rejection.py "{{compiler}}" {{flags}}

# Run every optimizer stage through the Rust verifier and the native bridge.
[group('reference')]
optimizer-check *flags: build core-backend
    python3 tests/optimizer/check.py {{flags}}

# Compare the Prism emitter with the reference backend on captured programs.
[group('reference')]
backend-check *flags: stage0
    python3 tests/backend/check.py {{flags}}
