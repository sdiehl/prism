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

# Challenge checked reuse against a pinned predecessor, with offline recovery by default.
[group('bootstrap')]
[positional-arguments]
qualify-reuse previous sha256 output *options:
    python3 scripts/qualify_reuse.py "$@"
