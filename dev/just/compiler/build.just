# Validate the installed release and all offline inputs.
[group('build')]
stage0:
    python3 scripts/successor.py stamp src/Stage0.pr
    python3 scripts/seed.py "{{compiler}}"

# Build the frontend with the stage-zero compiler.
[group('build')]
build: stage0
    mkdir -p target
    PRISM_SCC_BACKEND={{backend}} "{{compiler}}" src/Main.pr -o target/prism-in-prism

# The bridge consumes only a verified interchange document. Nightly CI checks
# out the reference; locally, place the pinned Rust release at ../prism.
[group('build')]
core-backend:
    test -f ../prism/Cargo.toml || { echo "core-backend requires the optional v0.39.0 Rust reference at ../prism" >&2; exit 1; }
    cd ../prism && cargo build --locked --release --features native --example core-native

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
