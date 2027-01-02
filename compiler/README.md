<p align="center">
  <img src="assets/prism-in-prism.png" alt="prism-in-prism" width="180" height="180">
</p>

<h1 align="center">prism-in-prism</h1>

A [Prism](https://github.com/sdiehl/prism) compiler written in Prism.

For agent changes to Prism source and tests, [edit the graph and project the reviewed change](../docs/src/tutorial/projects-identity.md#edit-the-graph-and-update-the-working-tree). Only edit Prism source directly to repair the graph tools when they block the change.

## Bootstrap

Requires Clang, ar, just and Python 3.11+ on macOS arm64 or Linux arm64/x86-64.

```sh
python3 scripts/published_seed.py target/previous  # Verify the published Snowdrop archive
python3 scripts/successor.py build target/previous target/standalone --split
just single-binary                               # Link target/single/prism, one relocatable file
```

The installed library, runtime and package lock come from `vendor/release/`. The original `vendor/seed.tar.gz` and `prism.lock` stay pinned for recovery and comparisons with v0.39.0.

To reproduce the release inputs from this checkout, choose a fresh output directory and run

```sh
python3 scripts/inputs.py target/standalone/bin/prism .. target/rebuilt-inputs --check-release
python3 tests/library_cases.py target/standalone --source
```

The second command runs the same examples against the installed compiler and the development sources.

After a library change, use `--refresh-release` in place of `--check-release` to update the bundles and both compiler pins together. Rerun the check in a fresh directory.

## Stages

- **Stage 0** is the published Prism executable pinned in [bootstrap.json](bootstrap.json). It builds stage 1.
- **Stage 1** compiles the compiler sources to Typed Core.
- **Stage 2** is built from that Core and compiles the same sources again.
- **Stage 3** is built from the Core of stage 2.

```sh
export PATH="$PWD/target/standalone/bin:$PATH"
prism bootstrap                         # LLVM
prism bootstrap --backend native        # Linear scan
prism bootstrap --backend native-stack  # Stack slots
```

`prism bootstrap` compares stages 2 and 3 byte for byte at Typed Core, lowered Core, LLVM IR and the executable. The native routes compare object files and executables.
