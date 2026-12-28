<p align="center">
  <img src="assets/prism-in-prism.png" alt="prism-in-prism" width="180" height="180">
</p>

<h1 align="center">prism-in-prism</h1>

A [Prism](https://github.com/sdiehl/prism) compiler written in Prism.

## Bootstrap

Requires Clang, ar, just and Python 3.11+ on macOS arm64 or Linux arm64/x86-64.

```sh
just standalone                                  # From the published Prism v0.39.0 on PATH
just successor /path/to/prism target/standalone  # From a self-hosted v0.39.0 or the v0.38.0 recovery image
just single-binary                               # Link target/single/prism, one relocatable file
```

Run `just` to list the other recipes.

## Stages

- **Stage 0** is the Rust compiler or an earlier self-hosted Prism. It builds stage 1.
- **Stage 1** compiles the compiler sources to Typed Core.
- **Stage 2** is built from that Core and compiles the same sources again.
- **Stage 3** is built from the Core of stage 2.

```sh
export PATH="$PWD/target/standalone/bin:$PATH"
prism bootstrap                         # LLVM
prism bootstrap --backend native        # Linear scan
prism bootstrap --backend native-stack  # Stack slots
```

`prism bootstrap` compares stages 2 and 3 byte for byte at Typed Core, lowered Core,
LLVM IR and the executable. The native routes compare object files and executables.
