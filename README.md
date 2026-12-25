<p align="center">
  <img src="assets/prism.png" alt="Prism" width="180" height="180">
</p>

<h1 align="center">Prism</h1>

<p align="center">A small functional language with algebraic effects, multishot continuations, and native codegen.</p>

Prism is an impure functional language whose type system tracks side effects. Effect rows are inferred and compose through ordinary calls, with no monads. An effect handled inside a function disappears from its type, so internally effectful code can be reused as pure code.

The compiler is built for determinism. Definitions and packages are content-addressed, runs can be recorded and replayed, and suspended continuations carry the identity of the code they resume against. Native code is generated through LLVM and checked byte for byte against a reference interpreter modeled in Lean.

Try it in the browser at the [Prism playground](https://sdiehl.github.io/prism/play/).

Read the [language specification](https://sdiehl.github.io/prism/spec.html) and the [compiler documentation](https://sdiehl.github.io/prism/compiler.html).

The [`examples/`](./examples) directory contains a tour of most advanced features, and my [blog post](https://www.stephendiehl.com/posts/prism/) explains the project design.

## Install

### Nix

```shell
nix build github:sdiehl/prism        # binary at ./result/bin/prism
nix run github:sdiehl/prism          # or run it directly
nix develop                          # dev shell: LLVM, cargo, just, target/release on PATH
```

### macOS / Linux

Native codegen needs LLVM 22 at runtime, so install it first:

```shell
brew install llvm@22                                          # macOS
curl -fsSL https://apt.llvm.org/llvm.sh | sudo bash -s 22     # Debian/Ubuntu
```

Then install prism (macOS Apple Silicon, Linux x86_64 and aarch64):

```shell
curl --proto '=https' --tlsv1.2 -fsSL https://sdiehl.github.io/prism/install.sh | sh
```

The installer verifies release checksums and installs under `~/.prismup` with no sudo.

Also available via a variety of other package managers:

```shell
# Homebrew
brew install sdiehl/prism/prism

# Docker
docker run ghcr.io/sdiehl/prism --version

# Debian / Ubuntu (LLVM repository, then package)
curl -fsSL https://apt.llvm.org/llvm.sh | sudo bash -s 22
curl -fLO https://github.com/sdiehl/prism/releases/download/v0.37.0/prism_0.37.0_amd64.deb && sudo apt install ./prism_0.37.0_amd64.deb

# Fedora / RHEL
sudo dnf install https://github.com/sdiehl/prism/releases/download/v0.37.0/prism-0.37.0-1.x86_64.rpm

# Arch (prebuilt package or local PKGBUILD)
sudo pacman -U https://github.com/sdiehl/prism/releases/download/v0.37.0/prism-0.37.0-1-x86_64.pkg.tar.zst
curl -fLO https://github.com/sdiehl/prism/releases/download/v0.37.0/PKGBUILD && makepkg -si
```

### From Source

You need the standard Rust toolchain installed. Native codegen also needs `clang` on `PATH` (override with `PRISM_CC`).

```shell
# macOS
brew install llvm@22
LLVM_SYS_221_PREFIX="$(brew --prefix llvm@22)" \
  PRISM_CC="$(brew --prefix llvm@22)/bin/clang" \
  cargo install --git https://github.com/sdiehl/prism

# Debian/Ubuntu (after enabling apt.llvm.org as above)
sudo apt install llvm-22-dev libpolly-22-dev clang-22 lld-22
LLVM_SYS_221_PREFIX=/usr/lib/llvm-22 \
  PRISM_CC=/usr/lib/llvm-22/bin/clang \
  cargo install --git https://github.com/sdiehl/prism
```

## Usage

```shell
prism                                # interactive shell
prism program.pr                     # compile to a native binary named `program`
prism program.pr -o out              # ...with a custom output path
prism program.pr -O2                 # ...at optimization level 2
prism run program.pr                 # interpret instead of compiling
prism build                          # compile the enclosing project (needs a prism.pr or prism.toml), into target/
prism build --watch --verbose        # rebuild on edits, show unit/Merkle impact and timing
prism clean                          # remove the project's target/ directory
prism check                          # type check the enclosing project
prism check program.pr               # type check one source file
prism pkg init                       # create a new package interactively
prism fmt program.pr                 # format source
prism dump core program.pr           # inspect one phase (`prism dump --help` lists every phase)
```

## License

This project is licensed under the MIT License. See the [LICENSE](LICENSE) file for details.
