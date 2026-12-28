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

### macOS / Linux

The default LLVM backend requires Clang 22.

```shell
brew install llvm@22                                          # macOS
curl -fsSL https://apt.llvm.org/llvm.sh | sudo bash -s 22     # Debian/Ubuntu
```

Then install prism (macOS Apple Silicon, Linux x86_64 and aarch64):

```shell
curl --proto '=https' --tlsv1.2 -fsSL https://sdiehl.github.io/prism/install.sh | sh
```

The installer and `prismup --upgrade` select the newest self-hosted release. Use `prismup --versions-list` to see available versions. Legacy Rust releases require an explicit version and opt-in, even when already installed. Use `prismup -s 0.39.0 --allow-legacy` or end the installer pipeline with `sh -s -- 0.39.0 --allow-legacy`. If only legacy releases are available, the default command leaves your installation unchanged.

Also available via a variety of other package managers:

```shell
# Homebrew
brew install sdiehl/prism/prism

# Docker
docker run ghcr.io/sdiehl/prism --version

# Debian / Ubuntu (LLVM repository, then package)
curl -fsSL https://apt.llvm.org/llvm.sh | sudo bash -s 22
curl -fLO https://github.com/sdiehl/prism/releases/download/v0.40.0/prism_0.40.0_amd64.deb && sudo apt install ./prism_0.40.0_amd64.deb

# Fedora / RHEL
sudo dnf install https://github.com/sdiehl/prism/releases/download/v0.40.0/prism-0.40.0-1.x86_64.rpm

# Arch (prebuilt package or local PKGBUILD)
sudo pacman -U https://github.com/sdiehl/prism/releases/download/v0.40.0/prism-0.40.0-1-x86_64.pkg.tar.zst
curl -fLO https://github.com/sdiehl/prism/releases/download/v0.40.0/PKGBUILD && makepkg -si
```

### From Source

Install Clang 22, ar, Python 3.11+ and just. With a self-hosted Prism binary on `PATH`, run

```shell
just build "$(command -v prism)"
target/standalone/bin/prism --version
```

With the published Rust-based Prism 0.39.0 on `PATH`, run `cd compiler && just standalone` instead. See [compiler bootstrap](compiler/README.md) for the stages.

## Usage

```shell
prism                                # interactive shell
prism program.pr                     # compile to a native binary named `program`
prism program.pr -o out              # ...with a custom output path
prism program.pr -O2                 # ...at optimization level 2
prism run program.pr                 # build and run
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
