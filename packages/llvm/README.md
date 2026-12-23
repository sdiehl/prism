# LLVM for Prism

Build and print LLVM 22 IR in pure Prism. The package has no LLVM library dependency. Import `LLVM.Tools` to run the LLVM command-line tools.

```prism
import LLVM (..)

fn absolute() =
  let x = param(0)
  let zero = Integer(i32, 0)
  let negative = icmp(ISlt, x, zero)
  ret(if_value(negative, \() -> sub(zero, x), \() -> x))

fn main() =
  match define("absolute", i32, [i32], absolute) of
    Ok(f) => print(render(ir_module("example", [f])))
    Err(msg) => eprintln(msg)
```

- `define` handles `Build` for one function. Parameters are zero-based. Instructions return typed operands. `if_value` emits branches and a phi.
- `assemble` handles `Assemble` for a module. `declare` and `function` return handles for `invoke` and `invoke_void`. See [Emit.pr](tests/Emit.pr).
- `LLVM.IR` exposes the data types for direct construction. `render` prints the module in order. Names omit the sigil. `Bytes` preserves every byte without adding a NUL terminator.

The builder checks operand types, call arguments and block structure. LLVM verifies dominance, phi predecessors, ABI rules and the remaining instruction constraints. The package targets the scalar, vector, memory and control-flow subset used by Prism. It leaves runtime layout and lowering to the caller.

## Vectors and intrinsics

`pack_vector` builds a fixed vector. `splat` broadcasts one scalar. Ordinary arithmetic works on vectors, and `fcmp` returns an i1 mask for `select`.

```prism
fn ordered_max(x, y) = select(fcmp(Ogt, x, y), x, y)
```

This selects the right operand on ties and unordered comparisons. Use `bitcast` to reinterpret lanes of equal total width. `pack_struct` and `unpack_struct` handle multi-field return values.

Use `intrinsic(SaturateI64)` in the module builder and pass the handle to `invoke` inside a function. Repeated declarations share one symbol. [Wide.pr](tests/Wide.pr) also shows aligned constants, custom sections and linker retention through `llvm.used`.

## Compile a module

```prism
import LLVM.Tools (llvm_tools, check_tools, compile, O2, write_object)
import Proc (run_proc)

fn build(m, path) =
  check_tools(llvm_tools)?
  let obj = compile(llvm_tools, O2, m)?
  write_object(path, obj)

fn build_file(m, path) = run_proc(\() -> build(m, path))
```

Call `check_tools` once per session to check the LLVM major version. `compile` runs `llvm-as`, `opt` and `llc` over binary pipes. Link the resulting object with your runtime using clang.

Use `verify` for diagnostics alone. For individual stages, use `bitcode`, `optimize`, `disassemble`, `write_bitcode` and `emit_object`. Process failures carry the executable, exit status and stderr. Update `llvm_tools` to set executable paths, timeout, output limit or target triple. See [Toolchain.pr](tests/Toolchain.pr) for a complete example.

## Check

Run from this directory with Prism and LLVM 22 on PATH.

```sh
prism test . --fail-if-no-tests
prism docs . --test
tests/verify.sh
```

The script compares two renders byte for byte and runs each module at `-O0` and `-O2`. It checks the retained section in the optimized executable. It also links and runs objects produced through `LLVM.Tools`. Override `PRISM`, `LLVM_AS`, `LLVM_OPT`, `LLVM_DIS`, `LLVM_LLC`, `LLVM_READOBJ` or `PRISM_CC` to select the tools.
