# llvm

A pure LLVM 22 IR builder with optional command-line tools.

## Modules

- [LLVM.Builder](./llvm-builder.md)
- [LLVM.IR](./llvm-ir.md) - LLVM 22 IR. Operands carry their types. A block ends with exactly one terminator, separate from the instructions that produce SSA values.
- [LLVM.Intrinsic](./llvm-intrinsic.md)
- [LLVM.Module](./llvm-module.md)
- [LLVM.Print](./llvm-print.md) - Pure LLVM 22 assembly printer. Strings and identifiers are escaped as UTF-8 bytes. Caller supplied names exclude the @ and % sigils.
- [LLVM.Tools](./llvm-tools.md) - Run LLVM tools through Proc. Each stage communicates over binary pipes.
- [LLVM.Vector](./llvm-vector.md)
- [LLVM](./llvm.md) - Build LLVM 22 IR with a scoped SSA name supply and render it as text. Each function starts with an open entry block. The handler closes the function on success and reports construction errors as a Result.
