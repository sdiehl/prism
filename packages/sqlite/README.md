# SQLite

Each `transaction` opens a fresh in-memory database, prepares and binds the statements in order, and returns copied rows. The first failure rolls back the batch. Statements and connections are closed before control returns to Prism. The caller sees `Foreign` even when the call goes through a callback.

```prism
import Sqlite (..)

fn answer() : Result(List(List(SqlValue)), SqlError) ! {Foreign} =
  transaction([Statement("SELECT ? + ?", [SqlInt(40), SqlInt(2)])])
```

Build from the repository root with SQLite development headers installed.

```sh
mkdir -p target
cc -std=c11 -O2 -Icompiler/src/Runtime -c packages/sqlite/c/sqlite.c -o target/sqlite.o
prism build packages/sqlite/tests/Transactions.pr --foreign-object target/sqlite.o --link-library sqlite3 -o target/transactions
target/transactions
```

The adapter binds signed 64-bit integers, finite reals, UTF-8 text, blobs and null. Use one SQL statement per `Statement`. Transactions are limited to 256 statements, 256 parameters per statement, 1 MiB of encoded input, 8 MiB of output and 65,536 rows. A progress callback bounds SQLite VM work. The adapter rejects explicit transaction control, attached databases and extension loading.

## Linked calls

A host build accepts one trusted object exporting `prism_foreign_v1` from [`prism_foreign.h`](../../compiler/src/Runtime/prism_foreign.h). The object receives two borrowed UTF-8 views with byte lengths. It must reply exactly once, synchronously. Prism copies the reply before the callback returns. Holding onto the pointers, using the wrong C prototype or passing invalid memory can crash the process. Only link trusted native code. Catch exceptions inside the adapter and return errors through the reply. Foreign exceptions must never unwind through Prism, even with `prism build --unwind-tables`.

Raw calls cannot run in a manifest or the replay runtime. For offline use, record a domain operation in a handler, then replay the typed result using `Sqlite.Protocol` alone. The [guest example](../../examples/guest) does this.
