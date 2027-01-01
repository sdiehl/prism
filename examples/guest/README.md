# Guest register allocation

The guest compiler specializes integer expressions, verifies the trace and uses liveness to reuse a dying operand's slot. The original interpreter checks each answer. The first program computes 56 in three slots for five values. Across three programs, allocation saves four virtual registers.

From the repository root, with SQLite development headers installed, run

```sh
mkdir -p target
prism run examples/guest/src/Main.pr
cc -std=c11 -O2 -Icompiler/src/Runtime -c packages/sqlite/c/sqlite.c -o target/sqlite.o
prism build examples/guest/src/Live.pr --foreign-object target/sqlite.o --link-library sqlite3 -o target/guest-report
prism build examples/guest/src/Replay.pr -o target/guest-replay
target/guest-report > target/guest.json
target/guest-replay target/guest.json
```

The live handler uses [SQLite](../../packages/sqlite) through `Foreign`. The replay handler needs no SQLite link. It checks the operation and bound parameters against the recorded digest and verifies the aggregate with a Prism fold. The digest identifies a query and does not authenticate a report.

Run `bash examples/guest/tests/check.sh` to compare both backends, both lowering routes and offline replay, including altered receipts.
