# What changed between builds?

Try this in a scratch directory with a compiler built from this checkout.

```sh
printf 'fn value() = 42\npub fn answer() = value()\n' > Leaf.pr
printf 'import Leaf (answer)\nfn main() = println(answer())\n' > Main.pr
prism check Main.pr
prism build --explain-cache Main.pr -o program
./program
printf 'fn value() = 43\npub fn answer() = value()\n' > Leaf.pr
prism why-rebuild --json Main.pr
prism build --explain-cache Main.pr -o program
./program
```

The first program prints 42 and the second prints 43. The type of `answer` stayed the same. Why does `Main` care about the edit?

## What the checker sees

`why-rebuild --json` asks what the next check would do and leaves the last successful receipt alone. Look in `dependencies.units` in its output. Each unit in `prism.dependencies/1` has a file, source digest, interface digest, direct imports and a reason for its action. Follow `Main.imports` to `Leaf`. The interface matches and the body changed. The checker can stop at `Leaf`. A `reuse-check` action means the checker can keep its previous verdict for that unit. It doesn't restore a typed tree.

The interface covers the declaration skeleton and sorted, qualified type schemes, including constraints and effects. It's conservative. Even changes to private declarations can change it. An incomplete interface is reported as `null`. The body is the digest of the whole source file. This catches changes to private helpers an inliner might see. We don't track which definitions it actually inlined yet.

## What a build sees

A successful `build --explain-cache` writes one `prism.build-inputs/1` JSON object on its own line on standard error alongside the usual messages. Each module and stage lists its inputs, a BLAKE3 digest over the schema, name and inputs, the fields that changed, and why it ran. Start with `modules.Main.changed`. Here it contains `import_bodies`. The default build still compiles the program, even if all the digests match.

| Stage     | Inputs                                                                                                                                                              |
| --------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Parse     | Frontend executable, source contents by module, supporting files and search probes                                                                                  |
| Resolve   | Compiler version, driver and frontend binaries, entry, library, ordered package roots, manifest and dependency receipts, supporting files and declaration skeletons |
| Check     | Resolution and parse results, direct import interfaces                                                                                                              |
| Elaborate | Check result and module interfaces                                                                                                                                  |
| Optimize  | Elaborated program, source bodies and ordered pass selection                                                                                                        |
| Lower     | Optimized program, calling convention and runtime layout                                                                                                            |
| Emit      | Lowered program, backend and target layout                                                                                                                          |
| Link      | Emitted module, target, sysroot, driver flags, tool binaries, backend optimization and runtime archives                                                             |

The stage IDs describe input dependencies. For instance, changing a private body changes the whole program's parse ID even if the checker can skip a consumer. Cross builds share the same LLVM IR and select the triple at link time. Native code selection uses the host layout. Wasm has no separate link stage. Look in `request_changes` for options like `--save-temps` that change what gets written to disk.

## Comparing runs

The comparison uses the last successful explained build for the working directory and entry. The driver keeps it in `build-*.json` under `$PRISM_CHECK_CACHE` or `$HOME/.cache/prism/check`. A failed build leaves it alone. Use `--no-compiler-cache` to ignore it and leave it untouched. Missing or unreadable history starts a fresh comparison.

The report runs an extra check after the build and reads the inputs again. Keep the tree still while it runs and leave the flag off for [timing runs](edit_loop.md). The report can miss concurrent edits and changes inside an SDK at the same path. It can't authorize reuse of a compiled artifact.

Run `python3 compiler/tests/build_inputs.py "$IMAGE"` to exercise these changes. For a Linux cross-build with Zig, add `--cross-runtime DIR` where `DIR/x86_64-linux-gnu` contains the target archives.

## Trying a checked import

Start in a fresh directory. Here's a small example with one import.

```sh
printf 'pub fn plus(x : Int) : Int = x + 1\n' > Leaf.pr
printf 'import Leaf (plus)\nfn main() = println(plus(41))\n' > Main.pr
prism build --reuse-core .imports --save-temps Main.pr -o app
./app
printf 'import Leaf (plus)\nfn main() = let n = 11 in println(plus(n))\n' > Main.pr
prism build --reuse-core .imports --save-temps Main.pr -o app
./app
```

Expect a miss and 42, then a hit and 12. Edit `Leaf.pr` to add 2 and you should get a miss and 13. Pass `--no-compiler-cache` to ignore the directory and leave it untouched.

In this example a hit skips inference and Core lowering for the imported function. The compiler still resolves names, checks the entry point, verifies the linked program and runs the whole-program passes. The worker prints the import decision on standard error. With `--explain-cache`, look for `worker` alongside the imported project module in the separate input report.

The entry stores the normalized type scheme, declaration span and typed integer body. Parameter references use positions so a different set of local binder IDs in the next build is fine. The reader checks those positions, the resolved source and the interface, then verifies the Core fragment before using it. Diagnostics use the current source files. Only successful frontend results get published, by an atomic rename.

## Following a private edit

Add an intermediate module and replace the program above.

```sh
printf 'fn private_value() = 41\npub fn answer() = private_value()\n' > Leaf.pr
printf 'import Leaf (answer)\npub fn value() = answer()\n' > Middle.pr
printf 'import Middle (value)\nfn main() = println(value())\n' > Main.pr
prism build --reuse-core .imports Main.pr -o app
./app
printf 'fn private_value() = 57\npub fn answer() = private_value()\n' > Leaf.pr
prism build --reuse-core .imports Main.pr -o app
./app
```

The first run prints 41. On the second build, both functions in `Leaf` miss because their file changed. Look for `checked import hit Middle.value`. Its call still has the same type and effects. The optimizer sees the new body of `answer`, so the program prints 57. Change 57 to `true` and the old integer call no longer fits. The compiler checks `value` again and the program prints `true`.

The solver visits providers before their callers. Each saved direct call names its target and the normalized interface it used. The caller compares that interface with the one just published by its provider, even when the provider was itself a hit. This lets a change stop at an unchanged interface. Mutually recursive functions share one decision.

## Reusing inference

Try changing the body of `value` to `let n = answer() in n + 1`. Build twice. Look for `checked import hit Middle.value (body)` on the second build. The compiler can reuse elaborated Core for pure functions with concrete types, including local bindings, branches, tuples and constructor matches. It checks the inference evidence first, restores local names from the current fresh supply and looks up constructors in the current layouts. The linked program still goes through Core verification and whole-program optimization.

A hit without a suffix uses a shorter recipe for simple integer arithmetic, comparisons, direct integer calls and Boolean or string literals. The reader checks the operator, operands and result type against the current source. An `(inference)` hit skips type inference and elaborates the function again.

For an inference hit the compiler matches saved types to the current syntax tree. It restores local schemes, effects and evidence for class methods, and assigns fresh identities to the saved binders. The successful pattern coverage check also carries over. Add a constructor to an imported type and the compiler has to check those matches again. This works for many functions with pattern matches, constructors, polymorphic parameters and local bindings. If inference rewrites the syntax or leaves a type the reader can't reconstruct, the next build infers the types again.

The cache writes one snapshot per imported module and source version under the directory you chose. Each declaration has a slot. The snapshot also saves the names brought into scope by imports, including ambiguous spellings. The compiler still resolves local binders afresh. Project files share indexes of public classes, constructor layouts, exports and qualified declarations during a build. Each file adds its local and imported constructors in scope order. Resource checks look up aliases in the current declaration table, so removing a provider's `@ noalloc` can invalidate a caller even when the call graph stays the same. If a provider changes type, the compiler checks the affected callers and keeps the other slots. It replaces the file atomically after a successful check. A full hit leaves the file untouched. A missing or damaged file costs a fresh check of that module.

Changing the source file invalidates its own entries. Changing declaration headers, instances or data layouts can invalidate the whole project. Specialization and inlining still run over the entire current program. On its own, `--reuse-core` keeps no generated code.

## Standard library imports

A project with just `Main.pr` can reuse the standard library. Try changing which function it calls.

```sh
printf 'import Data.List (take, drop)\nfn main() = println(take(2, [1, 2, 3]))\n' > Main.pr
prism build --reuse-core target/checked Main.pr -o app
printf 'import Data.List (take, drop)\nfn main() = println(drop(1, [1, 2, 3]))\n' > Main.pr
prism build --reuse-core target/checked Main.pr -o app
printf 'import Data.List (take, drop)\nfn main() = println(take(1, [1, 2, 3]))\n' > Main.pr
prism build --reuse-core target/checked Main.pr -o app
./app
```

With an empty cache the first build checks `Data.List.take`. The second checks `Data.List.drop` and keeps the saved result for `take`. The third reports `checked import hit Data.List.take` and prints `[1]` when you run the program.

The compiler stores library snapshots under `target/checked/std/` in this example. The worker reports decisions for functions the program reaches, including those reached through the prelude. The library root and the full contents of each resolved library file still contribute to the environment key. Editing a library file can invalidate the whole build, even if its public types stay the same.

## Reusing the dependency graph

Change just the number in `take(1, [1, 2, 3])` and build again. The worker can keep the library functions it reached and the order in which it checked groups of declarations. Switching from `take` to `drop` changes the resolved references, so the worker computes both again. The graph also depends on the imports, instances, prelude, library sources and compiler. The worker matches group members to the current declarations before reusing the order.

The graph remembers which declarations `main` reaches and which prelude functions to include. The worker still checks the current spelling of names in reachable bodies. For example, renaming a local to `args` can trigger the implicit IO wrapper without changing a single call. If the wrapper changes, the worker computes the prelude selection and group order again.

A graph hit also gives the worker the list of library modules to plan. It still builds their scopes and checks the library. When preparing the linked program it only resolves bodies that the cached slice needs. Each skipped declaration reserves the local IDs it used on the first build, so moving past an unused function gives the next function the same IDs as a clean build. Changing a library source invalidates the plan, even if the edit only touches an unused function.

Look for `checked_imports.last_worker.graph` in the JSON report below. A `hit` means the worker reused the graph. A `miss` means it published a new graph. You can also see `bypass` or `unavailable` if it skipped reuse or couldn't publish the result.

## Recursive groups

Try a pair of functions in the same module.

```sh
printf 'pub fn even(n) = if n == 0 then true else odd(n - 1)\npub fn odd(n) = if n == 0 then false else even(n - 1)\n' > Parity.pr
printf 'import Parity (even)\nfn main() = println(even(4))\n' > Main.pr
prism build --reuse-core target/checked Main.pr -o app
prism build --reuse-core target/checked Main.pr -o app
```

On the second build look for `(inference)` on both functions. Their shared type variables come from one solver run. The reader restores both functions together and checks the interfaces of calls that leave the group. Edit either function and both miss. Groups spanning more than one module still go through the solver on every build.

The expression formatter has a larger cycle with syntax that changes during inference. A `(coverage)` hit means the compiler inferred the whole group again and matched its checked types against a previous successful pattern check. It can skip rebuilding the constructor layouts and checking the matches. A single function can take this path too, for example when interpolation rewrites its body. A change to the group's source, external contracts or data layouts invalidates that result.

Use a private scratch directory. Hashing the worker and checking the import environment can cost more than the work saved. Run `python3 compiler/tests/checked_import.py "$IMAGE"` to compare the artifacts with clean builds.

## Reusing optimized function groups

For an experiment earlier in the backend, add `--reuse-groups DIR` to an LLVM or native build. Use a private directory. The cache works independently of `--reuse-core`. This example keeps the call to `choose` and changes just the caller.

```sh
printf 'pub fn choose(b : Bool) : Int = if b then 41 else 7\n' > Leaf.pr
printf 'import Leaf (choose)\nfn main() = println(choose(true) + 1)\n' > Main.pr
prism build --backend native -O1 --reuse-groups target/groups Main.pr -o app
printf 'import Leaf (choose)\nfn main() = println(choose(true) + 2)\n' > Main.pr
prism build --backend native -O1 --reuse-groups target/groups Main.pr -o app
./app
```

Add `--compiler-stats` to see `optimized hits` and `ownership hits` on standard error. An optimized hit restores the renamed functions after local simplification. An ownership hit also restores explicit transfers, reference counts and storage reuse. The compiler recomputes borrowing across all current callers. Passing a temporary in a tail call can revoke a loan on an unchanged callee. That group keeps the optimized body and gets fresh ownership operations.

Each `.group` file covers direct functions or lifted closures in program order. Up to 32 functions share a file. Small lists get one file per function. Keys include the compiler binary, late optimization setting, exact lowered bodies and both fresh name counters. Edits that shift those counters can invalidate later groups. Each file carries a checksum bound to its key. Missing or damaged files are rebuilt.

Early whole-program optimization, effect lowering, closure conversion and machine code generation still run. The compiler checks the combined program and ownership balance before emission. LLVM builds with this option transport the lowered program to the driver for analysis. The default LLVM path keeps it in the frontend. Use `--no-compiler-cache` to compare against the default path.

## Trying native object reuse

Use a private build directory. The experimental `--reuse-objects` flag works with `native`, `native-scan` and `native-stack`. You can use it with or without `--reuse-core`. Try this in an empty directory.

```sh
printf 'pub fn choose(b : Bool) : Int = if b then 41 else 7\n' > Leaf.pr
printf 'import Leaf (choose)\nfn main() = println(choose(true) + 1)\n' > Main.pr
prism build --backend native -O0 --reuse-objects target/objects Main.pr -o app
./app
printf 'import Leaf (choose)\nfn main() = println(choose(true) + 2)\n' > Main.pr
prism build --backend native -O0 --reuse-objects target/objects Main.pr -o app
./app
```

The first build prints `native object miss` and the program prints 42. On the second build look for `native object hit` and 43. Change 41 in `Leaf.pr` to 51 and the next build should miss. Using `-O0` keeps the example small enough to inspect without inlining the call.

Prism still optimizes, lowers and verifies the whole program. It groups closed functions that neither call other symbols nor refer to static data into one relocatable object. A change to any member rebuilds that group. The compiler binary, target format, allocator and ordered machine bodies all contribute to the key. An object hit skips instruction selection and assembly for those functions. The other object contains the entry point, closure dispatch, constants and callers. Prism always runs the linker with the current runtime archives.

The compiler checks the object against its receipt and copies the verified bytes into a private link directory. A missing or damaged pair costs a rebuild. A failed split link retries with the whole program. A fresh split link and a hit should give identical executables. An ordinary single-object link can lay out functions differently. Use `--save-temps` to keep a self-contained object or `--no-compiler-cache` to disable all compiler caches.

## Inspecting a shared cache

Run these commands from the same working directory with the same entry spelling.

```sh
prism check Main.pr
prism build --reuse-core target/checked Main.pr -o app
prism why-rebuild --reuse-core target/checked --json Main.pr
```

The check verdict predicts what the next check will do. `checked_imports.last_worker` describes the last recorded import trial, which can predate the current sources or a failed link. It gives the entry digest, each module key, snapshot validation, publication status and decisions by declaration. Look for `resolution` to see whether the module reused its imported names. Bypasses include the reason when the worker lacks a dependency interface or cannot save inference evidence. A validated snapshot can still miss if a dependency's checked interface changed. An absent key can mean a new input or eviction. Use the dependency path and changed files to distinguish them. Missing or unreadable history returns `null`.

`project_bytes` and `library_bytes` count regular `.core` files in the directory and its `std` child at query time. `graph_bytes` counts the separate `.graph` files. A directory that cannot be listed returns `null`. History and abandoned staging directories are excluded. Concurrent updates can change these totals during a scan. Writers replace whole snapshots. Two writers can lose a reuse opportunity when publishing different slices of the same module. Neither can publish half a file. Discard old snapshots to reclaim space or pass `--no-compiler-cache` for a clean build.

## Qualifying checked reuse

From `compiler/`, supply an independently verified previous executable and its SHA-256. This pin is for macOS arm64 only.

```sh
pin=6592004ec02f15b177976df7d54f21d4b669b79bb96cfe093524a35314d36309
just qualify-reuse ../target/snowdrop "$pin" target/comparison --candidate target/standalone
just qualify-reuse ../target/snowdrop "$pin" target/recovery
```

Use a fresh output directory each time. Both commands compare clean and warm builds, challenge ten deliberately broken cache policies, and compare diagnostics and program output with the pinned executable. The second command first archives this source tree and rebuilds from the pinned executable with the network disabled. It also runs the clean three-level fixed points and the offline edit, break, restore and relocation trials. Keep the receipt, logs and reduced cases together. A passing comparison covers only this host. Run full recovery on each supported host alongside the existing regression matrix.
