# Changelog

## 0.45.0 - Sepia

- Prism now has a time-traveling debugger.
- Inspect locals, calls and handlers in the CLI or your browser.
- Change one answer and replay the branch offline without repeating writes.
- Share a portable recording or turn a failed branch into a regression test.
- `prism explore` finds and minimizes failures in successful recordings.
- Durable runs resume timers and retries from the last saved answer.
- `prism draft` checks graph edits together and writes files on commit.
- Arena allocation is back, and Prism skips unnecessary promotions.
- Our dot product kernel now allocates 47 cells, down from 1,048,622.
- Our 4,096-step update loop copies the buffer once if shared, otherwise never.
- Our 10,000-fiber benchmark fell from 3.88 s to 18.8 ms on Apple Silicon.
- The new ready queue cut total allocations by 99.1% in that benchmark.
- Large integers can no longer wrap into valid array indices or ports.
- Lean proved type safety for a pure subset of Core.
- The new `egraph` library supports equality saturation.

## 0.44.0 - Aurora

- Prism improved its own compiler over four successive generations.
- On Apple Silicon, the driver build used 17.7% fewer instructions.
- It allocated 857 million fewer closures (42.8%).
- It allocated 55.3 GB less memory (29.1%) and emitted byte-identical LLVM.
- The first three generations cut driver compile time from 71.8 s to 64.7 s.
- Prism now specializes `length`, `any` and `all` on lists.
- Omitting unwind tables cut the macOS arm64 compiler by 15% to 17.3 MiB.
- Use `prism build --unwind-tables` for profiling with LLVM.
- Lean checked all 1,212 pure library functions studied, 537 with fuel bounds.
- Prism extracted all 48 public functions in its type solver to Lean.
- Lean proved first-order unification sound for scoped solver requests.
- The `Foreign` effect tracks calls to linked C adapters through callbacks.
- The guest compiler records a SQLite query and replays it without SQLite.
- An independent surface interpreter checks elaboration against Core.
- Prism generates, reduces and replays programs where the two disagree.
- Graph publication rejects stale checkouts and recovers interrupted writes.
- Try experimental RISC-V builds with `--target riscv64-linux-gnu`.

## 0.43.0 - Evergreen

- Prism implements all three Futamura projections for staged guest languages.
- The compiler generator reproduces itself byte for byte and passes Lean checks.
- On Apple Silicon, it generated two guest compilers 13× and 14× faster.
- Reusing map nodes cut median frontend rebuild time by 17% on Apple Silicon.
- The rebuild allocated 14.8 GB less and emitted byte-identical LLVM.
- Rebuild Prism offline from a graph bundle and a bootstrap compiler.
- The offline rebuild reproduced every installed file byte for byte.
- Compiler graph edits survive interrupted commits and competing writers.
- Lean verified two `Data.List.append` optimizations for all finite lists.
- Each saved 288 MB of allocations in a frontend rebuild.
- Replay optimization verdicts in Prism with `compiler-verdict`.
- The x86-64 backend uses more registers and fuses comparisons with branches.
- Prism checks `@ noescape` on a function's own parameters.
- Mark a parameter or `let` binding `@ local` to keep its value in scope.

## 0.42.0 - Hooloovoo

- Prism implements the first Futamura projection with Lean-checked reductions.
- Specialization made an interpreted allocation analysis 659× faster.
- Analyzing 27 compiler builds took 26% less time, including specialization.
- In a frontend benchmark, checking edits to a compiler module got 12× faster.
- After one optimizer edit, the frontend reused 99.9% of its function groups.
- The incremental build matched the clean frontend binary byte for byte.
- The compiler round-trips its own source through the store.
- Add, delete, rename or move definitions in the graph and export edits to Git.
- `prism diff` compares snapshots or shows what changed since Git HEAD.
- `prism extract lean` translates Prism functions and their contracts to Lean.
- Lean proved three scheduling properties that timed out in both SMT solvers.
- Native builds now include source lines and unwind tables for debuggers.
- The compiler's own checker replaces the `tc` package.
- In `prism.pr`, write licenses as constructors like `MIT` instead of `"MIT"`.

## 0.41.0 - Sugarplum

- Prism now uses its own compiler analysis packages to optimize itself.
- A full compiler rebuild allocates 60% fewer bytes, down from 711 GB to 282 GB.
- In isolation, rebuilding the optimizer with itself cuts allocations by 4.6%.
- Incremental builds reuse over 5,000 checked declarations when compiling Prism itself.
- Rebuilding Prism after a private edit uses up to 72% fewer compiler instructions.
- Clean builds use up to 27% fewer compiler instructions than Snowdrop.
- `prism dump core` prints readable Core. `--json` emits the typed token stream.
- Wide tuple matches now share tests to avoid exponential code growth.
- A guarded six-column match now emits 80 KB of LLVM IR in 0.9 s, down from 9.8 MB in 12.7 s.

## 0.40.0 - Snowdrop

- Prism now builds itself with a compiler written in Prism.
- Removed 298,569 lines of Rust, including 244,538 in the compiler and its crates.
- Compiler code shrank 73% by line count (3.7:1). The tree shrank 26% by size.
- The macOS arm64 binary shrank from 115.0 MiB to 22.5 MiB.
- Prism's own evaluator passes all 326 execution fixtures.
- `prism verify` checks contracts across modules and recursive calls.
- `prism exec` steps through recordings and can suspend and resume programs.
- `prism search` finds functions by type and `prism synth` fills typed holes.
- `prism patch serve` and `prism patch behavior` join the self-hosted CLI.
- `prism pkg` adds `publish`, `audit`, `check-world` and `accept-usage`.
- Errors and warnings underline the source and label related declarations.
- The playground compiles edited programs to Wasm in the browser using the self-hosted compiler.
- The book, library reference and code viewer build without Cargo.
- `prismup` installs self-hosted releases by default. Older Rust versions need `--allow-legacy`.
- Removed the gallery and standalone showcases from the website.

## 0.39.0 - Tinsel

- Prism no longer needs Rust to build itself: the self-hosted 0.38 compiler builds 0.39.
- Self-hosted stages 2 and 3 match byte for byte at O0, O1 and O2 on macOS and Linux.
- Its native backend now writes Linux arm64 and x86-64 objects directly, bypassing LLVM.
- Clean builds of small projects run 2.2× faster than with the Rust compiler and use 93% less memory.
- The native backend uses linear scan to allocate registers.
- `--backend native-stack` keeps values in stack slots.
- Copies of the same program can exchange `portable` closures over TCP.
- The self-hosted CLI adds `run`, `repl`, `fmt`, `lint`, `clean` and `docs`.
- It also adds `report`, `config`, `lineage` and the first `pkg` commands.
- The REPL supports line editing, history and Tab completion.
- Native builds reproduce the compiler byte for byte on macOS and Linux arm64.
- Prism can rebuild itself with a modified standard library.
- Semantic patches recheck the current namespace before commit.
- A journal recovers interrupted patch commits.
- Core rejects forged contracts, incomplete switches and conflicting joins.
- `compiler-differential routes` compares interpreter, LLVM and native runs.
- Large integers now convert correctly to floats across backends.
- Effect operations such as `tell` work as callbacks.
- Local names can shadow built-ins such as `chr`, `print` and `List`.
- Forwarded and aliased callbacks keep their effect rows.
- `fmt` preserves binary and hex literals, including in patterns.
- Experimental `--backend wasm` runs small console examples in Node and Chrome.
- `run --record` and `exec replay` reproduce runs without repeating writes.

## 0.38.0 - Mistletoe

- Prism's recursive improvement loop sped up its own compiler and shrank the frontend executable by 23.5%.
- I estimate that development now moves 8× faster.
- The self-hosted optimizer reproduces its binaries at O0, O1 and O2.
- `compiler-differential` reduces optimizer failures to replayable cases.
- Prism now compiles itself directly to ARM64 machine code on macOS, bypassing LLVM code generation.
- Prism builds and queries its own content-addressed semantic graph and checks patches against it.
- Effect handlers and higher-order functions specialize into direct calls.
- List fusion eliminates intermediate list allocations for eligible pure callbacks.
- Dead stripping cut a small macOS executable from 96 KB to 37 KB.
- Effect lowering preserves callback rows and stored resumptions.
- The runtime supports musl Linux.

## 0.37.0 - Poinsettia

- Prism tests its own compiler in a recursive improvement loop.
- `compiler-differential` compares compilers and shrinks failing programs.
- Nightly tests mutate programs and replay saved regressions.
- The `compiler-clones` package finds repeated code across local renamings.
- The self-hosted compiler reuses checked modules across `prism check` runs.
- `prism why-rebuild` and `prism why-effect` explain rechecks and trace effects.
- Frozen compiler rebuilds made 23.9% fewer reference-counting calls.
- `prism lint` runs compiled rules on large projects and caches the executable.
- `prism test` and `prism docs` resolve vendored dependencies offline.
- Lineage files now use the `.prl` extension.
- `Cli` adds nested commands, validated options, shell completion and JSON output.
- The standard library adds SHA-256, tool discovery, snapshots, benchmarks and leak checks.
- Binary and hexadecimal integers work in expressions and patterns.
- `--deny-warnings` fails a compile that reports any warning.

## 0.36.0 - Gingerbread

- The compiler written in Prism now builds and tests multi-module packages.
- `prism bootstrap` rebuilds the compiler from a frozen copy of its dependencies.
- Faster lexing and layout cut compiler rebuild time by 31% on an Apple M5.
- Projects can define a typed `config()` in `prism.pr` in place of `prism.toml`.
- `prism pkg vendor` pins dependencies by digest for offline builds.
- `prism check --licenses` audits the licenses of vendored dependencies.
- `prism why-alloc` explains constructor reuse and shows allocation counts by site.
- `prism why-slower` compares timings and allocation decisions across runs.
- `prism test` uses less memory by releasing each program before loading the next.
- The standard library adds source maps, lexical scopes, worklists and tree walks.
- Reusable unification and dataflow libraries work on user-defined languages.
- The new `diagnostic` package renders labeled source ranges as text, ANSI or JSON.

## 0.35.0 - Eggnog

- Prism is now bootstrapped: the compiler written in Prism rebuilds itself byte for byte.
- The new `llvm` package builds and prints LLVM 22 IR in pure Prism.
- The new `refract` package generates LR(1) parsers from grammars with Prism actions.
- Refract grammars can also define lexers with modes, comments and indentation layout.
- `LLVM.Tools` runs LLVM to verify and optimize IR and emit bitcode or object files.
- `prism dump post-effect-json` exports Core before reference counting.
- `prism dump lowered-json` exports Core after ownership insertion and reuse.
- `prism.toml` sets lint levels for a project under `[lints.prism]`.
- `prism fmt` wraps long import lists.
- `Syntax.Lex` no longer ends an interpolation hole at a brace inside a character literal.
- Effect lowering preserves callback rows when unrelated callers perform IO.
- A lambda stored in a value can call a callback argument that performs its own effects.
- Large generated parsers compile faster by skipping redundant scope checks.
- `graph_from_edges` avoids quadratic copying for nodes with many successors.

## 0.34.0 - Frost

- The Prism frontend now compiles its own sources to Typed Core.
- With the Rust backend, stages 2 and 3 produce byte-identical executables on macOS arm64.
- The Rust backend verifies Typed Core from external frontends before native compilation.
- Typed Core now carries constructor layouts, effect declarations and callback rows.
- Callback types no longer expose private cells or effects handled by the caller.
- Effect row aliases can refer to imported effects.
- Nested handlers preserve cleanup order when an outer handler aborts.
- Native builds reuse unchanged LLVM units after edits to large programs.
- Comment-only edits can reuse the executable without repeating optimization and linking.

## 0.33.0 - Cranberry

- Verification checks call preconditions and rejects logic and runtime name clashes.
- Compound index assignments evaluate each key once, including nested updates.
- Duplicate functions, lambda defaults and out-of-range signed literals are rejected.
- Instance methods and repeated inlining keep distinct binders separate.
- Native entropy preserves all 63 bits as a nonnegative integer.
- Fixed character literals in interpolation, negative list counts and invalid calendar dates.
- Shape rows check named axes and dimensions in `Data.StaticTensor.matmul`.
- `Data.Grid.grid(2, 3, 0.0)` infers both axes.
- Native builds vectorize bounded FloatBuf updates, stencils and dense matrix products.
- Tensor sums fuse multiply and add without rounding changes or temporary buffers.
- Proven integer ranges let native loops skip overflow fallbacks and redundant bounds checks.
- Local buffers and arrays can use arena storage. `with_arena` releases it when an error escapes.
- Added persistent paged arrays, bit sets, deques, small maps and min-priority queues.
- Go to definition and rename follow shadowed locals through resolved syntax v2 binding IDs.
- Compact JSON cuts bootstrap packet size by 71% and decoding time by 21%.
- Fixed native local state for resumed thunks stored in data and for aborts with pending cleanup.
- macOS builds now produce identical binaries across output filenames.

## 0.32.0 - Wintergreen

- The Prism checker matches Rust inference across all 95 standard library modules.
- It now infers recursive groups, rigid and row-kinded types, nested quantifiers and effect operations.
- Use `bootstrap check --library-root` to check modules with qualified names.
- Derive `Traverse` to visit recursive children in order with an effectful callback.
- Reified handlers skip continuations for pure results across branches.
- `dump optimizer-facts` reports verifier refusals by pass.
- Core verifies when a buffer update can release the old cell contents early.
- Native effect stats break down operation, closure and continuation cells.
- Fixed resolution of shadowed names in sequential `where` bindings.
- The bootstrap checker allocates 26% fewer cells during stdlib inference.
- String splitting, character search and conversion to lists now scan UTF-8 once.
- Use map-last `hashmap_*` functions alongside the existing map-first `hm_*` API.
- Fixed partial application of functions with class constraints.
- TCP operations retry interruptions within a 30-second deadline.
- Raw lexing allocated 79% fewer cells on the 4 MiB interpolation benchmark.
- `prism test` runs each test in a worker process. A hang or stack overflow fails that test alone and names the reason.
- Use `prism test --timeout` to bound each test.
- Native loops that read buffer elements no longer adjust reference counts per read.
- Fixed a type mismatch in test builds when a specialized function was specialized again during effect lowering.

## 0.31.0 - Holly

- Function bodies can no longer narrow named effect rows in their signatures.
- Use `_` for a fresh inferred effect row or repeat `_e` to share one.
- The bootstrap checker compares type schemes directly, including nested effect rows.
- Fixed native handling of streams, exceptions and guards under mutable state handlers.
- `scripts/bisect-passes.py` finds the first pass that changes native output.
- Tests compare 370 programs across optimization levels and effect lowering strategies.
- Cyclic default arguments now report E6091 during compilation.
- Checking, elaboration and Core rewrites use heap frames instead of growing the stack.
- Deep type layout, Core encoding and decoding use bounded stack space.
- Formatting and pattern checking handle deeply nested inputs.
- Typed Core can round-trip through versioned JSON with independent verification.
- The compiler no longer depends on `stacker`. Every recursive call cycle has a depth bound or a heap work stack.
- All 370 parity programs kept their Core hashes, lowered Core and LLVM output from v0.30.0.
- Updated `rstest` to 0.29.1, `sha2` to 0.11.3 and `logos` to 0.16.2.

## 0.30.0 - Juniper

- Index and update typed buffers with `b[i]` and dense `Data.Matrix` values with `m[i, j]`.
- Nested `srange` loops run in bounded stack space and keep private variables in registers.
- The native LU update loop allocates no cells and runs 265 LLVM instructions, down from 1,913.
- The playground has an LU decomposition example with partial pivoting.
- `prism bootstrap check` compares resolved references and class evidence in seven modules.
- Writes in `for` loops and loops with `throw` no longer copy owned buffers.
- Reading a mutable local while catching an error no longer runs a pending `finally` twice.
- Fixed incorrect optimization of shadowed bindings and effect inference for recursive callbacks.
- Split `prism-compiler` from `prism-cli` so library users avoid command-line dependencies.
- All 365 parity programs kept their output. Native cell allocations fell on 22 and rose on none.
- Core hashes and store bytes changed with the prelude, effect inference and loop lowering.

## 0.29.0 - Mulberry

- Common subexpression elimination rechecks only the functions it rewrites.
- Faster programs pass the corpus cost checks without resetting regression limits.
- Allocation checks and `dump fbip` use the same reuse passes as native compilation.
- Compiler dumps use stable names for implicit type parameters across requests.
- `prism patch serve` exits cleanly once a session adds one million symbol identities.
- The optimizer skips unchanged functions during repeated simplification and inlining.
- `buf_load_u32_le` reads a little-endian word at any byte offset with one bounds check.
- Native code borrows inputs for read-only operations and keeps more loop locals off the heap.
- `prism bootstrap check` covers Data.List and Data.Map and runs native batches with `--native`.
- Native code skips reference counting for immediates and specializes integer comparisons.
- All 365 parity programs kept their v0.28.0 Core hashes and store bytes.

## 0.28.0 - Orchid

- `--verify-opt` checks supported rewrites for changes to results, string operations, callback order, recursion, effects and traps.
- Direct native calls can pass unboxed products and SIMD vectors without allocating wrapper cells.
- `Data.FlatArray` can load and store pairs of floats or integers as SIMD vectors.
- Long sequences of operations under effect handlers compile faster.
- Independent library handlers keep their effect rows and cleanup behavior when combined.
- Cold builds reuse the standard library fingerprint instead of recomputing it.
- Long `let` chains and polymorphic calls typecheck faster with bounded stack use.
- `tier-explain` and `effect-plan` prepare Core only once per report.
- Differential tests check masked state, multiple resumptions and cleanup order.
- The playground and docs warm the interpreter and keep a spare for timeouts.

## 0.27.0 - Violet

- TCP fibers can wait for socket readiness while other fibers keep running.
- Recorded TCP sessions replay offline, including writes, errors and timeouts.
- `prism test` shrinks failing cases and replays them by seed, case and shrink path.
- `prism config` checks and evaluates settings, and `Config` tracks values across layers.
- Prism infers datatype variance and checks callback conversions across modules.
- Opaque types can derive `Portable` without exposing their constructors.
- `prism dump type-properties` explains which stored fields prevent a value from moving.
- The checker catches scoped resources that escape through helpers or child fibers.
- Fixed native crashes when multishot handlers call callbacks stored in generic types.

## 0.26.0 - Iris

- Effect lowering: one typed pass replaces the selective and whole-program free-monad paths.
- Effect lowering: an independent verifier checks the lowered program before native codegen.
- Native builds: state fusion covers `finally` cleanups, nested handlers, and masked operations.
- Native builds: callbacks stored together can use different effects without losing their rows.
- Performance: ownership checks reuse variable counts across long chains of `let` bindings.
- Diagnostics: `dump effect-plan` explains when lowering retries with continuation cells.
- Diagnostics: `dump tier-explain` reports effect and capture facts per reachable definition.
- CLI: removed `--no-native-effects`, `--no-trampoline`, and the `PRISM_EFFECT_*` tier controls.
- Testing: a 490-program effect inventory replaces the tier manifest and decline ratchet.
- Toolchain: the pinned Rust compiler moves from 1.96.0 to 1.100.0.

## 0.25.0 - Amethyst

- Language: a list literal can construct a fixed-size `Vec` when the expected length matches.
- Native builds: state fusion resolves `mask<E>` across function calls and thunk boundaries.
- Native builds: repeated effect labels in a row select the right handler at each mask depth.
- Native builds: masks that skip a handler threading an accumulator still use the fallback.
- Native builds: `Incr.memo` can read nodes and print or call `fail()` under state fusion.
- Performance: the leaderboard example now allocates 4,492 native cells, down from 120,513.
- Handlers: an abort that escapes a catching clause preserves the cleanups the clause owes.
- Handlers: abandoning a cleanup runs the remaining `finally` clauses in innermost-first order.
- Diagnostics: `prism dump tier-explain` gives the reason state fusion declined a program.
- Testing: native parity checks can reuse interpreter results across forced effect tiers.

## 0.24.0 - Lavender

- Language: `h :: t` is list cons in patterns and expressions, right associative, below `+`.
- Language: `a </> b` joins paths through the prelude `PathJoin` class, left associative.
- Language: handlers accept a `finally => body` cleanup clause, run once per exit, innermost first.
- Native builds: `finally` compiles natively, cleanups travel with operations that leave a handler.
- Native builds: pure brackets and state fusion honour `finally` without touching other programs.
- Mobility: a continuation that still owes a cleanup refuses to serialize or teleport (`Bracketed`).
- Stdlib: `Path` is a lexical path type with joining, normalization, parent, name, and extension.
- Stdlib: `Proc` runs child processes under a capability with limits, deadline, env, input, and cwd.
- Stdlib: `Proc` answers the same `Outcome` on both tiers; replay serves it without spawning.
- Stdlib: `Proc.collect_pipeline` runs a `Pipeline` under one deadline with per-stage statuses.
- Stdlib: `Shell` adds script helpers, and `Shell.unsafe_shell` is the one path to `/bin/sh`.
- Stdlib: `Net` TCP helpers close their socket in a `finally` clause, even on `fail()` or cancel.
- Stdlib: `optional`, `default`, `record`, `replay`, and `durable` name their action's effects.
- Typechecker: a handler around an unannotated thunk parameter discharges its labels from that row.
- Typechecker: an escaped skolem solution is an internal error in release builds, not a silent pass.
- Formatter: list patterns print as `[]`, `[a, b]`, or `x :: rest`; stray imports move to the top.
- Formatter: `prism fmt --stdout FILE` prints the formatted source instead of rewriting the file.
- Testing: `expect`, `expect_equal`, and `expect_text` report structured failures with diffs.
- Testing: `skip(reason)` and `tags(a, b)` pragmas, `prism test --tag`, and `--junit PATH` reports.
- Testing: the tier equivalence gate counts shared work, so a tier that recomputes a value fails.
- Diagnostics: errors in imported modules point into that module, and parse errors name keywords.
- Diagnostics: names from other languages suggest the Prism spelling, such as `Maybe` for `Option`.
- Native builds: `Map(k, v)` constructor fields build natively, not only under `run` and `check`.
- Native builds: cached outputs from another checkout no longer poison a build.
- Native builds: the MLIR backend checks `musttail` calls; malformed continuation rows are errors.
- Portability: a `let` of a portable type, written or inferred, may be captured by `@ portable`.
- API: `prism::analyze` checks a source once and returns its program, type spans, and occurrences.
- API: `prism::search_path` and `Error::origin` resolve module roots and name an error's module.
- Tooling: `prism dump occurrences` records binders, uses, and definition sites by offset.
- Tooling: `dump tier-explain` prints the shortest chain from `main` to each costing definition.
- Syntax: names carry their own spans; the `surface-syntax` dump is v2 and still decodes v1.
- Store: malformed hashes, format tags, and foreign-scheme lock rows are refused before use.
- Replay: `write_file` and `write_bytes` events digest the bytes written, not a re-read of the file.
- Spectra: `spectra check` and `spectra build` take `--prism BIN` for every compiler step.

## 0.23.0 - Indigo

- Effect lowering: the consolidated state route with reified continuations is now the default.
- Effect lowering: the evidence engine is retired; unsupported shapes keep the legacy fallback.
- Handlers: lowering covers non-tail and multishot resumptions, nested state, aborts, and callbacks.
- Callable conventions: representation survives instantiation, constructor fields, and resumptions.
- Typechecker: handler clause effect arguments must match the action, rejecting mismatched streams.
- Typechecker: every effect-operation type variable is quantified, clauses get fresh rigid names.
- Specification: operation type variables instantiate per perform site, effect parameters per row.
- Stack safety: trampolines handle indirect calls, forwarded resumptions, and mixed-arity cycles.
- Optimizer: known products consumed after an effectful sequence no longer allocate per iteration.
- Performance: free-monad tier programs fell from 119 to four; 167 of 171 take the state route.
- Allocation costs: of 363 manifest entries 130 fell, 230 held, and three rose, `mask.pr` most.
- Allocation certificates: unsound `noalloc` claims accepted before now fail with a diagnostic.

## 0.22.0 - Ultramarine

- Optimizer: added typed summaries for result shape, effects, allocation, captures, and cardinality.
- Optimizer: list-to-array builders with proven cardinality allocate their destination once.
- Inlining: tiny multi-site callees inline when proven pure, allocation-free, and callback-free.
- Optimizer facts: the v2 dump exposes typed summaries and checks cached bytes against recomputation.
- Compiler loop: unreachable definitions skip optimization, and the durable SCC cache is retired.
- Compiler loop: executable builds elaborate only the definitions `main` reaches.
- Parser: nesting beyond the depth budget is refused with a diagnostic before parsing.
- Store: artifact decoding bounds nesting depth, so a hostile object cannot overflow the reader.
- Native builds: runtime translation units compile in parallel, cold work serialized per cache key.
- Store: compile-scoped transactions batch cache publication with no process-global pending state.
- Optimization controls: levels and plans reject contradictions, and tier exclusions key the caches.
- Core traversal: typed and raw reads and context-neutral rewrites run on explicit heap worklists.
- Core analyses: effect, allocation, linearity, tail-recursion, and reuse passes use worklists.
- Core identity: canonical hashing encodes terms with heap worklists and preserves exact bytes.
- FBIP: borrow inference, RC insertion, verification, and reuse selection use path-aware worklists.
- Stack safety: tests and CI need no stack override, control-sensitive rewrites keep finite guards.
- Compiler stages: checked and elaborated fronts are sealed variants that carry validated Core.
- Typechecker: sealed dependency seeds reject namespace collisions and invalid constructor indices.
- Compiler errors: query-worker panics become deterministic internal errors instead of unwinding.
- Goldens: frontend and pipeline fixtures neutralize build stamps before byte comparison.
- Internals: specialization, fusion, state, and monadic lowering split into recognition and rewrite.
- Standard library: added effect-polymorphic `cata`, `ana`, `para`, and `hylo` over recursive types.
- Usage contracts: `@ linear`, `@ bounded_stack`, and `@ many` are enforced across the call tree.
- Callable certificates: parameters can require and preserve a `@ noalloc` callback.
- Standard library: added `Net`, a scoped TCP capability whose tokens cannot outlive their bracket.
- Networking: reads answer `Chunk` or `End`, writes report progress, failures classify as `NetError`.
- Mobility: `teleport` answers `Result(Unit, MoveError)`, with `Undelivered` for a lost transport.
- Mobility: sealed envelopes carry a versioned certificate over bundle identity and capture graph.
- Mobility: a committed example moves a continuation between two processes over loopback TCP.
- REPL: pure inferred types elide empty effect rows by default, and `:set +e` restores them.
- Tooling: one cold acceptance pass reseats artifacts, and a 60-program sentinel drives the fast gate.
- Maintenance: removed the parser-generator experiment with its frozen corpus, manifest, and hooks.

## 0.21.0 - Lapis

- Effect rows: multiset accounting preserves `mask` depth across calls and rejects insufficient handler stacks.
- Typechecker: datatype arguments are invariant, preventing multiplicity widening; copy-on-write `Array` remains covariant.
- Type inference: closed local values generalize per use; computations and captured values remain monomorphic.
- Type inference: repeated under-applied type constructors share omitted phantom arguments within a signature.
- Deriving: `Lens` rejects generated accessors or values that collide with top-level names (E6074).
- Lint: added L0109 for recursive codepoint indexing that makes string scans quadratic.
- Optimizer: closed higher-order calls gain bounded ground specialization at `-O1` and `-O2`.
- Effect lowering: specialization preserves handler installers and forwarding behavior across every tier.
- Effect lowering: generated carriers cannot collide with standard-library constructors.
- Handlers: actual continuation use overrides stale operation grades when enforcing multishot safety.
- Effect accountability: added per-tier exclusion measurement and a downward-only free-monad population ratchet.
- Native builds: added `--direct-object` for one-link development builds; releases retain ThinLTO.
- Compile timing: separated LLVM object emission, compiler probes, runtime compilation, and linking.
- Arenas: promotion of mixed shared graphs is now linear.
- Runtime: hardened array sizing, continuation splicing, buffer fault parity, and float workspaces.
- Tail recursion: modulo-cons lowering now declines bodies observable through multishot resumptions.
- Content addressing: recursive-group hashes are rename-stable, and shape encodings delimit every numeric field.

## 0.20.0 - Sapphire

- Representations: one layout query decides storage, ABI, zero words, and ownership for every consumer.
- Compiler contracts: phase doors, inference solves, and prompt facts now fail closed.
- Typed Core: construction, verification, and reference-count insertion gained stages and named failures.
- Reference counting: borrowed parameters lower as true loans, so read-only traversals retain nothing.
- Memory: fixed two leaks, a shadowed match arm binder and a range expression in the syntax encoder.
- Strings and bytes: slicing is now a constant-time window rather than a copy.
- Strings: literals are static cells, allocated once and shared by every mention.
- Performance: layout and parse throughput improved, the adversarially nested case tenfold.
- Builds: native links select lld where the toolchain has it, so an artifact's bytes follow only from its inputs.
- Lint: a new rule catches the recursive codepoint scan that turns traversals quadratic.
- Effect tiers: shapes that used to fall to the free monad now hold the evidence tier.
- Effect rows: callbacks stored in data keep exact witnesses, and pure ones stay direct.
- Effect rows: an element row with no local witness compiles by subsumption with a warning.
- Effect lowering: a refused rewrite names the declaration and the form it stopped at.
- Handlers: one without a return arm now answers with its body's type, not an over-general scheme.
- Arenas: promotion preserves shared structure instead of copying it exponentially.
- Records: sum variants may reuse field names at different types.
- Records: partial sum reads and constructor spreads now fail during checking.
- Patterns: record arms can use `C { .. }` to ignore every field.
- Checker bootstrap: the Prism shadow now covers effect rows, parameterized effects, and generalization.
- Self-hosted parser: the whole corpus now parses to identical trees, with no known divergences.
- Parser handover: froze the oracle terms and recorded a receipt for the shadow's corpus run.
- Tier accountability: a gate diffs every lowering rung against the interpreter, corpus and fuzzed.
- Code index: hover facts no longer perturb definition identity.
- Store: every layer is sharded and bounds itself by entry count and bytes.
- Store: collection reports what it reclaimed, and a runaway layer is retired wholesale.

## 0.19.0 - Cobalt

- Lint: added `prism lint`, twelve Prism-written house rules with coded suppressions, JSON output, and an advisory mode.
- Packages: manifests gained release metadata and typed SPDX licenses; `check --licenses` audits dependencies.
- Diagnostics: top-level names that displace a prelude import now warn by default, with `strict` and `off` controls.
- Typechecker: constrained local functions now generalize once grounded; ungrounded ones stay monomorphic.
- Effect rows: pure and effectful closures can now share a collection when its consumer supplies their common row.
- Effects: duplicate operation names now fail on every checking path, with both owning effects named and labelled.
- Standard library: added `Control.Solve`, a union-find metavariable effect with a handler-selected join policy.
- Bootstrap: Prism now checks ground effect operations and principal rows under Rust's versioned scheme contract.
- Self-hosted parser: learned `let pat = value else fallback` and gained a native self-parse gate.
- Builds: compiler queries now use up to eight host threads, with sequential and parallel artifacts pinned identical.
- Reference counting: made ownership insertion linear over deep bind chains without changing the emitted Core.
- Cost gates: parity now pins interpreter steps and native allocations, catching output-preserving regressions.
- Accountability: CI now pins compaction size, throughput, memory, failed bets, and coverage.
- Example: added a second System F checker with ordered existential contexts and bidirectional subtyping.
- Documentation: rebuilt the Python-first tutorial from data and effects through projects and identity.

## 0.18.0 - Azure

- Code index: added `prism index`, a whole-program artifact of definitions and their edges, and the `/viewer/` page that browses by definition.
- Toolchain: added prismup, a version manager shipped as a static binary with each release; the installer delegates to it.
- Builds: native links now reuse cached runtime objects and report per-clang timing; CI routes clang through sccache.
- Diagnostics: added `prism explain CODE` and REPL `:explain`, one page per emitted code, plus did-you-mean corrections.
- Typed holes: added `check --at-hole` reporting, `--fill` for a sole exact-type candidate, and `run --defer-holes` turning reached holes into deterministic faults.
- Type search: added `prism search TYPE` over project and library interfaces by subsumption, and bounded `prism synth` whose candidates the checker re-verifies.
- Bootstrap: added `prism bootstrap check FILE`, a Prism shadow of the Rust checker reporting parity or the first diverging fact.
- Effect lowering: added the `tier-explain` dump, one sentence per region naming its rung and the recorded fact that forced it.
- Typechecker: lambda annotations now feed inference, and a call's result meets its expected type before its arguments, so lens construction typechecks.
- Patterns: added `let pat = value else fallback`, lowering identically to the equivalent two-arm match.
- Optics: added `#path a.b.c` and anchored `#path Type.a.b` lens literals, and compound path-update terminals like `{ s | hp -= dmg, cells.each *= 2 }`.
- Imperative: assignment left sides extend to `var`-rooted field and index paths, `var x : T := e` types the cell, and threaded state takes the same statements.
- Deriving: `Lens` emits type-qualified lenses when `Data.Optic` is in scope, derived contexts omit phantom parameters, and shared-field collisions report E6072.
- Parser: rewrote `Syntax.Parse` onto `let else`, a thousand lines shorter with byte-identical output, and adversarial nesting cost fell to linear.
- Standard library: added `Data.Optic` lenses and traversals with a `Control.State` bridge, replay-stable `Data.Intern`, and first-divergence `Data.Diff`.
- Example: refactored System F onto one anchored solver route, ambient-state statements, and factored operator rules.
- Documentation: folded optics, typed holes, and diagnostics into the spec, and package reference pages ship module sources so browser Run works.

## 0.17.0 - Cerulean

- Effects: rewrote the `State`, `Writer`, and `Fresh` runners in a cell style the fast tiers accept, moving idiomatic State to the evidence tier.
- Typechecker: fixed generic `var` cells silently losing polymorphism, so a cell over a signature variable now generalizes correctly.
- Typed Core: fixed a handler row merge that spelled one private cell effect two ways and refused cell-style runners under open rows.
- Effect confinement: confined the syntax-artifact decode region, so a program using `Syntax.Codec` stays direct outside the decoder.
- Performance: made JSON parsing and encoding linear by scanning bytes instead of codepoints; a 2.1 MB artifact decode fell from unbounded minutes to 167 ms.
- Parser robustness: layout blocks now spend the recursion budget, closing an unbounded-recursion hole on nested open `if` bodies.
- Parser accountability: committed the differential driver and a fourteen-axis depth ledger, probing acceptance below the budget and the structured refusal beyond it.
- Standard library: added `Data.UnionFind.Payload`, `Data.Name`, and `Data.Scope` as checker seeds with property-law coverage.
- Checker: added the `tc` package with the type, row, and scheme core, unification with occurs checks, and generalization, mirrored by the statics sketch.
- Example: the System F checker now resolves spellings to branded identities before checking, deleting its capture-avoidance machinery.
- Typst: split markup from code expressions in the types, added typed lengths, colors, and alignment, and a markup combinator layer.
- Spectra: the flagship deck is an introduction to Prism whose slides each reflect the code that builds them.
- Documentation: added the spec's deriving section with clause-and-instance tabs, a minimal masking treatment, and the book's Packages part.
- Packages: rebuilt tzdb as a real timezone library with a DST rule engine and doctested transitions.
- Testing: pinned the tagged-immediate integer boundary across interpreter and native backends.
- Packaging: fixed the macOS artifact linking against Homebrew's z3, which aborted on machines without the build host's brew tree.

## 0.16.0 - Aquamarine

- Self-hosted parser: added `Syntax.Parse` for files and expressions, with generated type/pattern control and Rust as the oracle.
- Parse diagnostics: added byte-exact spans, EOF/depth codes, and canonical expected-token sets.
- Parser accountability: froze versioned oracle and coverage artifacts and recorded performance and parity gaps.
- Content addressing: fixed ambiguous numeric encodings, moved to `prism-core-hash-v2`, and rejected old stores.
- Reflection: added `reflect fn` and `reflect type` to quote same-file declarations with leading comments.
- Strings: added dedented raw multiline `r"""..."""` literals with no escapes or interpolation.
- Patterns: allowed restricted `let` patterns before postfix `?`, preserving them through lowering and formatting.
- Formatter: fixed a one-element tuple losing its trailing comma in expression, pattern, and type position, which reparsed as a parenthesized value.
- Formatter: added `.prismfmtignore`, exempting digest-pinned sources from a directory walk while an explicitly named path is still formatted.
- Builds: added `prism build --watch`; verbose mode reports invalidation closure, Merkle impact, cache reuse, and timing.
- Effect planning: centralized reachability and thunk-flow facts in a stable `effect-plan` dump.
- Effect lowering: made every strategy rung forceable and recorded erasure as a separate artifact axis.
- Effect confinement: kept tracked thunk captures in selective free-monad regions and named every reason for widening.
- Tier invariance: expanded native parity and fuzz coverage across the complete lowering ladder and erasure modes.
- Semantics: extended the unverified Typst sketch with Core typing, effect rows, handlers, masks, and grades.
- Documentation: added a comparative beginner tutorial and tightened standard-library and compiler guidance.

## 0.15.0 - Turquoise

- Self-hosted front end: the lexer, interpolation, and layout are also Prism modules, differentially checked against the compiler's.
- Lexical faults: the Prism lexer refuses bad escapes, holes, strings, and digit separators at byte-exact offsets.
- Patterns: added alternation at any depth, and constructor, record, and tuple patterns in parameter position.
- Deriving: added ToJson and FromJson over the new Json module, and Plate for one-layer children and rebuild.
- Modules: a user definition now shadows a prelude name rather than replacing it, and an ambiguous name errors only where used bare.
- Syntax artifacts: added the `syntax-diagnostics` and `resolved-syntax` dumps, the latter joining checker facts by node identity.
- Content addressing: added a `core-identity` dump of a definition's hash inputs, with a Prism consumer that reproduces the hash.
- Standard library: added `Syntax.{Lex, Layout, Query, Diagnostic, Resolved, Identity, Walk, Analysis, Rename, Edit, Report, Cursor, Flow}`, `Control.{Layer, Rewrite}`, `Json`, and `Data.{Bind, IntMap, IntSet, Fixpoint}`.
- Traversal: an analysis or rewrite pass is now a local rule and a strategy over one children-and-rebuild interface, which a derived Plate instance supplies directly.
- Diagnostics: a Prism renderer draws the caret report, pinned byte-for-byte against the compiler's own on the refusal corpus.
- Identity: a file's bytes, its canonical tree, and a binder's name and index are each separately addressable.
- Types: added diagnostics for a field shared across constructors at conflicting types and for a record pattern omitting fields.
- Tier invariance: effect lowering declines a rung it cannot express instead of panicking, and no longer rejects a stored handler reached through a row-polymorphic call.
- Front-end performance: made the layout pass linear in input size and stopped the token layer rebuilding its tables per token.
- Robustness: the syntax codecs refuse hostile depths, bad spans, and duplicate node identities with a structured error.
- Compatibility: the previous release's syntax artifacts still decode and re-encode byte-identically.
- Runtime: fixed a print-buffer overflow for very large big integers.
- Caret rendering: fixed carets drifting or vanishing on lines containing non-ASCII text.
- Formatter: fixed dropped parentheses around the default, pipe, and composition operators, which could change how output reparsed.
- Packaging: dropped the Alpine `.apk`, which was glibc-linked and could not run on musl; the container image serves that platform.
- Internals: reorganized the compiler into a bottom-up Cargo workspace beneath the driver, preserving the former module paths.

## 0.14.0 - Teal

- Determinism: centralized compiler inputs and made parallel builds hash-stable.
- Typed Core: removed the erased optimizer; all middle-end passes now use checked Core.
- Types and effects: fixed mutual recursion, effect propagation, newtypes, and forwarding rows.
- Compiler API: defined the public surface and restricted backends to validated Core.
- Syntax: added stable JSON dumps and standard-library codecs for tokens and surface ASTs.
- Front end: unified commands on one explicit pipeline and improved deep-program scaling.
- Standard library: added `Control.Validate` and `Data.Frozen`; expanded core utilities.
- Entropy: added replay-aware OS `Entropy`, distinct from seeded `Random`.
- Identity: replaced raw digest strings with typed `Digest` values.
- Tooling: completed formatter and syntax-highlighting coverage.
- Packages: added Typst construction and Spectra presentation libraries.
- Native codegen: added an allocation-free `OrNull` representation.
- Soundness: fixed fallback pattern selection and clarified cache misses.
- Web: fixed incremental residents and added statically checked wasm exports.
- Examples: added System F, recursion-scheme, fold, and optics examples.
- Documentation: added design principles and an assurance matrix; corrected compiler docs.

## 0.13.0 - Emerald

- Contracts: added `logic fn`, `requires`, and `ensures`, discharged through an external SMT solver by `prism verify` as honest solver-oracle receipts.
- Totality: added checked `total fn`, explicit `assume total fn`, and a `decreases` ranking clause, with honest pending results for unsupported proofs.
- Durable replay: added `prism run --durable` for crash-safe logging and byte-identical resume, deterministic cut points (`--at-call`, `--at-op`), and `prism why-output`.
- Cross-platform determinism: added an identity matrix comparing Core hashes, traces, float bits, and query bytes across Linux x86-64, Linux ARM64, and macOS ARM64.
- Arenas: added `with_arena` and the `Alloc` effect for bump allocation with safe promotion of escaping values.
- Testing: added `test fn` and `prism test` with deterministic discovery, filtering, isolated execution, captured output, and JSON reporting.
- SIMD: added bit-stable two-lane `F64x2` and `I64x2` vectors across the interpreter and native backend.
- Standard library: added a `Math` constants module, `Data.Graph`, `Data.UnionFind`, and the `State`/`Reader`/`Writer`/`Fresh` effect modules.
- Stable data blocks: added a `migrations` table with `auto`/`version` routes, family-qualified `Vn.upgrade`/`downgrade` members, and a content-addressed lock manifest.
- Soundness and hardening: fixed a totality-shadowing hole, made `prism verify` fail on unproven contracts, and hardened package signing, the transparency log, and git transport.
- Documentation: documented the v0.13 surface with checked examples, ordered the standard-library reference, renamed the always-on module Base, and removed the bit-rotted in-browser REPL.
- Semantics: added an unverified Typst sketch of the Core terms and types.

## 0.12.0 - Viridian

- Typed Core: moved the back end onto witness-carrying Core with independent verification after every transformation.
- Semantic patches: added digest-pinned patch judging through the CLI and a JSON-lines service protocol.
- Differential fuzzing: added generation and shrinking of well-typed programs across effect-lowering tiers.
- Effect lowering drops obsolete switches for callback widening and continuation handling.
- Partial handlers: added typed forwarding for operations omitted from explicitly partial handlers.
- Typed holes: added structured type reports, ranked candidates, and opt-in deferred interpreter faults.
- REPL: made imports and declarations persistent, transactional, replaceable, and available to contextual completion.
- Concurrency: defined deterministic cancellation cleanup, joining, and scheduler-global failure behavior.
- Duplicate detection: added warnings for equal behavior hashes and accidental standard-library reimplementations.
- Documentation: added stable type spans, hoverable examples, stronger doctests, and checked standard-library examples.
- Verification: made typed effect lowering authoritative and added optimizer-equivalence gates across configurations.

## 0.11.0 - Jade

- Checked HIR: the high-level intermediate representation between typechecking and elaboration now carries every per-node fact in one dense artifact read through a boundary that a lint pass proof-checks, so elaboration re-derives nothing and an inconsistent fact is caught before use. `dump hir` prints it.
- Incremental compilation: checking is now a content-addressed query over persisted module interfaces and checked bodies. An implementation-only edit keeps an interface's digest stable and never re-checks its importers, so compile time tracks the semantic change rather than the size of the codebase.
- Build cache: compiled native objects and per-pass fingerprints persist and are reused across builds, with a downstream cache that skips any work whose inputs are unchanged.
- Observation trace: the interpreter, native builds, every forced effect tier, and replay share one canonical ordered trace of output, capability events, file commits, faults, and results. It is the single definition of "identical behavior" the caches and tier parity check against.
- Self-explaining rebuilds: six active durable query families, module check and post-lowering optimization through link, record why they recomputed or reused their results as lineage facts, and `prism lineage why-recompiled` explains a rebuild from their graph diff, offline, down to the semantic input that moved. The historical effect-query tag remains readable for old ledgers but has no active producer.
- Store crash safety: the content-addressed store's publication discipline is proven against injected crashes at every write stage; a torn write is never readable, retries converge, and immutable content survives divergent writers.
- Tensors: added elementwise math, matmul, and named-axis `sum`/`mean` reductions, all summed in source-loop order for bit-identical results across backends.
- Soundness: a polymorphic string-interpolation hole is now rejected with a diagnostic pointing at `show`, instead of being silently rendered as an integer and diverging native output from the interpreter.
- Examples: added a tree-walking interpreter, a stack bytecode VM, a simply-typed lambda-calculus checker, and a backtracking regex matcher to the gallery.
- Web: the playground gained a Godbolt-style "Show IR" view pairing checked HIR over Core.
- Internals: the formatter and error modules were split into focused files, the checked HIR gained committed byte goldens, and fast development gates (`just gate-dev`, changed-file routing) landed beside the authoritative cold gate.

## 0.10.0 - Malachite

- Effects: grades are now `never`, `once`, and `many`; retired grade words are identifiers again. Comprehensions fully discharge internal effects, and the unused CEK spike is gone.
- Surface syntax: a return annotation now writes its effect row after the result type (`: Int ! {Exn}`, with `: Int !` for an explicit empty row), and a multishot handler clause names its continuation after `resume` (`op(params) resume k => ...`) instead of trailing it as a parameter.
- Products: added unboxed tuples `#(a, b)` and records `#{ x : a }`, including matching, projection, hashing, codecs, and native lowering. Local products scalarize; escaping products box consistently across backends.
- Nullables: added allocation-free `OrNull(a)` with `Null` and `This(v)`.
- Flat storage: added `FloatBuf`, `IntBuf`, and `Data.FlatArray`, with bit-exact get, set, length, and blit operations using copy-on-shared updates.
- Tensors: added dense named-axis tensors over flat buffers. Transpose permutes strides without copying; reshape checks contiguity; `t[i, j]` supports typed multi-index reads and writes.
- Usage contracts: `@ once`, `@ portable`, and `@ noescape` are now checked. Contracts compose, remain erased before Core, and have coded diagnostics.
- Mobility: `Teleport.teleport` accepts a portable, at-most-once thunk, making movement a checked boundary that composes with replay.
- SIMD: reserved a stable, append-only 128-bit `SimdOp` registry for future backends
- Runtime hardening: all signed length, capacity, and clock arithmetic in the C runtime goes through checked helpers that abort on overflow instead of committing undefined behavior (array and buffer growth, string concatenation, bignum scratch sizing, nanosecond clock scaling).
- Diagnostics: compiler phases now share stable error codes and structured spans, labels, context, and suggestions. Core and FBIP reports use readable multiline output.
- Soundness: tightened handler coverage, duplicate-arm, arity, borrow-row, rigid-variable, effect-application, coeffect, and unboxed-product checks.
- Project diffing: bare `prism diff` compares Git `HEAD` with the working tree and reports semantic edits, dependent definitions, and compact source deltas.
- Identity: namespace roots now include definitions, shapes, classes, and instances. Continuations also bind Std, scheduler, and runtime identity, so incompatible resumes fail early; persisted identities must be regenerated.
- Stdlib fingerprint: the composed stdlib source now derives its imports from the embedded module table, bringing Cli, Data.FlatArray, Data.Ordered, Data.Tensor, Json, Teleport, and Time into the Merkle root (and their docs pages gain hash badges and inferred signatures); the root moved accordingly, and a coverage gate now asserts every embedded module contributes to it.
- Backend API: the shared `Isa` interface and generic emitter are public for out-of-tree experimental backends.
- Internals: added validated store hashes, typed resolver identities, named builtin ABI modes, effect-lowering mode enums, format-preserving manifest edits, leaner fixtures, broader CI

## 0.9.0 - Verdigris

- Coeffects: added postfix usage rows, with ten reserved facts in canonical hash order. `@ noalloc` is the first checked fact and replaces the former allocation syntax.
- Lineage: builds, runs, docs, and world timelines now share one typed, digest-addressed graph format with common rendering, verification, and diffing.
- Run lineage: recorded runs name source, Std, packages, compiler identity, arguments, capability inputs, outputs, and replay traces.
- Provenance: capability observations have canonical hashes. Replay mismatches identify the event index and expected operation.
- Lineage tools: `why`, `diff`, and `verify` explain outputs, compare sidecars, rehash available data, and optionally verify by replay.
- Certificates: successful replay and lineage verification can be stored as digest-named certificates; unknown claims are never trusted.
- Docs: documentation builds emit reproducible lineage manifests covering roots, pages, generator identity, and doctest output.
- Package world: `prism pkg check-world` reports package gates, public definition hashes, dependency conflicts, and baseline API changes.
- Usage reports: `dump usage-summary` emits allocation, in-place, borrow, effect, capture, and lowering-tier facts as TSV, Markdown, or JSON. Packages may gate a committed summary.
- CLI: twenty-six top-level commands were grouped into eleven commands plus `exec`, `lineage`, `pkg`, and `store` namespaces; legacy aliases were removed.
- Prism World: added a browser cellular universe whose laws, state, forks, and exported timelines use the same content and lineage machinery.
- Compiler stages: typed Core stages, one frontend runner, public Core Lint, and one `BuildIdentity` prevent wrong-stage routing and identity drift.
- Step ruler: `prism exec steps` reports observation step indices and totals, providing deliberate suspend points.
- Allocation diagnostics: failed `@ noalloc`, `fip`, and `fbip` checks now report concrete allocation witnesses from reuse-lowered Core.
- Comprehensions: guard-free comprehensions fuse into mapped collection with no effect-operation cells; guarded forms retain the general path.
- Stable wire: derived `Stable` instances carry compiler-computed shape digests. Stable envelopes reject wrong shape, kind, truncation, ordering, or trailing bytes.
- Bytes: expanded linearity, hostile-frame, copy-on-write, hashing, and UTF-8 parity gates. `string_of_bytes` is deprecated in favor of explicit validating or lossy conversions.
- Compile timing: `--time-compile` emits stable tab-separated phase timings and artifact keys on stderr without changing program output.
- Internals: builtin registries, binary codecs, Core traversal, CLI dispatch, and package-gate reports were consolidated into typed, canonical implementations.
- Soundness: row variables can no longer escape into a rigid row bound by an inner `forall`; malformed pattern views now report diagnostics instead of panicking.
- Native metadata: continuation frame instrumentation is opt-in, while content identity tables remain available to native builds.

## 0.8.0 - Chartreuse

- Package world: package universes are now reported by digest and gated in CI. The first gate is deliberately typecheck-only.
- Web gallery: added the schedule-map resident and tightened same-origin teleport. Receivers now handshake by identity and code hash before resuming; the interface is explicitly same-origin and does not provide cross-origin mobility.
- Instrumentation: source probes add named diagnostics whose bodies are skipped unless enabled, so disabled probes do not evaluate formatting work or perform side effects.
- Native mobility: native LLVM builds now carry continuation metadata, state-map rows, frame anchors, and optional entry-argument shadow frames. This identifies native frames by content-addressed code, without claiming arbitrary stack or register resume.
- Packages: source bundles are now loadable package artifacts. Published packages resolve through the signed package index, locked package and Std roots carry hash schemes, and path dependencies remain editable source.
- Packages: `packages/tzdb` is the first in-repo package seed, proving the publish/add/run path for data-as-package without freezing the real timezone database into Std.
- CLI: `prism run --examples` owns example discovery, stdin fixtures, retries, and aggregate failures. Ordinary `prism run file.pr -- args...` now forwards only program arguments.
- Surface cleanup: plain float comparisons use the numeric tower, negative integer literals work in polymorphic numeric code, and the deprecated dotted float operators warn through the normal deprecation path.
- Typechecker hardening: signature-written type variables stay rigid through renaming, closing a capture path between explicit `forall` binders and generated names.
- Verification tooling: Lean oracle fixtures are now compact hash manifests regenerated from source fixtures, eliminating the huge checked-in Core JSON diffs.
- Runtime plumbing: continuation code moved into its own runtime module, source probes gained their runtime gate, and the prelude has a message-carrying fatal hook.
- Compiler diagnostics: allocation checking now reports concrete witnesses for fresh constructors, uncertified callees, allocating primitives, indirect calls, and fresh closures.

## 0.7.0 - Saffron

- Mobility: suspend and resume a running program. `prism suspend --at N` pauses a run after N machine steps and writes the whole live continuation, its frame stack, its pending work, and every bound value, to a `kont` envelope; `prism resume` decodes it and runs to completion. The suspending run's output followed by the resuming run's output is byte-identical to one uninterrupted run. The envelope carries the program's namespace root as a bundle digest, so a continuation refuses to resume against code it was not captured in, and the same interpreter compiled to WebAssembly moves a running program between same-origin browser contexts, each re-verifying the bundle by hash.
- Types: a `Nat` kind for type-level dimensions. A parameter annotated `: Nat` ranges over compile-time natural numbers, so `Vec(a, n : Nat)` in `Data/Vec` carries an erased length index; dimensions unify by equality only, a length mismatch is a compile error naming both lengths, and there is deliberately no arithmetic on dimensions. An unannotated parameter still defaults to kind `Type`.
- Effects: named handler instances. `with f <- handler` installs a handler under a name and `f.op` dispatches to that instance, each desugaring to a fresh private effect so two instances of one effect never collide, with an escape check rejecting an instance that outlives its handler.
- Effects: per-operation grades. An effect operation is declared `fun`, `ctl`, or `final ctl`, and lowering-tier selection reads the grade per operation, so a multishot handler elsewhere in a program no longer drags an unrelated `var` loop off its fast tier.
- Effects: effect rows unify rather than subsume. Row equivalence is one unification relation over scoped labels with an open-tail variable and the old subsumption pass is deleted, so principal inference has a single rule and a handler-arm continuation row can no longer silently collapse to empty.
- Numerics: a real numeric tower with pinned, backend-invisible semantics. Integer literals take digit separators and scientific notation always denotes a `Float`, never colliding with unary minus; fixed-width `I64`/`U64` arithmetic wraps two's-complement, integer division truncates toward zero with the remainder taking the dividend's sign, and division or modulo by zero faults. Unary minus elaborates to a genuine `Comp::Neg` Core node rather than `0 - x`, so the `Float` lane is an IEEE sign flip preserving signed zero and every lane is byte-identical across the interpreter and both native backends. Negative literals on unsigned or non-numeric types are rejected at the caret.
- Numerics: floating-point transcendentals are owned rather than borrowed from the platform. Every elementary function routes through a `prism_m_*` wrapper over a vendored double-precision libm compiled `-ffp-contract=off`, and the native backend and the interpreter call the same object, so a transcendental is bit-identical on every backend by construction. The contract is determinism, not correct rounding.
- Numerics: `Data/Checked` layers the four Rust-style safe families over the raw operators through one `Checked` class, `checked_*` returning `None` exactly on overflow or a zero divisor, `saturating_*` clamping to the crossed lane bound, and `wrapping_*`/`overflowing_*` naming the wrap the raw operators already have.
- Incremental: effectful durable memos. `run_incr_durable_replay` records each memo's output beside its result and replays it on a warm hit, so a derivation that prints when it fires is warmed from the snapshot without running its thunk yet reproduces its output byte-for-byte, lifting the pure-up-to-`Fail` restriction the durable form required.
- Streams: a pull sequence and whole-program fusion. `Sequence` builds a pull sequence on an explicit `Step` co-structure with the full combinator vocabulary over a first-class value, complementing the prelude's single-source push streams for pipelines that advance two sources in step; a whole-program fusion pass collapses a recognized producer-consumer pipeline into one loop with no `Step` cells at `-O2`.
- IO: binary file IO. `read_bytes` is a `FileSystem` capability that reads a file as raw `Bytes` and is recorded for replay, its own operation rather than a lossy detour through `String`, and `write_bytes` is an `IO` output; `Data/Bytes` adds hex and base64 codecs alongside string conversions.
- Stdlib: new modules. `Json` is a total JSON codec with exact-or-error number decoding, `Time` is a virtual-clock date and duration module, `Cli` is an applicative command-line parser where one description yields the parse, the help, and the usage, and `Data/Ordered` supplies a branded ordering witness for statically coherent ordered containers. The typeclass tower gains `Data/Foldable` and `Data/Monad`.
- Deprecation: a `deprecated` annotation line preceding a declaration, recorded in the program and warned at each use site, with the fixed-width and float dot-operator builtins as its first consumers.
- Runtime: the monolithic C runtime is split into focused, independently warning-clean modules behind `prism_internal.h`, `prism_int`, `prism_float`, `prism_string`, `prism_array`, `prism_sort`, `prism_io`, `prism_mem`, and `prism_effect`, each held to the same `-Werror` and clang-tidy bar.
- Web: branching timelines. A simulation's full state is snapshotted, scrubbed to any frame by replay, and forked to continue a perturbed run as a pure function of the state and the step count, served beside the playground with a live content-address viewer.

## 0.6.0 - Ochre

- Deriving: structural `Serialize`, `Stable`, `Hash`, and `Arbitrary` instances, a rounded-out `Ord`, and `Identifiable` (an identity starter pack expanding to `Eq`, `Ord`, `Hash`, and `Show`). `Hash` falls out of the content-addressing fold rather than a hand-written instance.
- Serialization: a `stable` block, the release's one new language surface, freezes a type's versioned rungs with generated up/downgrade converters and a per-rung shape-digest golden, so editing a frozen rung is a compile error. It rides a pure, total wire codec (`lib/std/Wire.pr`) with a digest-checked envelope, an adjacent-version ladder, and a property-tested roundtrip. Opt-in; transport is a capability.
- Store: an on-disk two-layer content-addressed store (anonymous Core plus a name/type metadata layer) where equal hash implies a byte-identical artifact, gated by a from-scratch-versus-incremental oracle. Verification caching records a passed check against its hash, so an unchanged definition re-runs no tests, doctests, or parity checks and the cost of a change tracks its Merkle closure.
- Store: cross-program instance coherence, where a divergent canonical instance for a `(class, head)` already bound elsewhere is a hard error before any write. Content hashes are unified on the pre-optimizer core and canonicalized under renaming and reordering, so a definition's identity is independent of optimizer level and only a behavioral change moves a hash.
- Packages: a `prism.toml` dependency table (a local path, a `git` URL plus tag, or a bare hash pin) with a format-preserving manifest writer and a terminal `prism.lock`, resolved as a Merkle closure over a transport that re-hashes every fetched object, with a git-backed store transport. A signed package-identity-to-root index and an append-only transparency log make a published root attributable and a silent repoint detectable. New verbs: `prism add`, `why`, `export`, `publish`, and `audit`.
- Showcase: `prism diff` reports what changed between two versions by content hash plus its dependents cone; `prism run --record` and `prism replay` capture and re-run a `.replay` trace bit-for-bit; `prism debug` steps a trace forward and back as a reverse-step debugger; and `prism attest` compiles through two independent backends and attests their output is byte-identical.
- Attestation: a parity certificate is a content-addressed attestation that two backends agreed on a program. `prism attest` emits one once the parity oracle passes, `prism audit` verifies it against the signed index, and a failed certificate blocks the audit.
- Incremental computation: a new `Incr` effect and `run_incr` handler build a demand graph whose memo nodes cut off early, a recomputed value whose content hash is unchanged does not disturb its dependents, so a small edit re-runs only the affected cone. `run_incr_durable` persists the memo table for a warm restart whose output is byte-identical to a cold run (`examples/leaderboard.pr`).
- Concurrency: structured cancellation in `Concurrent`. `cancel` is a cooperative unwind that runs each fiber's finalizers exactly once, `on_cancel` installs a finalizer, `try_await` returns `Completed`/`Was_Cancelled` rather than hanging on a cancelled fiber, and a `scope` is fail-fast, cancelling siblings and re-raising a failed task at the scope boundary.
- Testing: `deriving (Arbitrary)` and a seeded `Quickcheck` harness, replayable through the `Random` handler and reporting a counterexample with its seed, plus an `--accept`/`--bless` mode that rewrites stale expected-output blocks in `.pr` doctests in place.
- Soundness: the skolem-escape hole is closed, so an outer existential can no longer be solved to a skolem bound under an inner `forall`; the offending call is rejected at its own caret.
- Core: match compilation uses join points, so N guarded arms emit Core linear in N rather than 2^N copies, and a committed tier manifest pins each corpus program to the effect-lowering tier it hits, turning a silently defeated fast path into a CI failure.
- Runtime: two memory-safety checks (a reuse token's cell fitting its payload, and mutable-cell validity) are now always-on rather than debug-only, and native float printing is an in-repo shortest-round-trip formatter, so interpreter parity holds by construction rather than by libc agreement. `Replay` durability is append-only and exactly-once, so a resumed run never re-prints work already done.
- Web: a determinism scrubber, a boids swarm you drag backward and forward on a timeline where every frame is a pure replay of one run to its step index, served beside the playground and REPL (`just scrub`).
- Verification: the reference grammar drift-checks its keyword set against the lexer, and the JSON differential bridge distinguishes `Int`/`I64`/`U64` widths, so a fixed-width overflow divergence reaches the Lean oracle.
- Stdlib: a `Blit` class for bulk in-place copy, with `String` and `Array` instances.
- CLI: help output condensed to a tighter, scannable summary.
- Fixes: guarded-arm native codegen, the re-enabled native `Ord` sort kernel, and a same-named-module import that resolved to the importing file itself on a case-insensitive filesystem.
- Tooling: a Nix flake for a reproducible dev shell and build.

## 0.5.0 - Amber

- Types: row-kinded type parameters. A kind system (`Type`, `Row`, `Fun`) lets a type parameter range over effect rows (`type Cmd(a, e : Row)`); an unannotated parameter defaults to kind `Type`, so existing code is unchanged. With a Koka/Frank-style ambient-row discipline for effect operations, this makes effect-polymorphic handlers sound.
- Show: `show` is now a real typeclass method (`show : (a) -> String`) dispatched through the instance dictionary, not the type-directed compile-time generator it used to be. `deriving (Show)` produces the canonical structural instance: a record constructor prints with its field names (`T { f = v }`), a positional one prints `Name(v, ...)`, a nullary one its bare name, and a nested `String` renders quoted and escaped. Primitives (including `Unit`), `List`, `Option`, and `Result` carry instances, and a tuple gets a compiler-synthesized `Show` dictionary assembled from its components' instances. The `print`/`println` and string-interpolation renderer stays a separate total printer (an unresolved type falls back to the integer printer rather than demanding an instance) that inserts a top-level string raw, so `{x}` splices the string verbatim while `show(x)` quotes it; the derived instance and this printer are kept in lockstep by a consistency gate.
- Concurrency: cooperative async/await as a single handler, the new `Concurrent` stdlib module. An `Async` effect (`fork`/`yield`/`await`/`cancel`), buffered FIFO channels plus bounded channels with backpressure, and a structured `scope` nursery. Scheduling policy is itself a handler: `run_async` (FIFO) and `run_lifo` are two policies over the same effect, selected by `--scheduler cooperative|lifo` (or `PRISM_SCHEDULER`).
- Concurrency: a logical `Clock` capability (`now`/`sleep`) discharged by `run_clock`, threading a pure counter so time is virtual and runs are deterministic and replayable, a fifth capability beside `Console`/`FileSystem`/`Random`/`Env`.
- Concurrency: a deterministic cooperative schedule records and replays a concurrent run bit-for-bit (`examples/replay_concurrent.pr`). Capability-based sandboxing is documented (spec 7.8). `Preempt` is a reserved effect name for a future preemptive scheduler.
- Runtime: the whole-program CPS trampoline is now default-on, so a fiber that yields a million times runs in a 2 MB stack; a non-yielding fast path stays native. Opt out with `PRISM_TRAMPOLINE=0`.
- Verification: a Lean fixture runs the real scheduler core through the model's verified CEK machine, with `effect_tunnels` metatheory for a forked fiber's effects.
- Formatter: large declarations wrap canonically, one constructor/parameter/field per line and idempotently. `prism fmt` no longer descends into dotfile directories or `target`.
- Syntax: `without alloc`, a postfix signature suffix certifying a function and its whole call tree allocate no fresh heap cell. It carries the `fbip` check without `fip`'s linearity and bounded-stack requirements, composes with effect rows and `given` constraints, and rejects an offending allocation with a caret diagnostic. A terser `\ alloc` spelling (read as the result type with the `alloc` coeffect subtracted) is a checked-identical synonym, and the formatter now round-trips whichever spelling the author wrote instead of canonicalizing one to the other.
- Hashing: content-addressed Core. Every definition gets a behavior hash that commits to everything its compilation reads, so equal hash implies a byte-identical compiled artifact, plus structural shape digests for datatypes, effects, classes, and instances. The whole standard library folds to a single Merkle root, scheme-tagged `prism-core-hash-v1`. Exposed via `dump core-hash`, `dump shape`, and `dump stdlib-hash`; the stdlib docs carry the root as a fingerprint, and `tests/hash_parity.rs` gates the hash against the emitted LLVM IR.
- Hashing: a read-only inspection surface over the content-hash graph. `prism query` answers callers, transitive dependents, dependencies, and uses-of-type; `prism dump dupes` finds structural clones (definitions that hash identically); and `prism dump namespace` exports the two-layer store shape (the anonymous hashed layer plus a name/type metadata layer) in a versioned envelope. A per-type shape-digest golden gates format drift, generalizing the stdlib fingerprint to any type.
- Docs: a `prism docs` generator. Markdown API docs, one page per module, built from `-- |` doc comments and typechecker-inferred signatures, with rustdoc-style doctests (`--test` runs `prism` blocks in doc comments) and an mdbook preprocessor that live-checks code blocks. `--stdlib` renders the standard-library reference (the committed book Part III, CI-checked with `--check`).
- Web: an in-browser REPL, compiled to WebAssembly and served from the docs site (new `pages.yml` deploy).
- Fix: a dependency-graph scoping bug in type inference. The call-graph builder collected references by name without lexical scope, so a shadowed name could gain a spurious edge, merging a function into the wrong SCC and collapsing its inferred effect row. References are now collected scope-aware.
- Optimizer: `-O2` is now a distinct level rather than an alias of `-O1`. It runs a second inline/simplify iteration, so a call chain that only collapses to a single site after the first inlining round is still flattened. Both passes are idempotent, so the extra round is a no-op once a program reaches a fixed point.
- CLI: the environment knobs that tuned the optimizer and effect backends are now one canonical `DynFlags` set, read once at startup and threaded into the compiler instead of sampled deep inside individual passes. Each is also a CLI flag: `--no-native-effects`, `--no-trampoline`, `--core-lint`, `--opt-stats`, and `--dump-core SINK`, alongside the existing env vars.
- Internals: the experimental meta-continuation CEK effect backend is fenced behind a `cek-spike` cargo feature (off by default), so the path that is not yet validated against masking cannot be selected in a release build. The effect lowerer's two mutually-exclusive resume-reification modes are unified into a single enum, so a clause can no longer emit two encodings.

## 0.4.0 - Rust

- Runtime: an optional structural backstop for the native runtime, built with `-DPRISM_RT_DEBUG`. Every cell dereference asserts a non-null, aligned, live heap pointer and every field read an in-bounds index, aborting with a diagnostic on a codegen or refcount bug instead of corrupting memory. It compiles out by default at zero overhead, needs no sanitizer toolchain, and a new CI step re-runs the parity corpus under it.
- Effects: the effect-lowering fast-path matchers now surface drift in release builds. A matcher that accepts a clause but finds its continuation-erasure post-condition violated still falls back to the correct non-fused lowering, but prints a one-time stderr warning, silenced by `PRISM_QUIET`, instead of degrading silently. Debug builds keep the loud assertion.
- Soundness: regression tests pin two properties. A `var`-using closure smuggled out through a call that returns it slips past the syntactic escape check, but its arrow row still carries the var's private effect, so principal inference rejects it as unhandled before the in-place lowering runs. And `Array` has copy-on-write value semantics, the property that makes the covariant treatment of `Array` element types sound.
- Hygiene: stop tracking stale codegen artifacts and ignore `*.bc`/`*.o`, so an in-tree build no longer leaves committable files.
- CLI: project builds now write the binary and its intermediates into a `target/` directory at the package root, rustc-style, instead of the current directory; `-o`/`--out` still wins and single-file builds are unchanged. A new `prism clean` removes that directory.
- Optimizer: the mid-level Core-to-Core tier is now a composable pass framework in the spirit of GHC's `CoreToDo`. One shared traversal replaces the hand-rolled Core walkers, and passes run from an ordered, level-keyed pipeline gated by a Core Lint well-formedness check, idempotence, and per-pass telemetry alongside the triple-backend parity oracle. The pipeline spans two stages around effect lowering, and the simplifier runs in the late stage on purpose, since running it before lowering degraded var/State fusion. A new `-O`/`--opt` flag selects the level: `-O0` is representation only, `-O1` (the default) adds dictionary specialization, a gentle simplifier, a bounded inliner, and scalar common-subexpression elimination, and `-O2` currently equals `-O1`. Compiled behavior at every level is byte-identical under the parity oracle.
- Optimizer: a new `--passes` flag drives the tier with an explicit ordered pass list, the LLVM `opt -passes=` / GHC `CoreToDo` analogue, overriding the `-O` level rather than augmenting it. The parser rejects an unknown or mis-staged pass name.
- Effects: the nondeterministic IO inputs are now real, handleable capability effects rather than untracked builtins. `read_int`/`read_line` perform `Console`, `read_file`/`file_exists` perform `FileSystem`, `rand` performs `Random`, and `getenv`/`args_count`/`arg` perform `Env`, so a function's row names which part of the world it reads, closing a soundness gap where these inputs were typed pure; the output file builtins now carry `! {IO}` too. The surface is unchanged: the inputs stay callable as prelude wrappers, discharged by a default tail-resumptive `run_io` world handler wrapped around `main` at zero cost. `Console`/`FileSystem`/`Random`/`Env` are now reserved effect names.
- Packaging: the macOS Apple Silicon binary now references the unversioned z3 and zstd dylibs rather than the exact versioned names baked in at build time, so it runs against whatever current z3 Homebrew provides; the 0.3.0 binary aborted at launch on a different z3 minor version.
- Effects: record and replay over the capability effects, a new `Replay` stdlib module. `record(action)` runs an action against the real world, logging every observation into an opaque trace and returning `(result, trace)`; `replay(trace, action)` re-runs it performing no real IO, discharging each operation from the trace. Replaying a recorded trace reproduces the original result.
- Effects: a `replayable` function annotation, orthogonal to `fip`/`fbip`, accepted only when the inferred effect row stays within `{Console, FileSystem, Random, Env, Exn, Fail}`; a row containing `IO` or any user-defined effect is rejected with a caret diagnostic. It certifies a function is reproducible from a recorded trace.
- Effects: durable record/replay in the `Replay` module. `serialize`/`deserialize` round-trip a trace through a total text format, and `durable(path, action)` is a crash-recoverable driver that replays the persisted prefix performing no real IO, then performs and persists each new observation, so a crash leaves a recoverable log. The flagship `examples/durable.pr` demonstrates crash and resume across two runs.
- Effects: console output is now an interceptable capability, so a durable resume no longer re-prints work it already did. `print`/`println` perform a new `Output` effect, discharged to the real printer by `run_io`, dropped by `replay`, and replayed-then-performed-once by `durable`. The routing is scoped to programs that `import Replay`; everywhere else `print`/`println` keep their `! {IO}` row, and `eprint`/`eprintln` and the file builtins stay `! {IO}`.
- Dependencies: `toml` 0.8 to 1.1, `wasm-bindgen` 0.2.125 to 0.2.126, `rustyline` 18.0.0 to 18.0.1, and `actions/checkout` 6 to 7.

## 0.3.0 - Vermilion

- New surface syntax, every form sugar over the existing core:

| Sugar                           | Desugars to                                                                                    |
| ------------------------------- | ---------------------------------------------------------------------------------------------- |
| `x += e` (and `-=`, `*=`, `%=`) | `x := x <op> e`                                                                                |
| `while cond do <block>`         | `repeat_while(\() -> cond, \() -> <block>)`                                                    |
| `loop <block>` (may `break`)    | `repeat_while(\() -> true, \() -> <block>)`                                                    |
| `loop <block>` (no `break`)     | `forever(\() -> <block>)` (bottom-typed: never returns)                                        |
| `break` / `continue`            | `final ctl` perform of an internal `Break`/`Continue` effect, handled at the loop              |
| `return e`                      | `final ctl` perform of an internal `Return(a)` effect, handled at the function body            |
| `a ^ b`                         | `pow(a, b)`, the `Pow` class method (`Int` instance bignum-multiplies, `Float` is `pow_float`) |
| `a[i]`                          | `index(a, i)`, a failable read dispatched on `a`'s head type (`Elem ! {Fail}`)                 |
| `a[i] := v`                     | `a := index_set(a, i, v)`, the in-place (FBIP) setter, rebinding the `var`                     |
| `a[i] += e` (and `-=`, `*=`)    | `a[i] := a[i] + e` (the read makes it `! {Fail}`)                                              |
| `f(args, using d)`              | explicit instance selection (the old `f[d](args)`), `f`'s callee wrapped in the chosen dict    |

- Indexing `a[i]` / `a[i] := v` / `a[i] += e` over `Array` (Int key), `HashMap` (String key), read-only `String` byte, and `List`, dispatched at elaboration on the receiver's head type (no new class). A missing index performs `Fail` (`a[i] : Elem ! {Fail}`), so it composes with `??`/`?.`/`default`; writes are FBIP-in-place when uniquely owned, and nested `grid[i][j] := v` composes.
- Explicit instance selection moves from `f[name]` to `f(args, using name)`, freeing `[]` for indexing and converging override with first-class dictionary passing; `using` is reserved.
- Instance coherence: each `(class, type-head)` has one canonical instance that implicit resolution always selects, so ambiguity-at-use is gone. A lone instance is canonical by default; when several share a head one is named with a top-level `canonical Class(Head) = name`, and two undesignated instances are a coherence error at definition (caret plus designation hint). `f(args, using name)` stays the visible override, and a `newtype` is the way to a different default. No Core, runtime, or backend change, so the parity oracle is byte-identical. `canonical` is reserved.
- A right-associative power operator `^` (tighter than `*`), the method of a new `Pow` class: `2 ^ 10` is bignum-correct `Int`, `2.0 ^ 10.0` is `Float`, mixed `Int ^ Float` a type error. The prior integer `pow` is now `int_pow`.
- Imperative loops (`while`/`loop`) lower to a tail-recursive prelude driver (constant stack, no per-iteration allocation), an unconditional `loop` to the bottom-typed `forever`. `break`/`continue`/`return` compile to non-resumable performs of internal, fully-handled effects, so none surfaces in a function's row, and a loop installs a handler only for the keyword it uses. The prelude's old `while` is now `repeat_while`.
- Principal effect-row inference: a lambda delimits its effects onto its own arrow row, the arrow is covariant in that row (a pure function fits any effectful context via row subsumption), and the call-graph set pass is dropped as a row seed so the inferred row alone determines the effect set. Builtins carry their effect row on the type, so inference attributes `IO`/`Exn`/`Fail` directly; rows display in canonical name-sorted order; and definitions are inferred in dependency-SCC order so a forward reference sees a generalized type.
- `mask` over the sole handler of an effect now leaves the operation genuinely unhandled (the label stays in the row) instead of inferring it pure and hitting an effect-reconciliation ICE at lowering.
- Two source warnings (the prelude is exempt): an unused local binding and a name shadowing one in scope (a leading `_` and a consuming rebind `let s = f(s)` are exempt). Annotations are name-checked uniformly across parameters, returns, constraints, and rows: an undeclared effect or constructor is a hard error, and an annotation broader than the inferred row warns.
- Standard library split into on-demand modules under `lib/std` (`Data.Char`/`List`/`Map`/`Maybe`/`Result`/`Set`/`String`), shrinking the always-loaded prelude; `Set` gains `set_union`/`set_intersection`/`set_difference`, and a project may replace the built-in prelude via `[package] prelude` in `prism.toml`.
- CLI: a bare `prism program.pr` compiles a single file to a native binary named after the source (`-o` overrides, `--mlir` selects the backend); `prism build` is the project verb (nearest `prism.toml`) and interpreting is explicit via `prism run`.
- Local monadification confines the free-monad form to the component entangled with an escaping effect, keeping unrelated functions on their fused evidence/state path and falling back to whole-program lowering only when the split is unclean. The fallback now warns on stderr by default (silence with `PRISM_QUIET`), naming the functions that lost fusion.
- Constant-stack effect handlers: a closed free-monad handler is driven by one self-tail-recursive `{n}@region` loop, so a tail-resumptive or function-answer state handler resumes via `musttail` in constant native stack (a `perf_gate` `State` loop goes from ~10^5 to millions of iterations in a 2 MB stack). On by default (opt out with `PRISM_NATIVE_EFFECTS=0`); it changes the driver, not the one-`EOp`-cell-per-operation reification.
- Compiler-internal correctness, with no change to accepted programs or output: existential scope is enforced unconditionally at `solve`; numeric defaulting is deferred to one pass at generalization; and FBIP reuse becomes a scoped `WithReuse`/`Reuse` core node, making free-once and spend-at-one-allocation well-formedness properties of the term.
- The Lean core model (`models/`) grows from a substitution small-step into a mechanized CEK machine proved to implement a big-step semantics, with unique normal forms, a progress trichotomy, and effect progress/unhandled lemmas, all `sorry`-free over `propext`/`Quot.sound`. It runs as a third differential oracle via a new `prism dump core-json` phase, checked against the interpreter across a fixture corpus.
- Hardening: the bignum allocator is overflow-checked like every cell, each builtin's calling convention is derived from an exhaustive `Builtin` method (so a new builtin cannot ship without declaring its ABI), and the reference grammar is single-sourced in `models/grammar.ebnf`, sliced into the spec by mdbook anchors.

## 0.2.0 - Garnet

- Fixed-width bitwise and shift builtins on the I64/U64 lanes: `i64_and`/`i64_or`/`i64_xor`/`i64_shl`/`i64_shr` and their `u64_*` counterparts. and/or/xor share one bit pattern across lanes; `i64_shr` is arithmetic, `u64_shr` logical; shift counts are taken modulo 64.
- `system(String) -> Int` runs a shell command and returns its exit code, and `eprint`/`eprintln` write to stderr, so a program can drive external tools and emit diagnostics off the stdout stream.
- Superclasses: a class may declare another as a superclass (`class Ord(a) given Eq(a)`). Each instance carries a resolved superclass dictionary as a leading field of its dict cell, and a `given Ord(a)` constraint discharges an `Eq(a)` obligation by projecting it, found automatically from the instances in scope. The prelude's `Ord` now requires `Eq`.
- Growable mutable `Array(a)` (`array_new`/`array_empty`/`array_len`/`array_get`/`array_set`/`array_push`), an ordinary reference-counted heap cell so drops recurse into its elements. `array_set` and `array_push` write in place when the array is uniquely owned (FBIP) and copy otherwise; `array_push` doubles capacity when full, so appends are amortized O(1). The prelude adds `array_of_list`.
- `string_of_array` and the prelude `concat_all`/`array_of_list` build a string from many chunks in a single allocation, replacing the quadratic right-nested `concat` chain.
- Prelude `HashMap(v)`: a separate-chaining hash table with String keys built on the growable array (`hm_new`/`hm_insert`/`hm_lookup`/`hm_member`/`hm_get_or`/`hm_keys`/`hm_values`/`hm_size`/`hm_to_list`/`hm_delete`/`hm_from_list`/`hm_adjust`), doubling its bucket count past load factor 1. Keys hash by a fixed-width FNV-1a written in the language, so iteration order is a deterministic function of the inserts.
- O(1) byte access: `byte_at`/`byte_len` (UTF-8 unaware) and `string_of_bytes`, so a lexer or hash scans raw bytes in linear time. `array_pop` rounds out the array API, and `array_foldl`/`array_to_list` are added to the prelude.
- Surface fixed-width arithmetic: `i64_*`/`u64_*` `add`/`sub`/`mul`/`div`/`rem`/`cmp` (wrapping, no bignum promotion), enabling a real fixed-width hash in userland.
- Higher-kinded types: a class parameter may range over a type constructor (kind `* -> *`), applied as `f(a)` in method signatures, with instance resolution keyed on the head constructor. The prelude adds the `Functor`/`Applicative`/`Monad`/`Foldable`/`Traversable` tower with `List` and `Option` instances. `fmap`/`traverse` are effect-polymorphic, so the per-element effect row threads through instead of an `Applicative` wrapper (effects, not do-notation).
- String-utility prelude: character classifiers (`is_digit`/`is_alpha`/`is_alnum`/`is_space`/`is_upper`/`is_lower`, `to_upper_c`/`to_lower_c`), `starts_with`/`ends_with`/`contains`/`index_of`, `to_upper`/`to_lower`/`trim`, and `args()`.
- `prism fmt` separates top-level declarations with a blank line.
- Editor tooling: a dependency-free Neovim highlighter under `scripts/nvim/` (an `ftdetect/` filetype map for `*.pr` plus a `syntax/` highlighter), with its keyword set mirrored from `src/lex/token.rs` so it tracks the lexer.
- A project and module system. A `prism.toml` manifest (`[package] name`, `[bin] entry`) plus a `src/` tree make a multi-file project that `prism run`/`build` compiles, resolving module paths from the project root rather than the entry file's directory (single-file invocation is unchanged). Name resolution now canonicalizes every top-level definition to a module-qualified symbol (`Data.Map.insert` for exports, `Data.Map@helper` for privates), so qualified references (`M.x`) reach disjoint namespaces and two modules may export the same short name and coexist; selective imports (`import M (a, b)`) bring only the listed names into bare scope, and `pub` controls what an importer can reach. Instances record their defining module: an orphan instance (defined apart from both its class and its type) and instances overlapping across modules are reported as warnings, and an ambiguity names each candidate's module.
- Module-system follow-ups: `pub import M (x)` re-exports the named items through the importing module, with chains resolving transitively to the original definition; a module's full dotted path qualifies a reference (`Geo.Util.one`), not only its last component (`Util.one`); and orphan/overlapping-instance warnings render with a source caret when they point into the program being compiled.
- Static `fip`/`fbip` checking of the FP^2 discipline. `fbip` proves zero fresh allocation and that an annotated body calls only annotated, allocation-free functions; `fip` additionally proves linearity (each owned non-immediate binding consumed at most once, checked on the source term with scalars exempt) and bounded stack (every recursive call in the call-graph SCC is a tail call or a single tail-modulo-cons/-add). The tail/TRMC classification is shared with codegen (`src/core/tailrec.rs`), so an accepted `fip` function always lowers to a loop; `fip` may call only `fip`, `fbip` may call either. Recursive accumulator/TRMC functions like `rev_onto` and `bump` now type-check as `fip` and run in constant heap and stack.
- A cyclic superclass hierarchy (`class A given B`, `class B given A`) is now reported as a `superclass cycle: A -> B -> A` error at class-construction time, instead of overflowing the stack the first time the chain is walked at a use site.
- Pattern coverage now treats an irrefutable `if true` guard as always-matching: such an arm completes exhaustiveness like an unguarded one (no spurious non-exhaustive error) and shadows any later arm (which is reported unreachable). Fallible guards keep their conservative non-covering treatment.
- The `fip` bounded-stack rejection now explains when a function joins the tail-recursion group only because another function flows as a first-class value (a capture) rather than through a direct call cycle, pointing at the fix (call directly or annotate `fbip`). The set of accepted programs is unchanged; only the diagnostic is sharper.
- Rank-N polymorphism is predicative: a `forall` written directly as a type-constructor argument (`List(forall a. (a) -> a)`) is now rejected at the annotation with a clear "impredicative type" message naming the constructor, instead of surfacing later as a confusing `expected a, got Int` mismatch from a leaked rigid variable. Higher-rank types remain available as function parameters, results, and declared data fields (a polymorphic field carries a `forall` through a generic container).

## 0.1.0 - Opal

Initial release.

- Strict, impure functional language with ML-family surface syntax: ADTs, pattern matching, parametric polymorphism, and a prelude of `Option`/`Result`/`List`/`Map` combinators.
- Hindley-Milner type inference with bidirectional, higher-rank (rank-N) checking and subsumption.
- Type classes by dictionary passing, with named instances and `deriving (Eq, Ord, Show)`.
- Algebraic effects and handlers: inferred, extensible effect rows via row polymorphism; multishot `resume`; `final ctl` non-resumable clauses; scoped/masked handlers and forwarding.
- Evidence-passing compilation of handlers, with tail-resumptive clauses lowered to direct calls and a free-monad fallback when effects escape tracking.
- Exhaustiveness and redundancy checking, plus decision-tree pattern-match compilation.
- First-class optics: record-update paths, view patterns, bidirectional pattern synonyms, and `deriving (Lens)`.
- Stream fusion: effectful producer/transformer/consumer pipelines fuse to zero intermediate allocations.
- Verse-inspired failure model (`fail`, `guard`, `??`, `?.`, `transact`) and structured error handling, both built on effect handlers.
- Deterministic memory management via Perceus reference counting with in-place reuse (FBIP), no garbage collector.
- Call-by-push-value core in A-normal form with tail-call optimization and tail recursion modulo cons.
- Three backends kept byte-identical: a tree-walking interpreter, native code via LLVM, and a text-MLIR backend.
- Lean model of the core with a machine-checked determinism theorem.
- Compiles to WebAssembly, so the language runs in the browser.
- Tooling: interactive shell, `run`, `build`, `check`, `fmt`, and phase `dump`.
