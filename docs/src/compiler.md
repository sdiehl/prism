# The Prism Compiler {#the-prism-compiler}

This document describes the `prism` compiler, from source text to native binary across its three backends.

## 0. Design Principles {#design-principles}

Fifteen ideas structure the whole compiler. Everything later in this chapter is one of them worked out in detail; this section is their high-level, stable summary.

0. **The World is an Effect.** The unfortunate existence of reality intrudes on our pure functional fun, so the best we can do is constrain the world's heterogeneous effects and categorize them in a principled way. Prism makes that compromise explicit: effect rows delimit the world's authority, totality evidence says whether a computation comes back, traces pin what crossed the boundary, content hashes name the program and the artifacts that emerged, and lineage records the causal path between them. Once every intrusion from the real world is typed, pinned, or named, the result is finally _truly_ pure. And finally then our programs can safely never be run. [^p-accountability]
1. **Determinism is the contract.** Every observable behavior of a compiled program is a pure function of the source and the pinned input trace. The effect-lowering strategy, the optimization level, the backend, the scheduler, and the compiler's own prior workload are cost decisions and must be unobservable. Replay, content addressing, and cross-backend attestation are corollaries of this one theorem, not features beside it.[^p-determinism]
2. **One semantic pipeline, whole-program.** Modules are checked independently for incrementality, but they compose into one merged program before the middle end, so specialization, effect strategy, closure planning, and reachability range over everything at once. Module artifacts join the whole-program path; they never route around it.[^p-wholeprogram]
3. **Representations carry the design.** Each phase lowers into a representation that can express strictly less than the one above it: sugar becomes unrepresentable after desugaring, unresolved names after resolution, implicit choices after checking. A decision made once is never reopened downstream, and a missed lowering is a compiler type error rather than a runtime surprise.[^p-representations]
4. **The core is call-by-push-value in A-normal form.** Values and computations are syntactically distinct, so every effect operation, allocation, and evaluation-order decision sits in a distinguished position. This is what makes the middle-end passes tractable and is where the language's meaning and its content-addressed identity are fixed.[^p-cbpv]
5. **The checker decides; elaboration transcribes.** Bidirectional type and effect inference resolves every implicit choice, records it as a checked fact keyed by node, and no later pass makes a type-system judgment again. Effects are principal row types solved by unification, never silently widened.[^p-checker]
6. **The middle end carries witnesses and is independently verified.** Transformations run over a typed Core whose phase markers make illegal stagings unrepresentable, and an independent verifier re-checks scope, type, effect, handler, and reuse witnesses at every phase transition. This is translation validation: verify each output, rather than prove each pass.[^p-verify]
7. **Effect lowering preserves observations.** One typed pass can erase local handlers, thread evidence and state, or represent resumptions as continuation cells. The source and pinned input trace determine all observable behavior. Differential tests check that the representation preserves this contract.[^p-effects]
8. **Memory is garbage-free reference counting with reuse.** Ownership is inserted as explicit dup/drop operations, verified balanced on every path, and matching allocations reuse cells in place, so functional updates compile to mutation without a tracing collector.[^p-perceus]
9. **Identity is content-addressed; incrementality is memoization.** Definitions, interfaces, and artifacts are named by hashes of their semantic content, so an edit invalidates exactly its dependency closure and a build is a demand-driven query graph with early cutoff.[^p-content]
10. **Backends render; the emitter decides.** One shared emitter owns every semantic decision, and a backend is only instruction spelling behind a small trait, so targets cannot drift apart semantically and their agreement is a continuous cross-check. The interpreter, consuming pre-lowering Core, is the reference oracle every native backend must match byte for byte.[^p-backends]
11. **The store remembers; it does not decide.** A cached artifact may accelerate the canonical pipeline only when its identity and phase invariants validate. A cache hit can reuse an answer; it can never become a second semantic authority or invent an answer the uncached compiler would not produce.
12. **Every guarantee names its witness.** A phase type, an independent verifier, an interpreter comparison, a Lean theorem, a solver receipt, a digest, and a replay certificate establish different things. Every claim says which witness supports it, what that witness checked, and what remains trusted; no claim is allowed to grow stronger in the retelling.
13. **Nothing is ambient; every dependency is data.** The world a program touches is spelled in its row; the moments it observes are frames in its trace; the identity of a definition is the hash of its semantic content; the origin of every artifact is an edge in its lineage. What is not declared cannot happen within the guarantee; what happened can be replayed; what exists can be named; what was produced can be traced.[^p-no-ambient]
14. **The compiler should be fun to hack on.** If it is not fun, what is the point? Prism does not need to be useful or do anything in particular; it just needs to be fun.

[^p-accountability]: "Effect" in this principle is the broad semantic sense, not a claim that determinism and termination are surface row labels. Prism realizes the account through separate mechanisms: the effect row bounds permitted authority, totality analysis records what is known about return, the trace fixes actual external observations, deterministic semantics relates those inputs to one result, hashes name exact content, and lineage records the claimed relation and whatever validation or replay evidence was actually obtained. A digest alone does not prove behavior; each part is weaker alone, and lineage must say honestly when an edge was recorded, rehashed, structurally checked, or replay-verified.

[^p-determinism]: The oracle discipline is differential testing ([McKeeman, 1998](bibliography.md#mckeeman-1998)); the replay-as-contract stance is shared with record-and-replay debuggers such as rr and with deterministic-simulation testing as practiced by FoundationDB.

[^p-wholeprogram]: Whole-program compilation as the semantic baseline follows MLton ([Weeks, 2006](bibliography.md#weeks-2006)) and Stalin, Prism's two direct compiler precursors; the join of separately checked modules into one optimized program deliberately trades separate codegen for cross-module truth.

[^p-representations]: Phase-indexed syntax follows the "Trees that Grow" technique ([Najd & Peyton Jones, 2017](bibliography.md#najd-peytonjones-2017)); the discipline of making illegal states unrepresentable at each stage is the ML tradition's, and GHC's Core-after-desugar boundary is the direct precedent.

[^p-cbpv]: Call-by-push-value is Levy's calculus ([Levy, 2004](bibliography.md#levy-2004)); A-normal form is from [Flanagan et al. (1993)](bibliography.md#flanagan-1993).

[^p-checker]: Bidirectional higher-rank inference follows [Dunfield & Krishnaswami (2013)](bibliography.md#dunfield-krishnaswami-2013), with local type inference tracing to [Pierce & Turner (2000)](bibliography.md#pierce-turner-2000). Principal row-typed effects follow Koka ([Leijen, 2017](bibliography.md#leijen-2017)). Type classes compile by dictionary passing ([Peterson & Jones, 1993](bibliography.md#peterson-jones-1993)); pattern matches compile to decision trees ([Maranget, 2008](bibliography.md#maranget-2008)).

[^p-verify]: The lint lineage is GHC's Core Lint; the verify-each-output stance is translation validation ([Pnueli, Siegel & Singerman, 1998](bibliography.md#pnueli-1998); [Necula, 2000](bibliography.md#necula-2000)).

[^p-effects]: Algebraic effects and handlers descend from [Plotkin & Pretnar (2009)](bibliography.md#plotkin-pretnar-2009). Prism combines evidence passing ([Xie et al. (2020)](bibliography.md#xie-2020), [Xie & Leijen (2021)](bibliography.md#xie-leijen-2021)) with explicit continuation queues ([Kiselyov & Ishii, 2015](bibliography.md#kiselyov-ishii-2015)).

[^p-perceus]: Garbage-free reference counting with reuse is Perceus ([Reinking et al., 2021](bibliography.md#reinking-2021)), with frame-limited reuse ([Lorenzen & Leijen, 2022](bibliography.md#lorenzen-leijen-2022)); the in-place discipline continues in FP^2 ([Lorenzen, Leijen & Swierstra, 2023](bibliography.md#lorenzen-fp2-2023)); the destination-passing tail lowering is tail recursion modulo cons ([Bour, Clément & Scherer, 2021](bibliography.md#bour-clement-scherer-2021)).

[^p-content]: Content-addressed definition identity is Unison's founding idea; the demand-driven query graph with early cutoff follows the incremental architecture of rustc's query system and Salsa, and the immutable content-addressed store echoes Nix.

[^p-backends]: The one-emitter-many-spellings seam is Prism's own, spelling into LLVM ([Lattner & Adve, 2004](bibliography.md#lattner-adve-2004)); the reference-interpreter-as-oracle discipline is differential compiler testing ([McKeeman, 1998](bibliography.md#mckeeman-1998); [Yang et al., 2011](bibliography.md#yang-2011) is the modern exemplar).

[^p-no-ambient]: A definition's “behavior hash” is the digest of its canonical elaborated Core and semantic metadata, not a proof that extensionally equivalent programs share a hash. Replay likewise requires a recorded trace. The principle is that an influence cannot remain unnamed while still being covered by Prism's guarantee, not that reality has ceased to contain surprises.

## 1. Architecture {#architecture}

Compilation is one semantic pipeline from source text to a native binary. Durable queries memoize boundaries where reuse is proved equivalent to the whole-program path: module interfaces, checked bodies, and HIR, plus SCC optimizer and backend artifacts. The whole-program merge remains the semantic join (module artifacts compose into it, never around it), and within the middle end the verified typed Core is the transformation authority; the raw merged Core persists as its erased content-identity and compatibility view. Each phase lowers into a representation that can express strictly less than the one above it, so a decision made once is never reopened downstream.

| Phase                                                 | Role                                                                                                                          | Resulting invariant                               |
| ----------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------- |
| [Lex](#lexing-and-layout)                             | text to tokens, then layout                                                                                                   | block boundaries are explicit                     |
| [Parse](#parsing)                                     | tokens to surface AST                                                                                                         | syntax is structured; names remain unresolved     |
| [Resolve](#name-resolution-and-modules)               | load imports, canonicalize names, merge                                                                                       | every reference has one globally unique target    |
| [Desugar](#desugaring)                                | surface sugar to core surface                                                                                                 | surface-only nodes are uninhabited                |
| [Check](#type-and-effect-inference)                   | type and effect inference                                                                                                     | types, rows, kinds, and evidence are fixed        |
| [Elaborate](#elaboration)                             | surface to [CBPV / ANF core](#the-core-calculus) (match compilation, [pattern-match compilation](#pattern-match-compilation)) | evaluation order and representations are explicit |
| [Optimize](#optimization)                             | Core-to-Core passes, in two stages around effect lowering                                                                     | rewritten Core passes structural checks           |
| [Effect lower](#effect-lowering)                      | remove handlers and operations                                                                                                | no abstract effect node survives                  |
| [Reference count](#reference-counting-and-fbip-reuse) | insert `dup`/`drop`, then reuse                                                                                               | ownership and reuse balance on every path         |
| [Codegen](#backends)                                  | optimized core to the interpreter; lowered core to LLVM or MLIR                                                               | target choice changes cost, not behavior          |

The dump phases walk the pipeline in order:

| `<phase>`               | prints                                                        |
| ----------------------- | ------------------------------------------------------------- |
| `tokens`                | the token stream                                              |
| `syntax-tokens`         | the versioned token/trivia/layout export as JSON              |
| `ast`                   | the parsed syntax tree                                        |
| `surface-syntax`        | the versioned ordered surface-AST export as JSON              |
| `syntax-diagnostics`    | every lex or parse refusal as a versioned artifact            |
| `types`                 | inferred types and effect rows                                |
| `typespans`             | versioned typed source ranges for editor and docs tooling     |
| `occurrences`           | every resolved reference: goto-definition and find-references |
| `hir`                   | the checked-HIR fixture: per-node checker facts as JSON       |
| `interface`             | the entry module's checked interface, the importer-cutoff key |
| `module-graph`          | the versioned module dependency graph                         |
| `tc-input`              | versioned declarations entering the checker                   |
| `resolved-syntax`       | each user function's resolved body as a node-id-carrying tree |
| `tc-facts`              | versioned facts produced by the checker                       |
| `elab-input`            | the declarations and facts consumed by elaboration            |
| `verify`                | the module's logical verification interface                   |
| `smt`                   | contract and termination obligations as SMT                   |
| `totality`              | each function's totality status                               |
| `core`                  | the elaborated core                                           |
| `dupes`                 | definitions grouped by equal behavior hash                    |
| `optimizer-facts`       | the per-definition optimizer fact sheet as versioned JSON     |
| `core-json`             | the core as a JSON tree the Lean model reads                  |
| `core-identity`         | the exact surface the behavior hash is taken over             |
| `core-hash`             | a content-addressed hash of each definition's elaborated core |
| `native-kont-table`     | the native-symbol-to-definition-hash table                    |
| `native-kont-state-map` | the entry ABI-word state map                                  |
| `shape`                 | structural digests for types, effects, and classes            |
| `namespace`             | the versioned content-addressed definition export             |
| `stdlib-hash`           | the standard library's Merkle root and members                |
| `prepared-prelude`      | the standard library's fingerprint as the prepared table      |
| `fbip`                  | core after reference-count insertion and reuse                |
| `lowered`               | core after effect lowering                                    |
| `tier`                  | the effect-lowering strategy the handlers compile to          |
| `effect-plan`           | the reachability and purity facts behind that strategy        |
| `tier-explain`          | effect and capture facts for each reachable definition        |
| `captures`              | closure-capture portability facts                             |
| `usage-summary`         | a per-definition allocation, `fip`, borrow, and effect table  |
| `usage-summary-md`      | the same usage facts as a Markdown table                      |
| `usage-summary-json`    | the same usage facts as JSON                                  |
| `llvm`                  | the LLVM IR                                                   |
| `mlir`                  | the MLIR form                                                 |

A project build writes its output rustc-style into a `target/` directory at the package root rather than the working directory; `-o` overrides and `prism clean` removes it. The full surface of flags, environment variables, and REPL commands is tabulated under [command-line interface](#command-line-interface).

### Phases {#phases}

The program is lowered by a fixed sequence of phases, each stripping its input of the choices the previous one owned:

- **[Resolve](#name-resolution-and-modules) and [desugar](#desugaring)** turn the surface tree into the core-phase surface: every name becomes a globally unique symbol and every sugar node becomes `Never`, so a missed desugaring is a compiler type error, not a runtime surprise.
- **[Typecheck](#type-and-effect-inference)** infers a type and a principal effect row for every node, bidirectional and higher-rank, with effect rows solved by unification rather than silent widening; an ill-typed program or an unhandled effect is rejected here, and no later pass makes a type-system judgment again.
- **[Record](#the-checked-hir)** each implicit choice inference resolved, which field a `.f` names, which instance discharges a constraint, which numeric type a literal takes, as the checked HIR, the seam where deciding ends and emitting begins.
- **[Elaborate](#elaboration)** lowers the HIR into [core](#the-core-calculus): resolutions become constructor projections, evidence becomes dictionaries, node types pick concrete representations.
- **[Optimize](#optimization), [effect-lower](#effect-lowering), and [reference-count](#reference-counting-and-fbip-reuse)** rewrite core to core, each pass reading and writing the same IR.
- **[Codegen](#backends)** reads core into the [interpreter](#the-interpreter), the [LLVM backend](#llvm), or the [MLIR backend](#mlir).

### Intermediate Representations {#intermediate-representations}

Each step leaves the program in a different representation, and it is the representations, not the phases, that carry the design:

| Representation     | What it fixes                                                 | Form                                                        |
| ------------------ | ------------------------------------------------------------- | ----------------------------------------------------------- |
| Surface tree       | the program as written, sugar and unresolved names and all    | `Expr<Surface>`                                             |
| Core-phase surface | names resolved to unique symbols, sugar removed               | `Expr<Core>` (sugar nodes are the uninhabited `Never`)      |
| Checked HIR        | every implicit choice resolved                                | the tree plus a dense per-node `NodeFacts`                  |
| Core               | value/computation split; every effect and allocation explicit | call-by-push-value in administrative-normal form            |
| Typed core         | witness-carrying types and effects across the verified prefix | Core plus scope, type, effect, handler, and reuse witnesses |
| Backend IR         | the machine form                                              | interpreter, LLVM, or MLIR                                  |

CBPV's split between values and computations is what makes those middle passes tractable at all, since every effect operation and every allocation sits in a syntactically distinguished position, and core is where the language's meaning is fixed and its [content-addressed identity](#content-addressed-core) is taken. Each step removes exactly one class of ambiguity, syntax, then names, then sugar, then semantics, then surface structure, so a pass never reopens a prior one's decision, and each representation carries its own verifier: the HIR its [lint](#the-hir-lint), typed core its independent checker, executable core its lint and the [differential oracle](#the-model-as-a-differential-oracle), the store its content hashes. The **typed core** carries witnesses through a verified middle-end prefix so a pass that silently changes a type is caught structurally, the way [`lint_hir`](#the-hir-lint) catches a bad front-end fact, rather than by differential testing alone.

Little in this design is new; the combination is. Whole-program optimization over merged Core, so specialization and whole-program analyses range over the entire program, follows MLton and Stalin, Prism's two direct compiler precursors. Type classes by dictionary passing, structural `deriving`, and the higher-kinded class tower come from Haskell as realized in GHC; the garbage-free reference counting with in-place reuse underneath them is the Perceus line, and effect handlers compiled by evidence passing over row-typed effects are Koka's. Compiling pattern matches to decision trees and tail recursion modulo cons are the ML tradition's, most directly OCaml's. Content-addressed definition identity, the thing that turns a whole-program compiler incremental, is Unison's. What is Prism's own is holding all of these together, which the rest of this chapter takes apart pass by pass.

Every phase returns its result into one `thiserror` enum whose variants carry stable phase-specific error codes and include lex, parse, resolve, type, codegen, runtime, IO, and `InternalInvariant`; diagnostics are rendered with source carets through `ariadne`, mapping spans back through the prepended prelude to the user's own text. An internal invariant is returned as `InternalInvariant` rather than exposed as a source-triggered panic, so malformed source yields a diagnostic.[^ice-sites] The crate denies `unsafe` by default (`unsafe_code = "deny"`) and carries two audited exception sites: LLVM's dynamic byte-offset `getelementptr` builder and the interpreter's FFI calls into the vendored libm. Of the handful of `panic!`s in the tree all but one are test assertions, the exception being a `PRISM_CORE_LINT`-gated sanity check on the compiler's own IR (see [lint, telemetry, and parity](#lint-telemetry-and-parity)).

[^ice-sites]: Around sixty such sites across elaboration, checking, effect lowering, and codegen, the last through a non-panicking `ice` helper that records the first message and returns a poison value so emission stays total.

Every observable behavior is a pure function of the source and the pinned input trace. [Effect lowering](#effect-lowering), optimization and [backend choice](#backends) may change execution cost. They must preserve the trace byte for byte. Native tests compare each backend with the interpreter and compare distinct lowered programs with one another across optimization levels and erasure settings. Replay, content addressing and cross-backend attestation depend on this agreement.

## 2. Lexing and Layout {#lexing-and-layout}

The lexer produces a token stream and **trivia** (comments and spacing) that the formatter uses to reproduce source faithfully. An interpolated string is lexed by re-lexing each `{ ... }` hole at its absolute source offset, so spans inside holes remain accurate. A layout pass then rewrites the stream, inserting virtual block-open, block-close, and separator tokens according to the offside rule of the [layout](./spec.md#layout) specification, which the grammar consumes as ordinary terminals. One shape needs care: a `class`, `instance`, or `effect` body is bare-indented with no keyword (like `of` or `=`) for the offside rule to anchor on, so on the header the lexer emits a synthetic opener, `VHead`, that starts the block; this lets an empty body and an indented one share a single grammar rule, and it is why those bodies became layout-sensitive when braces were retired. Layout is suspended inside brackets, so a parenthesized expression spans lines freely. Both are the layout pass's concern, never the grammar's, which sees only the virtual tokens.

Both layers also exist a second time, written in Prism, as `Syntax.Lex` and `Syntax.Layout`. They are diffed against this implementation rather than substituted for it, and the [open-compiler](#open-compiler) section describes what that buys and what it does not.

Comments are one form only: `--` to the end of the line. There are no block comments. This is, on purpose, the least interesting decision in the language, because the lexical syntax of comments is by long observation the most bikeshed-prone corner of language design:

> In any language design, the total time spent discussing a feature in this list is proportional to two raised to the power of its position:
>
> 0. Semantics
> 1. Syntax
> 2. Lexical syntax
> 3. Lexical syntax of comments

Lexical syntax is a notoriously fraught topic, in functional languages especially. Every engineer is certain they alone know what "readable" is, and not one can tell you why; it is governed by fashion more than science. So Prism does not care: things are spelled the Prism way, and a reader who finds that unreadable is warmly reminded that many other languages exist. Prism is the honey badger of unused functional languages; Prism does not care what you think is readable.

## 3. Parsing {#parsing}

There are two parser implementations. Rust/LALRPOP remains the stage-0 compiler parser and comparison oracle. The Prism standard library contains the parallel `Syntax.Parse` implementation, with program, expression, type, pattern, declaration, layout, and diagnostic entry points. Its Pratt expression kernel and generated Type, Pattern, and control families are exercised by the self-parse and differential corpus, but the Rust parser still owns production compilation while parity and diagnostics converge.

The parser consumes the lexer's virtual layout tokens and produces the lossless syntax artifacts used by the open-compiler surface. Type and parse errors are structured diagnostics before they are rendered as a source caret. This tiny source is also used throughout the compiler examples, so it is a useful smoke test for both parser implementations:

```prism
{{#include ../examples/compose_sugar.pr}}
```

## 4. Name Resolution and Modules {#name-resolution-and-modules}

Resolution loads every transitively imported module, rewrites each top-level definition to a globally unique canonical symbol (an export as `Data.Map.insert`, a private as `Data.Map@helper`), resolves qualified and re-exported references to those symbols, and records a versioned `ModuleGraph`. The canonical-symbol scheme makes the eventual merge sound, since two modules can export the same short name without collision.

Resolution also fixes what a bare name means. The prelude is prepended to a root program as source text, so the root parses as one file holding two regions: the prelude's text and the user's. The byte offset of that boundary rides on the parsed program as data, not recovered later from a name or a naming convention, and the resolver keeps a separate set of top-level definitions and opened imports per region. A bare name in the user region is looked up in locals, then the user's own top-level definitions, then the prelude's, then the user's opens, then the prelude's; a bare name in the prelude region sees only locals, the prelude's own definitions, and the prelude's opens. That asymmetry is what makes a user definition shadow a prelude name instead of replacing it. When both regions define the same name, the prelude's definition is the one renamed, to a private canonical symbol under an unspellable module path, so the prelude's internal calls keep landing on it while the user's bare uses land on the user's, and post-resolution generated code that emits a bare wired-in hook name behaves exactly as before. No collision means no rename: a program that redefines nothing resolves to the same symbols it always did, and a module compiled as a module has no prelude region at all, so the stdlib's canonical symbols and content hashes are untouched.

Opening a name is not the same as choosing it. Building an import scope records every candidate a short name has rather than rejecting the second one, and a name offered by two modules is reported only where a bare use forces the choice, with the diagnostic naming the owning modules and asking for a qualifier. An import that is never used ambiguously is never an error.

For an acyclic graph, the driver checks independent modules in deterministic dependency layers. An importer is seeded from each dependency's rehydrated `ModuleInterface`, without reading that dependency's implementation body; successful interfaces and warning-free checked bodies (including checked-HIR facts) are durable query artifacts. Rehydration validates relationships between the interface tables before publishing an opaque `TypecheckSeed`, and dependency merges reject conflicting facts atomically. Cyclic graphs use the merged checker fallback. After checking, modules still merge into one flat program. Whole-program typed effect lowering is always recomputed as the verified authority; durable queries begin again at the post-lowering optimizer boundary.

## 5. Desugaring {#desugaring}

Desugaring rewrites surface sugar into the smaller core-surface language the checker and elaborator handle. Each rule below shows its surface form beside the elaborated Core the compiler prints for it (`prism dump core`, prelude elided), so the target is read off the real artifact rather than a hand-drawn approximation; the binder ids (`t@733`) are the compiler's own.

The surface tree is parameterized by its compilation **phase**. An `Expr<P>` holds its sugar-only forms, its parse-time markers, and its surface-only handler clauses in fields whose types are associated types of the phase `P`: in the `Surface` phase those are the real sugar payloads, and in the `Core` phase, desugar's output, they are the uninhabited type `Never`. Because `Never` has no values, a sugar node cannot be constructed in the core phase at all, so a missed desugaring is a type error in the compiler rather than a runtime `unreachable!`, and every later pass over `Expr<Core>` is statically excused from matching the sugar cases.

Function composition lowers to a lambda, kept as sugar only so the operator survives formatting.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/compose_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/compose.core.txt}}
```

{{#endtab }}

{{#endtabs }}

An arithmetic sequence lowers to a prelude enumeration call.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/range_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/range.core.txt}}
```

{{#endtab }}

{{#endtabs }}

A list comprehension (and the statement `for`) lowers to a stream (a producer performing the `Emit` effect, see [effect lowering](#effect-lowering)) that emits each surviving element, collected with `scollect` (a stream consumer that gathers the emissions into a list), so it fuses with no intermediate list.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/comp_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/comp.core.txt}}
```

{{#endtab }}

{{#endtabs }}

A record update rebuilds the constructor along the named fields; on a uniquely owned value the rebuild is the in-place write of [reference counting and FBIP reuse](#reference-counting-and-fbip-reuse).

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/record_update_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/record_update.core.txt}}
```

{{#endtab }}

{{#endtabs }}

`deriving (Lens)` synthesizes a getter and a functional setter per field.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/lens_derive.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/lens.core.txt}}
```

{{#endtab }}

{{#endtabs }}

The failure fallback `a ?? b` runs `a` under a `Fail` handler that yields `b` if `a` fails.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/default_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/default.core.txt}}
```

{{#endtab }}

{{#endtabs }}

A method call `e.m(args)` is uniform-function-call sugar for `m(e, args)`: the receiver simply becomes the first argument. String interpolation is similarly shallow. The string is split into literal pieces and holes, each hole is displayed through its selected `Show` evidence, and the pieces concatenate from left to right; a top-level string is spliced raw rather than quoted.

`try`/`catch`/`throw` is subtractive handler sugar: one nested `never` clause (the non-resumable handler clause of [clause sugar](./spec.md#clause-sugar)) per arm, each discharging one error label.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/trycatch_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/trycatch.core.txt}}
```

{{#endtab }}

{{#endtabs }}

`transact body else fallback` snapshots every live `var`, runs the body under a `Fail` handler, and restores the snapshots on failure, so a failed attempt leaves observable state unchanged.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/transact_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/transact.core.txt}}
```

{{#endtab }}

{{#endtabs }}

Optional chaining `a?.b` is `force(a).b`, where `force` raises `fail()` on `None`, so a path short-circuits at the first `None` and an enclosing `??` supplies the default.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/optchain_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/optchain.core.txt}}
```

{{#endtab }}

{{#endtabs }}

A `with f <- handler { .. }` block binds a first-class handler instance over a fresh private effect; `f.op(..)` targets it by name.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/with_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/with.core.txt}}
```

{{#endtab }}

{{#endtabs }}

A trailing block argument is appended as the call's final thunk argument; it needs no distinct Core form.

A bidirectional pattern synonym desugars to a `view` call in match position and a `make` call in expression position.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/pattern_syn_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/pattern_syn.core.txt}}
```

{{#endtab }}

{{#endtabs }}

Two pattern forms are eliminated here as well, and both are expansions rather than translations, so no Core node corresponds to either and nothing downstream of desugar meets one.

An [alternation](./spec.md#pattern-alternation) is split into one arm per alternative, in the order a backtracking match would try them; a nested alternation enumerates the product of its positions with the rightmost varying fastest, so the leftmost alternation stays the outer loop and overlapping alternatives keep their source order. The arm's guard and body are copied to each alternative, and every expanded arm carries the source arm's span, so a diagnostic underlines the alternation the author wrote rather than one alternative of it. The product is bounded at 256 arms; past that the arm is refused rather than compiled into an unbounded arm list. Expansion precedes the checker, so exhaustiveness and reachability see exactly the arms the alternation denotes.

{{#tabs }}

{{#tab name="Surface" }}

```prism,ignore
match s of
  Line(0 | 1, _) | Ring(0) => 1
  _ => 0
```

{{#endtab }}

{{#tab name="Desugared" }}

```prism,ignore
match s of
  Line(0, _) => 1          -- one run of three arms from one source arm,
  Line(1, _) => 1          -- enumerated leftmost alternative first, each
  Ring(0) => 1             -- carrying the whole source arm's span
  _ => 0
```

{{#endtab }}

{{#endtabs }}

A [parameter written as a pattern](./spec.md#pattern-destructuring) is rewritten the same way. The parameter still binds one value, under a synthetic name taken from its position whose sigil keeps it unspellable in source and unreachable by keyword argument, and the body is wrapped in a one-arm `match` of that name against the pattern. The leftmost parameter's match is the outermost, so a later pattern's binders cannot capture an earlier one's. The wrapper is an ordinary surface `match`, so an alternation or a nested pattern inside a parameter travels the same expansion path as any other pattern, and the argument is already a value when the body runs, so introducing the match forces nothing that was not forced before. Irrefutability is not decided here: a pattern that fails to cover its type is reported by the coverage check as the non-exhaustive match it denotes, the same message the hand-written wrapper would produce, so one mistake has one diagnostic.

{{#tabs }}

{{#tab name="Surface" }}

```prism,ignore
fn offset(Wrap(n), Pt { x = x, .. }) : Int = n + x
```

{{#endtab }}

{{#tab name="Desugared" }}

```prism,ignore
fn offset(arg@0, arg@1) : Int =
  match arg@0 of
    Wrap(n) =>
      match arg@1 of
        Pt { x = x, .. } => n + x
```

{{#endtab }}

{{#endtabs }}

Because both are gone before the checker runs, neither can be observed by effect lowering, backend choice, or optimization level: a program written with an alternation and the same program written with its arms spelled out elaborate to the same Core and hash identically under `prism dump core-hash`.

A nested path update rebuilds the single-constructor spine (the chain of nested constructor cells) along the path.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/pathupdate_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/pathupdate.core.txt}}
```

{{#endtab }}

{{#endtabs }}

`deriving (Eq, Ord, Show)` generates one structural instance per class.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/deriving_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/deriving.core.txt}}
```

{{#endtab }}

{{#endtabs }}

The postfix `e?` unwraps `Ok` and performs the enclosing failure effect on `Err`, so it shares the ordinary handler path with `??` and optional chaining.

The `var` desugaring is shown with full Source / Desugared / Core stage tabs in [local mutation](./spec.md#local-mutation); default and named arguments lower to positional ones in the same pass.

The [`stable` block](./spec.md#stable-blocks) is also pure desugar: each rung becomes an ordinary record type (the current rung under the bare name, each frozen predecessor under its dotted rung name), each adjacent version pair becomes a plain `upgrade_T_Vn_Vm` / `downgrade_T_Vm_Vn` function pair (generated for an additive change with an inline default, taken verbatim from the block for a hand-written converter), and the block derives the current rung's `Serialize` and `Stable` instances against the `Wire` classes. A rung's `frozen "<digest>"` badge is checked during elaboration against the rung's structural shape digest, so nothing downstream of desugar knows the block existed. Structural derivation itself covers `Eq`, `Ord`, `Show`, `Lens`, `Hash`, `Serialize`, `Stable`, and `Arbitrary`.[^derive-classes]

[^derive-classes]: A derived instance is synthesized surface code elaborated like any hand-written one, `Hash` folds through the runtime `blake3` builtin with the same constructor tokens the [content-addressed core](#content-addressed-core) uses, `Serialize` writes the compact positional body against the canonical byte-building primitives, `Stable` is a marker derivable only when every component is `Stable` (the failure is a compile error naming the offending field), and `Arbitrary` composes the `Quickcheck` generator combinators with recursion fuel so generation of a recursive type terminates.

### Scoped Callback Checks {#scoped-callback-checks}

At the end of desugaring, before type inference or inlining, the compiler checks [`@ noescape` callback arguments](./spec.md#coeffect-noescape) in two steps.

1. `effects/contracts.rs` follows lexical bindings to identify which callback arguments are scoped. A partial application records how many arguments have already been supplied. For example, after `with_tcp_connection(addr)`, the next argument is the callback. Forwarding it requires a matching contract. Losing the information needed to check the callback raises E6062.
2. `effects/escape.rs` tracks the scoped value through the callback. For each reachable helper argument it records how the result relates to the value (discarded, aliased, captured by a scoped callable, contained in other data, or unknown) and whether the helper may retain it independently of the result. Recursive calls use the previous estimates until the summaries stop changing.

This distinction explains why discarding `Some(stream)` can be safe while discarding the handle of a fiber that captures `stream` still raises E6061. The child retains the stream independently of the handle. A saved resumption can carry the same obligation when its handled computation refers to the stream.

## 6. Type and Effect Inference {#type-and-effect-inference}

Type inference is the bidirectional, higher-rank algorithm of [Dunfield & Krishnaswami (2013)](bibliography.md#dunfield-krishnaswami-2013); the surface rules are in [types and kinds](./spec.md#types-and-kinds). Type classes elaborate to dictionary-passing: a constraint becomes a hidden parameter, resolved to a global instance, a passed dictionary, or a projection of a superclass dictionary. Existential solving fails closed: a missing, forward, or already-solved type variable is an internal error rather than a release-mode no-op, row-scope escapes are diagnosed, and standalone expressions finish the same deferred checks as whole programs before their facts are frozen.

Instances are global, but each records its defining module, so coherence is checked by provenance. Resolution is coherent: for each `(class, type-head)` there is exactly one canonical instance, and implicit resolution always selects it. A single instance for a head is canonical automatically. When two or more instances share a head, one must be designated with a top-level `canonical Class(Head) = name` declaration (see [coherence and resolution](./spec.md#coherence-and-resolution)). An undesignated overlap is a hard error reported at definition, naming the candidates and their modules, with a source caret when they point into the program being compiled. An orphan instance (defined apart from both its class and its head type) is reported as a warning. An explicit override is written at the use site as a trailing `using` argument, `f(args, using name)`, which changes nothing else's resolution.

Indexing (`a[i]`, `a[i] := v`) is resolved the same way the `print`/interpolation display and `^` lowerings are, by type-directed dispatch at elaboration: the checker records each sub-expression's type in a span-keyed table, and the elaborator reads the receiver's head type back and emits the matching builtin or accessor through one wired classifier, the single home for the container names and their getter/setter functions:

| Receiver  | Getter       | Setter       |
| --------- | ------------ | ------------ |
| `Array`   | `at_array`   | `array_set`  |
| `HashMap` | `at_hashmap` | `hm_insert`  |
| `String`  | `at_byte`    | read-only    |
| `List`    | `at_list`    | `list_set`   |
| `Tensor`  | `at_tensor`  | `tensor_set` |

A bracket with two or more indices lowers to a list-keyed index for the tensor's strided lookup. A receiver whose type is still an unsolved existential when first synthesized (a `var` indexed before its initializer fixes its state type) defers to one pass at the end of the declaration, after the initializer has constrained it. Concrete indexing is a closed, wired dispatch rather than a class or type-system extension; the desugar targets are `index` and `index_set`.

Local type generalization follows a value restriction at the checker/elaborator seam. A syntactic value (a literal, variable, lambda, tuple, unboxed tuple, or list whose elements are values; annotations are transparent) whose free names are all top-level may generalize its free type variables; checking marks that binding in the HIR, and elaboration expands the value at each use so each occurrence receives its own instantiation. A computation, or a value closed over an enclosing local, keeps one monotype and becomes an ordinary source mismatch if two uses demand different types. Row variables may still generalize in either case. At declaration generalization, unconstrained row existentials survive only when a caller can reach them through the outer function row or a parameter type; slack rows nested only in a return or constant default to empty.

Under-applied constructor annotations are saturated before their schemes are exported. The saturation memo spans one complete signature, so identical constructor-and-argument prefixes in its parameters and result receive the same omitted phantom or row arguments. `Map(k, v) -> Map(k, v)` therefore exports one shared brand variable rather than the impossible claim that it converts between two unrelated brands.

Effect-row inference is **principal**: each declaration infers its most general row from its body alone. The row unifier discovers every label occurrence on its own (a **row** is a multiset of handler obligations; see [types and kinds](./spec.md#types-and-kinds)) from direct performs, applied effect-carrying callees, builtin rows, and `mask`. At a call it joins the callee's row into the caller's **ambient row**, and a handler removes one occurrence of the effect it discharges. The row alone determines those obligations: there is no separate set-pass seed and no subset reconciliation against one.

A syntactic **set-pass** (a pass that computes a _set_ of operation labels by a call-graph fixpoint) still runs, but only to feed the syntactic purity checks: it confirms a `konst` declaration and a declared-pure instance method perform nothing. It no longer seeds the row. After lowering, `reconcile_effects` checks the operations the lowered code actually performs against the inferred row, and the interpreter parity oracle (see [verification](#verification)) is the final backstop. Effect lowering computes its own per-function **latent** operation set by an independent call-graph fixpoint (see [effect lowering](#effect-lowering)), so the two phases no longer share the set-pass result.

### 6.1 Kinds and Row-Kinded Type Parameters {#kinds-and-rows}

Type parameters carry a **kind**. Almost every parameter has kind `Type` (`*`), and an unannotated parameter defaults to it, so the kind system is invisible to ordinary code and higher-kinded types stay structural (an applied variable `f(a)` is resolved by `App`/`Con` unification, not by a kind assignment). The one kind that changes inference is `Row`: a parameter annotated `: Row` ranges over effect rows rather than types.

A `Row`-kinded parameter lets a data type _store_ an effectful computation. In

```prism
type Box(a, e : Row) = Box(() -> a ! {e})
```

the field `() -> a ! {e}` mentions the row parameter `e` (a data field may name it either bare, `! {e}`, or in tail position, `! {IO | e}`). The constructor scheme quantifies `e` with a `RowForall` binder instead of a `Forall`, and the applied head `Box(a, e)` carries the row in its spine as a dedicated `Type::Row(EffRow)` argument. Row unification then threads through the same places type unification does (instantiation, substitution, zonking, pattern matching, and record construction), so opening `Box(f)` in a match instantiates `e` to a fresh row existential exactly as `a` is instantiated to a fresh type existential.

At a use site a `Row`-kinded argument is an effect row: a row variable (`Box(a, e)`) or a `{ .. }` row literal (`Box(Int, {IO})`, `Box(Int, {IO | e})`). Supplying a type where a row is wanted, or a row where a type is wanted, is a **kind mismatch** reported at the annotation (`check_annot_rows`) rather than surfacing later as a row-versus-type unification failure.

This is the type-system half of effect-polymorphic concurrency: it is what makes an effect-polymorphic scheduler storable and, together with the ambient-row discipline for operations, sound. See [concurrency](#concurrency) for the whole story.

## 7. The Core Calculus {#the-core-calculus}

Elaboration lowers the surface language to a call-by-push-value core ([Levy, 2004](bibliography.md#levy-2004)) in A-normal form. CBPV separates **values**, which are inert, from **computations**, which can be run; `Thunk` freezes a computation into a value and `Force` runs it. A-normal form names every intermediate result with a `Bind`, making evaluation order explicit and each operation and allocation syntactically distinguished, enabling the later effect and reference-counting passes. The grammar below is the union of representable raw Core forms across compiler stages, not a claim that every node exists at once or is constructed today: elaboration produces the base and effect forms, effect lowering introduces local-mutation and arena-initialization forms while removing abstract effects, and reference counting and reuse introduce the ownership forms. The tables below preserve those stage distinctions.

This follows GHC's discipline for Haskell: desugar and elaborate the entire surface language into one small, explicitly typed core, and make that core the single place every later compiler pass operates. The surface may grow new sugar freely, but effect lowering, reference counting, and optimization each see only their stage's subset of the handful of raw forms below, so their complexity does not scale with surface syntax. The Lean model covers the semantic projection described under [verification](#verification), rather than every representation- and runtime-specific node. Prism's core is smaller still than GHC's [System FC](bibliography.md#sulzmann-2007): call-by-push-value already makes evaluation order syntactic and A-normal form already names every intermediate result, leaving a pass little to re-derive.

```text
{{#include ../examples/cbpv-grammar.txt}}
```

For example, a constructor applied to a call elaborates so the call is named before the constructor is built: every intermediate result is named by a `Bind`, and arguments are values.

{{#tabs }}

{{#tab name="Surface" }}

```prism,ignore
fn f(y) = Cons(g(y), Nil)
```

{{#endtab }}

{{#tab name="Core" }}

```text
Lam [y]
  (Bind (Call g [Var y]) x
        (Return (Ctor Cons 1 [Var x, Ctor Nil 0 []])))
```

{{#endtab }}

{{#endtabs }}

A `match` compiles to a `Case` on an already-named value, each arm binding its constructor's fields and carrying a computation body:

{{#tabs }}

{{#tab name="Surface" }}

```prism,ignore
fn area(s) =
  match s of
    Circle(r) => r * r
    Square(w) => w + w
```

{{#endtab }}

{{#tab name="Core" }}

```text
Lam [s]
  (Case (Var s)
     [Circle [r] => (Prim Mul (Var r) (Var r)),
      Square [w] => (Prim Add (Var w) (Var w))])
```

{{#endtab }}

{{#endtabs }}

A function parameter is a thunk value: calling it is `Force` then `App`, kept distinct from the direct `Call` to a top-level name, and the inner call's result must be named before the outer call consumes it:

{{#tabs }}

{{#tab name="Surface" }}

```prism,ignore
fn twice(f, x) = f(f(x))
```

{{#endtab }}

{{#tab name="Core" }}

```text
Lam [f, x]
  (Bind (App (Force (Var f)) [Var x]) y
        (App (Force (Var f)) [Var y]))
```

{{#endtab }}

{{#endtabs }}

And a lambda in argument position is a computation frozen into a value with `Thunk`; its free variables are ordinary `Var` occurrences, which is all a closure capture is:

{{#tabs }}

{{#tab name="Surface" }}

```prism,ignore
fn scaled(y) = twice(\(n) -> n + y, y)
```

{{#endtab }}

{{#tab name="Core" }}

```text
Lam [y]
  (Call twice [Thunk (Lam [n]
                 (Prim Add (Var n) (Var y))),
               Var y])
```

{{#endtab }}

{{#endtabs }}

### Core Nodes {#core-nodes}

The core has two syntactic categories. A **value** (`Value`) is inert: it can be named, copied, and stored, but not run. A **computation** (`Comp`) can be run to produce a value or perform an effect. `Thunk` freezes a computation into a value and `Force`/`Return` cross back, so the two categories are bridged by exactly those nodes. The tables below name the representable raw nodes and group the stage-specific forms by the pass that introduces them; no one backend stage sees the whole union.

#### Values

| Node            | Description                                                                                |
| --------------- | ------------------------------------------------------------------------------------------ |
| `Var`           | Reference to a bound variable, by its resolved symbol.                                     |
| `Int`           | An immediate integer literal in the default, arbitrary-precision `Int` lane.               |
| `I64`           | A fixed-width 64-bit signed integer literal.                                               |
| `U64`           | A fixed-width 64-bit unsigned integer literal.                                             |
| `Float`         | A double-precision floating-point literal.                                                 |
| `Bool`          | A boolean literal.                                                                         |
| `Unit`          | The unit value `()`.                                                                       |
| `Str`           | A string literal.                                                                          |
| `Thunk`         | A computation frozen as a value; `Force` runs it later. The value-from-computation bridge. |
| `Ctor`          | A fully applied data constructor: its symbol, its integer tag, and its field values.       |
| `Tuple`         | An anonymous product of values.                                                            |
| `UnboxedTuple`  | An anonymous product carried directly as ABI fields rather than in a heap cell.            |
| `UnboxedRecord` | The reserved named-field form of an unboxed product.                                       |

#### Computations

| Node             | Description                                                                                                                                        |
| ---------------- | -------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Return`         | Lift a value into a (trivial) computation. The computation-from-value bridge.                                                                      |
| `Bind`           | Run a computation, name its result, and continue. A-normal-form sequencing, the only sequencer.                                                    |
| `Force`          | Run a thunk value.                                                                                                                                 |
| `Lam`            | A function abstraction over parameters with a computation body.                                                                                    |
| `App`            | Apply a computation (typically a forced closure) to value arguments.                                                                               |
| `Call`           | A direct call to a top-level function by name, kept distinct from `App` for direct-call codegen.                                                   |
| `If`             | Branch on a boolean value.                                                                                                                         |
| `Prim`           | A primitive arithmetic or comparison operator on two values (see Operators).                                                                       |
| `Case`           | Scrutinize a value against constructor and tuple patterns (see Patterns). The compiled form of `match`.                                            |
| `FloatBuiltin`   | A unary floating-point or numeric-conversion builtin on one value (see Float builtins).                                                            |
| `Neg`            | Negate a value in the `Int`, `I64`, or `Float` lane; the float lane preserves signed zero.                                                         |
| `UnboxedProject` | The reserved projection of a named field from an unboxed record value.                                                                             |
| `StrBuiltin`     | A runtime-call builtin applied to value operands, including strings, containers, buffers, and related primitives.                                  |
| `Io`             | A builtin IO operation and its operands: the output family, the input family, and RNG seeding (see IO operations).                                 |
| `Error`          | Raise a runtime error carrying a value. The panic and unrecoverable-failure surface.                                                               |
| `Do`             | Perform an effect operation: the operation symbol and its argument values. Algebraic-effect `perform`.                                             |
| `Handle`         | Install an effect handler: a body, per-operation clauses (each binding its parameters and a `resume` continuation), and an optional return clause. |
| `Mask`           | Bypass the innermost matching handlers for the named operations while running the body (effect tunnelling).                                        |

#### Reference-counting and reuse nodes

Elaboration does not produce these; the reference-counting pass inserts them (see [reference counting and FBIP reuse](#reference-counting-and-fbip-reuse)).

| Node        | Description                                                                                                                |
| ----------- | -------------------------------------------------------------------------------------------------------------------------- |
| `Dup`       | Increment a value's reference count to share an owned reference.                                                           |
| `Drop`      | Decrement a value's reference count, freeing the cell at zero.                                                             |
| `WithReuse` | Free a now-dead owned cell and bind its shell as a reuse token scoped over a body; the cell is freed at exactly one point. |
| `Reuse`     | Build over a reuse token's cell, or allocate fresh when the token is empty.                                                |

#### Local-mutation nodes

Produced by effect lowering when it rewrites a closed, escape-checked `var` into a real mutable cell (see [effect lowering](#effect-lowering)), so a `var` loop uses constant stack space.

| Node     | Description                                                                  |
| -------- | ---------------------------------------------------------------------------- |
| `RefNew` | Allocate a one-field mutable cell holding a value; the result owns the cell. |
| `RefGet` | Read a mutable cell's field as an owned snapshot; the cell is borrowed.      |
| `RefSet` | Overwrite a mutable cell's field in place; yields `Unit`.                    |

#### Post-lowering allocation nodes

Arena lowering adds one runtime-only computation after elaboration and before codegen (see [arena allocation](#arena-allocation)).

| Node     | Description                                                                                                                      |
| -------- | -------------------------------------------------------------------------------------------------------------------------------- |
| `InitAt` | Initialize a constructor or tuple in a raw cell returned by an allocation handler, without allocating a second destination cell. |

#### Operators (`Prim`)

| Operation             | Integer | Float  |
| --------------------- | ------- | ------ |
| Addition              | `Add`   | `Addf` |
| Subtraction           | `Sub`   | `Subf` |
| Multiplication        | `Mul`   | `Mulf` |
| Division              | `Div`   | `Divf` |
| Remainder             | `Rem`   |        |
| Equality              | `Eq`    | `Eqf`  |
| Inequality            | `Ne`    | `Nef`  |
| Less than             | `Lt`    | `Ltf`  |
| Less than or equal    | `Le`    | `Lef`  |
| Greater than          | `Gt`    | `Gtf`  |
| Greater than or equal | `Ge`    | `Gef`  |

Short-circuiting `&&` and `||` lower to `If`, and `^` lowers to a class-method call, so none of the three reaches a `Prim`.

#### Patterns (`Case` arms)

| Pattern | Description                                                                    |
| ------- | ------------------------------------------------------------------------------ |
| `Wild`  | Ignore the whole scrutinee.                                                    |
| `Var`   | Bind the whole scrutinee to a name.                                            |
| `Ctor`  | Test the scrutinee's constructor tag, binding or ignoring each field position. |
| `Tuple` | Destructure a product, binding or ignoring each component.                     |

Literal, boolean, and record patterns are compiled away upstream into `If` and `Prim` tests, so only these four shapes survive into a `Case`.

#### IO operations (`Io`)

| Node       | Description                                                                      |
| ---------- | -------------------------------------------------------------------------------- |
| `Print`    | Print an integer value (the output family, performing the `Output`/`IO` effect). |
| `PrintF`   | Print a floating-point value (output family).                                    |
| `PrintS`   | Print a string value (output family).                                            |
| `PrintNl`  | Print a newline (output family).                                                 |
| `ReadInt`  | Read an integer from input (the input family, reading the world).                |
| `ReadLine` | Read a line of input as a string (input family).                                 |
| `Rand`     | Draw a pseudo-random integer (input family).                                     |
| `Srand`    | Seed the random-number generator.                                                |

Folding the family under one node keeps each structural pass to a single arm; the interpreter, codegen, and serializer switch on the operation where behavior differs.

#### Float builtins (`FloatBuiltin`)

| Node         | Description                                             |
| ------------ | ------------------------------------------------------- |
| `ToFloat`    | Convert an integer to a float.                          |
| `Truncate`   | Convert a float to an integer, discarding the fraction. |
| `FloorToInt` | Round a float down to the nearest integer.              |
| `CeilToInt`  | Round a float up to the nearest integer.                |
| `AbsFloat`   | Absolute value.                                         |
| `Sqrt`       | Square root.                                            |
| `Floor`      | Round down, retaining a float result.                   |
| `Ceil`       | Round up, retaining a float result.                     |
| `Round`      | Round to the nearest integer-valued float.              |
| `Trunc`      | Discard the fraction, retaining a float result.         |
| `Sin`        | Sine.                                                   |
| `Cos`        | Cosine.                                                 |
| `Tan`        | Tangent.                                                |
| `Asin`       | Inverse sine.                                           |
| `Acos`       | Inverse cosine.                                         |
| `Atan`       | Inverse tangent.                                        |
| `Sinh`       | Hyperbolic sine.                                        |
| `Cosh`       | Hyperbolic cosine.                                      |
| `Tanh`       | Hyperbolic tangent.                                     |
| `Exp`        | The exponential function `e^x`.                         |
| `Exp2`       | The base-2 exponential function.                        |
| `Expm1`      | `e^x - 1`, accurately near zero.                        |
| `Ln`         | Natural logarithm.                                      |
| `Log2`       | Base-2 logarithm.                                       |
| `Log10`      | Base-10 logarithm.                                      |
| `Log1p`      | `ln(1 + x)`, accurately near zero.                      |
| `Cbrt`       | Cube root.                                              |

#### Program structure

| Node       | Description                                                                                             |
| ---------- | ------------------------------------------------------------------------------------------------------- |
| `Core`     | A whole program: the list of its top-level functions.                                                   |
| `CoreFn`   | One top-level function: its name, parameters, leading dictionary arity, and computation body.           |
| `HandleOp` | One clause of a `Handle`: the operation name, its parameters, the `resume` binder, and the clause body. |

The semantic projection of this calculus is modeled in Lean 4 ([de Moura & Ullrich, 2021](bibliography.md#demoura-ullrich-2021)): the formal syntax retains the execution-relevant forms it interprets while collapsing or omitting representation-only and later-stage runtime nodes. It carries a substitution small-step relation, on top of which the model adds an executable abstract machine that mirrors the corresponding interpreter behavior and is proved to agree with it. The chapter on [verification](#verification) describes that coverage boundary and how the model anchors the compiler's verification chain.

### 7.1 The Identity Surface {#the-identity-surface}

Core exists at two moments, and only one of them names a definition. **Pre-optimizer core**, straight out of elaboration, is the **identity surface**: every [content hash](#content-addressed-core), the stdlib Merkle root, and the store's commit path are taken there, so identity cannot move when a pass is retuned or an environment toggle flips one on. Post-optimizer core is what the backends and `dump core` show, and it is deliberately not an identity: specialization mints definitions that do not exist before it runs.

`prism dump core-identity` publishes that surface. It renders the user program's pre-optimizer core as deterministic JSON, tagged with the same node names the hasher folds, and adds the three facts the tree alone does not carry: each definition's dictionary arity and its elaboration metadata (generalized type, principal effect row, `fip` keyword, borrow mask), the recursive-group partition the hasher works one component at a time, and the content hash of every definition outside the export that the export refers to. Those last two are what make it self-contained: a group's hashes are a function of its members plus its dependencies' hashes, so the artifact carries exactly that closure and nothing about the prelude it was compiled against.

The export is an observation, never a participant. It introduces no core node, changes no encoding, and is computed only when asked, so dumping it cannot perturb a hash; the [differential gate](#verification) asserts that directly, alongside the property it exists for. A Prism program reads the artifact, re-encodes each definition in the `prism-core-hash-v2` byte scheme, re-derives the canonical indexing inside each recursive group, and recomputes every hash, which must equal what `prism dump core-hash` prints. Distinguish what that does and does not establish: the reader recomputes the encoding and the folding from structure, and no definition's own digest appears in the artifact, so it cannot echo an answer; but the metadata rendering, the group partition, and the dependency digests are consumed rather than re-derived, and the encoder's byte scheme was transcribed rather than independently specified. It is a drift gate on the scheme, and a completeness gate on the export, not a second proof that the scheme is the right one.

## 8. The High-Level Intermediate Representation {#the-checked-hir}

Between type inference and elaboration sits one boundary artifact, the **checked HIR** (high-level intermediate representation): the type- and effect-checked surface tree paired with the facts checking decided about each of its nodes.

At fifty thousand feet, the front end does two separable jobs. It first **decides**: lexing, parsing, desugaring, and name resolution turn source text into a sugar-free tree of canonical symbols, and type-and-effect inference then resolves every choice the surface left implicit, which record a `.f` names, which instance discharges a constraint, which concrete numeric type a bare literal takes, what type each node has. It then **emits**: elaboration walks that same tree and writes out the [call-by-push-value core](#the-core-calculus), turning each recorded decision into a concrete projection, dictionary, or builtin. The HIR is the seam between the two, the point at which every decision has been made and nothing has yet been lowered. Everything above it is inference, which is hard and needs the whole type system; everything below it is transcription, which is mechanical and needs none of it. Freezing the decisions into one artifact at that seam is what lets the deciding and the emitting be built, proof-checked, dumped, and cached as independent halves.

Concretely, the HIR is not a new tree. It is the desugared surface tree `Expr<Core>` (the sugar-free phase whose `NodeId`s are assigned just after desugar) carried unchanged, plus a dense side value keyed by that `NodeId`. What flows _in_ from checking is six families of decision, one lookup per node: the resolution a field access, unboxed projection, or record-update path landed on; the dictionary evidence discharging each constrained call; the concrete numeric lane a literal or operator fixed to; the node's **zonked**[^zonk] type; the operation-local residual proof for each handler; and a marker on a local value whose type was generalized. What flows _out_ to core is the image of each: a resolution becomes a constructor projection or rebuild, an evidence entry becomes a dictionary handed to a call (and a method call a field read on it), a lane selects the concrete arithmetic builtin, the type drives the type-directed lowerings (`print` and interpolation, exponentiation, indexing), a handler residual records exactly which operations or opaque effects forward and remain in the row, and a generalized local value is expanded independently at each use instead of forced into Core's monomorphic `Bind`. Because each is a lookup and never a fresh judgment, elaboration makes no type-system decision of its own, the property the rest of this section rests on.

[^zonk]: **Zonk** is jargon from the Glasgow Haskell Compiler, where zonking is the pass that walks an inferred type and replaces every solved (filled-in) unification metavariable with the type it was unified to, flattening the mutable inference variables into their final form. The word itself is onomatopoeic, a comic-book sound effect adopted with characteristic GHC whimsy and no deeper meaning; Prism keeps it because it names the same operation.

### 8.1 The Checked Artifact {#the-checked-artifact}

Those six families live in one value, `NodeFacts`, dense by `NodeId`; the resolution form is `NodeRes`, spanning field access, unboxed projection, and record-update rebuild chains. Elaboration never sees `NodeFacts` directly; it reads a `CheckedHir`, built only by `build` (whole programs) or `build_for_expr` (the REPL's re-inferred expressions), through six semantic accessors (`res`, `evidence`, `lane`, `node_type`, `handler_residual`, `poly_let`), the sole channel by which a checked decision reaches elaboration. A standalone expression carries a complete fact set of its own: because program and prompt `NodeId`s share a numeric range, no missing prompt fact may fall through to the resident program's table.

The enclosing `Checked` value is a sealed owner. Consumers retain field-based shared reads through its `CheckedView`, but cannot construct the owner or obtain mutable access to its related tables. Only checker-owned construction and narrow compiler transitions may update diagnostics or presentation-only tooltip facts, so a downstream phase cannot forge a checked aggregate while preserving the existing query surface.

Three of the six families are stored but not independently judged: the numeric lane, the zonked node type, and the polymorphic-local marker. The first two are zonked, in the sense that every solved existential has been substituted, but zonking is substitution, not a promise of existential-freedom, and an under-determined site (a numeric literal before defaulting, a node the elaborator's own use-site filter still pins down) legitimately keeps an unsolved existential in either family. Rechecking the local marker would repeat the checker's value-restriction and closedness judgment rather than verify a compact witness. Resolution, evidence, and handler residuals are independently checked by the HIR lint before a downstream pass may rely on them.

### 8.2 The Lint {#the-hir-lint}

Both constructors route through `lint_hir`, an independent proof-checker that runs for every compilation and panics on any violation, because a violation there is a compiler bug, never a user error. It is proof checking, not proof search: each judgment re-verifies one stored fact against the live constructor, instance, class, and effect environment rather than re-inferring it. A resolution fact must name a real constructor, its recorded arity must match the constructor's declared arity, and its field index must be in bounds; dictionary evidence must name a real instance (`Dict::Global`) or a real class with an in-bounds superclass projection (`Dict::Super`), recursing through `Dict::Tuple`. The one evidence form it skips is `Dict::Param`, a hidden dictionary parameter: its binder is not in per-node scope, and judging it would mean re-deriving the enclosing function's dictionary layout, which is inference, not checking. A handler residual fact must be paired with a handler node, use canonical operation/effect sets, name declared operations or builtin effects, and forward only operations that remain residual. The lane, type, and polymorphic-local families are stored but not independently asserted.

## 9. Elaborator {#elaboration}

Elaboration is the surface-to-core translation: it turns the type- and effect-checked surface tree into the [call-by-push-value core](#the-core-calculus) above, making explicit everything the surface left implicit. The checker already did the deciding and recorded each result in the [checked HIR](#the-checked-hir) above, so elaboration is a second traversal that reads it and emits, rather than re-deriving anything: the checker decides, the elaborator builds.

An executable build first closes the checked program over its entry point. Every imported or prelude definition and instance that `main` cannot reach, through a name occurrence or through the dictionary evidence the checker recorded at a dispatch site, is dropped before this traversal, while the root file's own definitions and every type, effect, class, and alias declaration stay. The checker has already judged the whole program by then, so no diagnostic is lost; the identity, check, and report surfaces elaborate the whole namespace they are asked about.

### 9.1 The Typed Elaboration Boundary {#typed-elaboration-boundary}

The elaborator first emits the compatibility Core shape, then routes it through private typed builders before any downstream pass may consume it. Those builders combine the checked declarations, constructor and operation environments, and elaborated signatures into a witness-carrying Core in which every value has a type and every computation has a result type and effect row. Construction is not another source-language inference pass: it reconstructs and checks the explicit evidence at the boundary, including quantified signatures, row instantiations, handlers, and representation-preserving coercions.

An independent verifier then proof-checks the completed typed artifact without unification or inference. Typed builders and rewrites produce explicit unchecked assemblies; only successful whole-program verification can mint the opaque phase marker that crosses the erasure boundary back into executable Core. SCC fragments remain unchecked until regrouped, where the global-name set is also revalidated. Steps that already own the complete verification environment may perform this transition internally. Effect lowering retains that environment and its constructor table as one closed artifact: every callback result is re-audited under the retained environment, and only the artifact may erase and validate the final stage. The erased pipeline's `ElaboratedCore` and `LoweredCore` wrappers follow the same consume-and-validate rule: their public doors run the stage lint, and adding synthesized functions consumes and revalidates the wrapper, so a checked claim cannot become stale. Environment, construction, and verification failures use the compiler's structured error variants and canonical internal codes `E9995`, `E9996`, and `E9997`, while erasure and specialization compatibility failures use `E9994` and `E9993`. Callers therefore never need to interpret an opaque error string.

Erasure is required to be semantic identity. The conformance gate compares `prism dump core-hash` with the typed boundary enabled and bypassed for every runnable corpus program; the output must be byte-identical. Typed witnesses therefore cannot perturb Core identity, optimization inputs, or executable behavior.

Three things are made explicit here. Type-class constraints become dictionary-passing: each constraint the checker discharged is emitted as a global instance dictionary, a hidden dictionary parameter, or a projection of a superclass dictionary, and every method call becomes a field access on the resolved dictionary (see [type and effect inference](#type-and-effect-inference)). The `show` method itself is dictionary-dispatched like any other class method; separately, a few type-directed lowerings are resolved against the checker's span-keyed type table: the `print`/`println` and interpolation display, exponentiation (`^`), and indexing (`a[i]`) each read their operand's head type back and emit the matching builtin. And a `match` is lowered to a decision tree, the one part of elaboration large enough to be its own pass, below.

That the elaborator only transcribes is visible in the dumps. `prism dump hir` serializes `NodeFacts` as a versioned JSON fixture (`prism-hir-fixture-v2`), including operation-local handler residual proofs, in the machine form the [bootstrap boundary](#bootstrapping-and-self-hosting) consumes. Committed goldens pin it byte-for-byte and regenerate only through an explicit acceptance step, and the [WebAssembly playground](#webassembly) renders it prelude-stripped into a declaration-and-facts view; stacked over the core, the two make the transcription concrete. Take a record whose one field is projected:

```prism
type Pt = Pt { x : Int, y : Int }
fn getx(p : Pt) : Int = p.x
```

The checked HIR keeps `getx`'s interface and the single node carrying a substantive fact, the field access resolved to a constructor, a field index, and an arity (`Pt.0/2`), the bare literal-type nodes dropped as noise:

```text
-- Declarations
getx : (Pt) -> Int

-- Checker facts (1 node)
#1289  ty=Int  res=field Pt.0/2
```

and elaboration reads that `field Pt.0/2` fact and emits the projection with no second look at the type system:

```text
fn getx(p) =
  return p to t@733
  case t@733 of
    Pt(t@734, _) =>
      return t@734
```

The node id is an internal per-node counter and the temporaries are fresh; the point is the alignment, the resolution the checker recorded, `field Pt.0/2`, being exactly the projection the core takes, fact for instruction. The playground stacks the two panes, checked HIR over core, so an edit shows both at once.

The output is `Expr<Core>`, the sugar-free phase in which the surface's sugar constructors are uninhabited (see [desugaring](#desugaring)), so a construct elaboration fails to translate is a compile-time type error in the compiler rather than a runtime fallthrough.

### Pattern-Match Compilation {#pattern-match-compilation}

A `match` is compiled to a decision tree. The arms form a matrix whose rows are arms and columns are argument positions. The compiler selects a column, partitions the arms by the head of that column's patterns, and emits a test: a `Case` on the constructor tag of the scrutinee (the value being matched) for a constructor column, or a chain of equality tests for a scalar column. Wildcard rows form a default sub-matrix shared by the branches that fall through. A guarded arm compiles to a conditional that re-enters the remaining arms when the guard fails. Exhaustiveness, proven by the checker (see [patterns](./spec.md#patterns)), guarantees every scrutinee reaches an arm.

Every arm reaching the matrix is a single alternation-free pattern: alternations were expanded in [desugaring](#desugaring), and a parameter written as a pattern is by then an ordinary `match` around the body. So there is one arm shape to compile and one decision tree to build, whichever surface form produced it. The single residue of expansion is reachability, which needs to know which arms came from one source arm: a flag set on every arm after the first of an expansion marks the run, and the checker judges the run as a unit, calling it useful when any of its alternatives is and withholding all its rows from the matrix until the run ends. One alternative therefore cannot shadow another inside the arm the author wrote, and a genuinely dead arm is reported against the whole alternation.

The splitting is easiest to see on a two-column match. Three rows, but the tree tests each component once: splitting on the first component partitions the rows, the wildcard row `(_, Nil)` falls through into the `Cons` branch as its default sub-matrix, and no pattern is ever examined twice:

{{#tabs }}

{{#tab name="Surface" }}

```prism
fn both_ready(a : List(x), b : List(y)) =
  match (a, b) of
    (Nil, _) => false
    (_, Nil) => false
    (Cons(_, _), Cons(_, _)) => true
```

{{#endtab }}

{{#tab name="Decision Tree" }}

```prism,ignore
case a of
  Nil  => false              -- row 1 wins; row 2's wildcard is dominated here
  Cons =>                    -- rows 2 and 3 remain: split on column b
    case b of
      Nil  => false          -- row 2, the wildcard row, as the default
      Cons => true           -- row 3
```

{{#endtab }}

{{#endtabs }}

## 10. Effect Lowering {#effect-lowering}

Effect lowering removes `Handle`, `Do` and `Mask` from typed Core. A handler delimits the continuation between an operation and the handler that answers it. A clause can discard this continuation, call it directly, store it or resume it more than once. See [effects and handlers](./spec.md#effects-and-handlers).

The compiler chooses a representation for each operation. A producer, every store of its callbacks and every reader must agree on what arguments a callback takes and what it returns. If evidence cannot cross a boundary with a consistent type, the same builder can give every operation a continuation cell. An independent verifier checks the resulting program, including its synthetic constructor table. A verification error stops the compilation.

Arena preparation is followed by a bounded convention pass that separates statically named higher-order callees by the exact mask-aware thunk signatures their direct calls demand. It preserves schemes and call instantiations, leaves unknown and first-class uses on the conservative original, prunes unreachable variants, and re-verifies the arena-prepared program. One effectful callback use therefore cannot change the convention paid by every pure use of the same combinator.

Two erasure pre-passes run before handler translation, each recognizing a statically fixed handler shape and rewriting it to direct code, leaving the remaining operations for the handler builder. **Var erasure** rewrites an escape-checked local `var` (a closed two-operation `State` handler, see [local mutation](./spec.md#local-mutation)) to a mutable cell: `get` becomes a cell read, `set` a cell write, and the block is wrapped in a fresh-cell allocation. It is sound exactly because the escape analysis proved the var's continuation is never resumed more than once, so the shared cell and pure-state copies agree; a multishot use disables it. **Control erasure** rewrites the internal `break`/`continue`/`return` effects (see [imperative control flow](./spec.md#imperative-control-flow)), whose `never` handlers have fixed templates, back to direct control flow. It runs after variable erasure. When no effect constructs remain, the compiler classifies the program as **pure**. An ordinary imperative loop can then compile to a `musttail` loop without per-iteration allocation.

With a mutable local in scope and a direct prelude range such as `for i in srange(0, n)`, the compiler can evaluate the bounds once and use the same loop driver as `while`. This avoids building nested stream continuations. Qualifiers, `continue`, shadowed range producers and bounds that might emit retain the stream translation. The loop passes private locals as arguments. A `break` transfers their current values to the loop exit, while a function return or a non-resuming error can abandon the remaining iterations. Captured cells and unrecognized writes keep their original representation.

For [indexed access](./spec.md#indexing), the checker selects the key and element types from the receiver. Pruning and elaboration share the same accessor lookup. Given a `Data.Matrix.Matrix`, a literal pair in `m[i, j]` becomes a call to `entry(m, i, j)`. The compiler evaluates the coordinates in order and skips building a list. An existing list key goes to `at_matrix`. Writes follow the same split between `put_entry` and `matrix_set`.

A single-use `FloatBuf` read can feed floating-point arithmetic and a buffer store directly in registers. The native backends check the index before accessing the element. They store directly when the buffer has one owner and call the copying runtime path when it is shared. Values that cross a closure or ordinary function boundary use the existing boxed representation.

For a cell-backed update such as `b := tbuf_set(b, i, tbuf_get(b, j))`, the shared native emitter evaluates the arguments while the cell still holds its old value. If an argument throws, the handler and any cleanup see that value. When the result goes straight back to the cell, the emitter releases the cell's reference just before the buffer primitive runs. The first argument still owns the buffer. The primitive can now update it in place when unique, and copies it if another owner remains. Only primitives that cannot invoke user code qualify.

**Handler conventions** combine direct calls, accumulator threading and queue-backed continuations in the same program. An operation that reaches the entry point unhandled raises a runtime fault when performed. Creating a thunk that could perform it has no such effect.

**Direct evidence passing and state threading** avoid capturing the continuation where the clause judgment proves parameter passing sufficient. A clause that resumes once in tail position is one such case. Each operation is assigned a stable numeric id by sorting the operation names, and a call-graph fixpoint computes each function's latent set, the operations still performed anywhere in its call-graph closure. An effectful function then gains one extra parameter per latent operation, `ev@<id>`, a thunk holding the active handler clause. Performing an operation forces that thunk directly; a `handle` binds fresh clauses for its body's latent operations; and every call site appends the callee's, in ascending id order, so the convention is positional and stable. A first-class thunk that escapes carries clause parameters for its own latent operations, threaded at each force site. What to thread where is computed by an interprocedural least-fixpoint flow analysis that derives, for every function, the operation signature of the thunk it returns and of each thunk-valued parameter. Resume-use and fold-shape classification follows aliases, branches, and nested thunks with explicit heap worklists, so effect analysis does not inherit Core-tree depth.

A uniform single-operation fold handler, the shape a [stream](./spec.md#streams) consumer takes, is threaded one step further. Such a clause folds every `emit` into an accumulator, so it is rewritten to an accumulator transformer `\acc -> acc'`, and the producer it wraps becomes a loop that carries the accumulator from one emission to the next instead of allocating a value per step. A consumer that can stop early, like `stake`, returns a two-state tag (continue or done) that the producer checks, so the loop exits without unwinding. For this direct fold, that tag is the only control representation needed: no captured continuation and no operation cell, so a `smap`/`skeep`/`stake`/`ssum` pipeline allocates neither an intermediate list nor a per-operation cell.

```prism
{{#include ../examples/streams.pr}}
```

**Reified continuations** let a handler retain a resumption or call it multiple times. An `EPure` cell holds a completed answer. An `EOp` cell holds an operation identifier, mask depth, payload and continuation. The helper `ebind` composes a pending computation with its next step. When every branch of the head visibly returns `EPure(x)`, the compiler binds `x` directly, preserving any preceding effects and skipping the cell and continuation closure.

That continuation is held as a **type-aligned queue** (the Freer representation, [Kiselyov & Ishii, 2015](bibliography.md#kiselyov-ishii-2015)): a persistent catenable tree of Kleisli arrows whose append (`snoc`, one `ebind`) and join (`concat`, the splice at a forwarded operation) are O(1), and whose `uncons` re-associates the left spine, so a continuation extended by repeated `ebind` drains in amortized O(1) per step rather than the quadratic re-association a trampoline would redo on every bounce. The tree is never mutated, only rebuilt sharing its leaves, so a captured continuation stays cloneable for a multishot resume.

A `handle` becomes a generated driver function that case-dispatches the reified tree: an `EPure` runs the return clause, an `EOp` whose id the handler names and whose skip count is zero runs the matching clause, and any other `EOp` is re-emitted outward with a re-entry continuation, which is how an inner handler forwards an operation it does not catch.[^eop-skip] This is exactly the interpreter's dispatch (see [backends](#backends)), so the two agree by construction.

[^eop-skip]: An `EOp` carries a `skip` field, its mask depth, the number of matching handlers it must still bypass; a `mask` driver increments it and the handler driver only fires when it is zero.

Set `PRISM_EFFOP_STATS=1` when running a native binary to count closure cells, continuation queue leaves and nodes, and reified operation cells. Match each literal ID to the `op` lines of `prism dump effect-plan` for the same build. Dynamic IDs (including forwarded operations) are counted separately. A fused operation can run without allocating any operation cells. An unrelated stream can still thread its accumulator without allocating an operation cell for each element.

**Constant-stack driving** keeps a forwarded resumption from growing the native stack with every hop. The trampoline defers a stack-growing call in an `EBounce` cell. The `prism_drive` loop forces those cells until it sees an answer or a pending operation. The native tests exercise deep forwarding and cycles between functions of different arities.

```text
{{#include ../examples/free-monad.txt}}
```

In this example the inner handler handles `Log` and forwards `raise` to the outer `Exn` handler. The outer handler returns the error code without resuming, so the program prints `1`, `2` and `-7` on separate lines.

```prism
{{#include ../examples/eff_forward.pr}}
```

### 10.1 Arena Allocation {#arena-allocation}

Prism expresses arena allocation as another handled capability rather than a surface storage mode. The standard-library `Arena` module defines a single-shot `Alloc` effect and `with_arena : (() -> a ! {Alloc}) -> a`. Ordinary code contains no implicit allocation effect: constructors outside `with_arena` remain ordinary Core values and take the same `prism_alloc` path as before.

During preparation, the arena analysis finds functions that install an `Alloc` handler and resolves the entry thunks passed to them, descending into thunk values so an installation inside a loop body or closure counts like one at the top of a function. It computes `arena_only = arena_reachable \ otherwise_reachable`, where the otherwise side likewise sees through thunks but carves out the entry thunks passed to installers (those are precisely the arena side of the subtraction). In that arena-only set, a returned constructor or tuple is split into `Do(alloc, arity)` followed by `InitAt(cell, value)`, and each installer's `handle` is bracketed with the runtime region hooks: `arena_enter` opens a region and yields a depth token, and `arena_exit` threads that token plus the activation's result, so the bracket is data-dependent and an unbalanced pairing traps rather than corrupting. The handler discharges `alloc` to `prim_arena_bump`; after effect lowering has removed the `Do`, the shared emitter lowers `InitAt` by storing the tag and fields into the returned raw cell. This transformation fixes the allocation boundary before the compiler selects handler representations.

The exclusion is part of the contract. A helper reachable from both arena and non-arena paths stays on the ordinary allocator unless the compiler can specialize it, preserving byte identity for its non-arena callers. Closures and `RefNew` cells also remain on the ordinary path. The regression corpus exercises both an arena-only list builder and the shared-helper exclusion. `@ noalloc` still rejects `Do(alloc)`: changing the allocator makes a cell cheaper, not nonexistent.

At runtime each `with_arena` activation owns one block-chained bump region linked with every native program. `prism_bump` carves cells from the innermost open region and marks them arena-owned with a bit in the refcount word, so `dup`/`drop`, the child-scan decrement, and reuse tokens are no-ops on them and every `rc == 1` uniqueness fast path correctly sees them as never-unique; with no open region it delegates to `prism_alloc` unchanged. At `arena_exit` the runtime deep-promotes every arena-owned cell reachable from the activation's result into ordinary refcounted cells (a value may escape its region; escape costs a copy, never soundness), copying each region cell at most once so a shared sub-structure escapes shared rather than expanded, releases the refcounted children the region's cells own, and reclaims the whole region in O(blocks). The closed `{Alloc}` row on `with_arena`'s body is what makes the bracket sound: no foreign effect can unwind past the return clause, and the `once` grade forbids a multishot resume across the boundary. The result is the only escape channel (again the closed row), so promotion at exit covers every value that can outlive its region. The promotion corpus exercises this escape path, and performance ratchets pin the zero-`prism_alloc`-per-element claim.

### 10.2 Concurrency {#concurrency}

Prism has no built-in threads, event loop, or async runtime. The `Concurrent` standard library defines an `Async` effect and a handler, `run_async`, that schedules fibers cooperatively. The schedule is deterministic (fixed by the program's structure, not a clock), the scheduler keeps no mutable state, and it runs in constant native stack. The full API is the [`Concurrent`](./stdlib/concurrent.md) reference; this section is how the pieces above realize it.

The `Async(a)` effect is parametric in the fibers' shared result type `a`, with operations `fork(() -> a ! {Async(a) | e}) : Fiber`, `yield`, `await(Fiber) : a`, `cancel(Fiber)`, and a buffered FIFO `channel`/`send`/`recv`; sharing one result type is what lets a single run queue hold every fiber without existentials. With no shared mutable cell the handler cannot poke a run queue in place, so it reifies each step instead: a `step` function runs a fiber body to its next `Async` operation and returns a `Cmd` (`Forked`, `Yielded`, `Awaited`, `Cancelled`, `Opened`, `Sent`, `Recving`, or `Finished`) with the fiber's continuation captured inside, and a pure `drive` loop interprets one `Cmd` at a time, threading an immutable `Sched` record that holds the run queue, the finished results, the parked awaiters, the cancelled set, and the channel buffers. A blocked fiber parks its continuation in `Sched`. The scheduler wakes it by returning the continuation to the queue. The typed lowering pass represents these escaping continuations as cells. Constant-stack driving lets the loop run an unbounded number of steps without growing the native stack.

A fiber performs more than `Async`, so the reified `Cmd` must store continuations that perform arbitrary effects, and its effect row is therefore a [row-kinded parameter](#kinds-and-rows), `type Cmd(a, e : Row)`, threaded through `Cmd`, `Sched`, and the scheduler functions to make the whole library polymorphic in the fibers' effects. The handler's type is `run_async : forall a e. (() -> a ! {Async(a) | e}) -> a ! {e}`, discharging `Async` and leaving `e`, so fibers that perform `IO` yield a run that performs `IO` and fibers that perform a capability `E` yield a run that performs `E`, written once for every row. This stays sound through the ambient-row discipline of the type checker: at a `fork` the fiber's row variable is tied to the caller's ambient row rather than opened fresh, so forking a fiber that performs `E` forces `E` into the caller's row and out through `run_async`, and a fiber cannot perform an effect no handler was demanded for. It is the same forwarding used by nested handlers, now through the scheduler, a fiber's capability tunnelling past the non-handling scheduler to an outer handler exactly as an `EOp` the driver does not name is re-emitted outward; that is the capabilities-as-handlers pattern, where a capability is granted with an ordinary `handle` around `run_async`.

The structured wrappers are ordinary functions over these operations: `scope(tasks)` forks a list of fibers and awaits them all on a successful run, `cancel(f)` records the fiber and its descendants in `Sched` so their next resume delivers the non-resumable cancellation signal, and a `channel` carries the shared type `a` with `send` handing its value to a waiting receiver or buffering it and `recv` taking the buffer head or parking the fiber, the same reify-and-thread machinery as `await` keyed by a channel id rather than a fiber id. Requested, unwinding, and completed cancellations are separate scheduler sets: entering the unwinding set removes the request and masks subsequent requests, so an `on_cancel` cleanup may itself yield or await; a child forked during that dynamic extent is immediately requested to stop. A target enters the completed set only after its `never` unwind reaches `step`, so `try_await` can join that point and never return `Was_Cancelled` before installed cleanups finish. If cleanup fails, completion is never recorded and the scheduler run fails instead.

Failure has one scheduler-global policy, not a hidden nursery identity: an unhandled `fail()` in any fiber marks every other live fiber and its descendants for cancellation, drains runnable cancellation work, and re-performs `fail()` from `run_async`/`run_lifo`. If fiber 0 is among those victims, its requested stop and yielding cleanup take priority over failure deferral; only its normal continuation is withheld. `scope` is therefore a structured success-path join, not a failure-isolation boundary; a scoped task failure also cancels unrelated live fibers in the same run. Explicitly cancelling fiber 0 uses the same deferred termination path, so queued descendant cleanups run before the boundary fails. A cleanup parked with no runnable producer reaches the existing empty-queue failure, while a cleanup that continues generating work can diverge normally. Because cooperative `cancel` is a source `Async` operation rather than an external observation, its deterministic scheduler steps add no replay event. Composed with the [`Replay`](./stdlib/replay.md) handlers, a concurrent run that draws randomness or reads input records records only those capability observations and replays to the identical result, its capability effects tunnelling out of `run_async` and into `record`/`replay` like any other.

## 11. Reference Counting and FBIP Reuse {#reference-counting-and-fbip-reuse}

Allocation checks, `dump fbip` and native compilation share the same typed reference-counting and reuse passes. Allocation checks run before optimization with the declared borrow signatures. The dump keeps handlers visible and uses the configured borrow inference. In a handler, an operation clause owns its arguments and a return clause owns its result. The resumption belongs to the handler.

Native compilation runs these passes after effect lowering, so it counts evidence parameters and any reified cells as ordinary values. Memory is managed by Perceus-style reference counting ([Reinking et al., 2021](bibliography.md#reinking-2021)): every parameter and binding is owned and consumed exactly once on every control-flow path from its binding to the end of its scope; a second use inserts a `dup` and an unused value inserts a `drop`. Perceus places these operations precisely rather than conservatively at scope exit, which frees a cell at the earliest point the reuse pass below can claim it. Insertion carries ownership partitions, borrow masks, lazy case-arm renames, and value/thunk reconstruction on explicit frames, retaining the same source-order fresh-name sequence without inheriting Core depth from the caller. Closure captures are borrowed (read without being consumed) and duplicated before a consuming use, as is a `borrow` parameter (see [declarations and programs](./spec.md#declarations-and-programs)). The parameters a function borrows are recorded as a per-function bit vector, its interprocedural **borrow signature**, which every caller consults to place its `dup`/`drop` correctly. Those signatures are inferred as well as declared: a call-graph fixpoint marks every parameter a provably pure function only reads, so a read-only traversal loans its argument across the call rather than threading a retain and release pair through it. Discovery uses the canonical iterative visitor, loan inference carries environments and delayed fixpoint updates on explicit frames, and tail recognition classifies a borrowed virtually reassociated arena. Allocation-certificate and linearity checks likewise reduce nested computations and values over explicit postorder worklists, preserving path joins, scopes, captures, call certificates, and diagnostic order without using stack growth. Inference augments the declared annotations at this boundary alone and is a pure function of the checked source, so like handler representation it is a cost decision the program's observable behavior cannot reveal, never part of a definition's identity. Because that signature crosses call sites, it is one of the analyses that complicates the move to separate compilation (see [name resolution and modules](#name-resolution-and-modules)).

The reuse pass then turns drops into in-place updates. When a uniquely owned scrutinee is dropped and the continuation rebuilds a constructor of the same or smaller size, the `drop` becomes a scoped reuse node, `WithReuse { token, freed, body }`: it frees the cell once and binds a **reuse token** over the continuation, and the rebuild spends that token with an in-place `Reuse(token, ctor)`, so `map` and tree rebuilds mutate the spine in place. Selection records the all-or-nothing branch decision in a flat plan arena, then an explicit continuation worklist consumes the owned input and reconstructs it without recursive descent. The token is a binder that only a `Reuse` may name, and the rewrite spends it on every control path or declines wholesale (keeping the safe no-reuse body), so freeing a cell once and spending its token at exactly one allocation are well-formedness properties of the term rather than a condition checked afterward.

After checking ownership balance, Core records buffer updates whose result immediately replaces a reference cell. Only a retain of that cell may intervene. Native code releases the old contents after evaluating the arguments. Any retained alias still forces a copy.

An independent verifier re-checks that output. `fbip::balanced` re-simulates the inserted `dup`, `drop`, and reuse operations as a linear-token machine: each owned binding starts with one token, a `dup` adds one and a `drop` or consuming use removes one, a use may never drive the count below zero, every binding must reach zero before leaving scope, the two arms of a branch must agree, and a `WithReuse` grants its token exactly one credit the body must spend. The simulation carries scopes, branch environments, case joins, and nested thunk checks on one explicit worklist, so a deep computation or value does not inherit stack depth from its caller. It runs over the reference-counted core on every interpreter entry and across the whole example and test corpus, so an under-`dup`, an over-`drop`, or an unbalanced branch left by the insertion pass surfaces as an internal error rather than a leak or a double free at run time. Core Lint adds the dual direction under `PRISM_CORE_LINT` (see [lint, telemetry, and parity](#lint-telemetry-and-parity)): its reuse-token overspend check is an explicit path-sensitive worklist, covering the fault the balance check does not see without inheriting tree depth from its caller.

The `fip`/`fbip` annotations (see [declarations and programs](./spec.md#declarations-and-programs)) are the fully-in-place discipline of [Lorenzen et al. (2023)](bibliography.md#lorenzen-fp2-2023), here static checks layered on these passes. `fbip` proves zero fresh allocation and a call-graph closure over annotated, allocation-free callees. `fip` adds two further properties: linearity (each owned binding is consumed at most once, checked on the source term, with scalars exempt because adjusting the count of an unboxed word costs nothing) and bounded stack. Tail-call and tail-modulo-constructor/addition classification follows virtual bind reassociation, branches, cases, reuse scopes, and nested values with explicit worklists. It is shared with codegen, so an accepted `fip` function always lowers to a loop; acceptance never outruns what the backend emits.

A reuse token can be empty when its input cell is shared, so the certificate charges the fresh-allocation fallback. Handler installation and performed effects also require a bound on lowering-generated cells; without one, finite allocation claims are refused. These conservative checks do not disable runtime reuse or effect lowering.

Allocation budgets include fresh boxes for `I64`, `U64`, and `Float` literals, as well as aggregate and closure cells. Literal strings are static cells. Arithmetic on `Int` can allocate when it leaves the tagged-immediate range; fixed-width and floating-point results can require boxes. Operations without a proven bound, including string and collection builtins, cannot satisfy a finite allocation certificate. Comparisons and immediate values remain allocation-free, and branch scrutinees contribute their own allocation costs.

`@ bounded_stack` exposes that stack judgment independently. The checker uses the same direct-call graph, strongly connected components, and tail-recursion classification as `fip`, but permits allocation and non-linear uses. Every member of a recursive component and every user-defined direct callee must carry `@ bounded_stack` or `fip`; known constant-stack primitives are admitted, while an indirect call is rejected because its callable type has no stack certificate. A failure names the first uncertified callee or recursive obstruction. Passing claims are erased before Core, so the annotation changes acceptance rather than generated behavior.

`@ linear` exposes the ownership judgment independently over raw Core, before reference counting inserts the `dup` and `drop` operations that realize ownership. Its type-aware walk permits each owned non-immediate parameter, pattern field, local result, and closure capture at most one consuming use on a control path, while tagged immediates are unrestricted. Borrowed parameters fail the claim. Direct calls that receive an owned value must target an `@ linear` or `fip` function; indirect calls decline conservatively because callable types do not yet carry the certificate. The check shares the `fip` linearity implementation but does not constrain allocation or stack growth, and its passing claim erases before Core.

```prism
{{#include ../examples/fip_list.pr}}
```

This turns a familiar library idiom into a checked one. A mutable structure presented behind a pure interface, a buffer or array updated in place under an API that appears to return a fresh value, is written by hand throughout functional libraries (OCaml's Base and Core are full of such in-place blits), and its correctness rests on the author having reasoned that no other reference can observe the mutation. Prism derives the idiom from ownership rather than trusting it: the reuse pass updates in place exactly when the scrutinee is uniquely owned, and the independent `fbip::balanced` verifier re-establishes that on every control path before anything runs. The hand-written version hopes the aliasing is safe; here the safety is a property of the term the compiler has already proved.

## 12. Backends {#backends}

Prism has three backends over one core: a tree-walking interpreter that is the reference oracle, and two native backends that must match it byte for byte. The interpreter branches off before effect lowering, consuming the optimized elaborated Core directly, while the native backends consume the effect-lowered, reference-counted form; the parity oracles hold the two routes to identical observable behavior. The native backends share a single generic emitter, so the differences below are narrow.

### 12.1 The Interpreter {#the-interpreter}

The tree-walking interpreter is a flat CEK (control, environment, continuation-stack) machine. Pending work lives on an explicit heap stack of frames rather than the host call stack, so object-program recursion never overflows it. A frame is one of: `Bind` (await a result, then continue with the rest of a sequence), `Args` (await a function before applying it), `Handle` (an installed handler), `Mask` (a masking frame), and `Restore` (unwind a name binding; a `Restore` already on top marks tail position, which is where the machine recognizes a tail call).

This machine makes the delimited continuation of [effects and handlers](./spec.md#effects-and-handlers) concrete: performing an operation searches the frame stack outward for a matching `Handle`, decrementing the skip count past masked frames, and the **captured continuation** is exactly the slice of frames between the `do` and that handler, the handler included. Resuming pushes a clone of that slice back onto the stack, so the same resumption can be pushed again, which makes `k` multishot. The native backends realize this same frame stack in the runtime as a chain of counted frame cells linked by a `next` field, one cell per `Bind`, `Handle`, and `Mask` frame; resuming splices a clone of the delimited slice onto the current chain with `prism_kont_splice`, which copies and relinks the slice in two iterative passes, so a deep continuation is captured and re-entered in O(1) C stack regardless of its depth, and an abandoned continuation is freed through the same iterative refcount worklist (see [reference counting](#reference-counting)). The [effect lowering](#effect-lowering) pass represents this frame slice in the continuation field of an `EOp` when a handler needs to retain it. Direct calls and threaded state avoid allocating continuation cells.

### 12.2 The Shared Emitter {#the-shared-emitter}

Both native backends drive one generic emitter; the whole of its dependence on the target is a single Rust trait, `Isa` (instruction set architecture), the abstract backend interface. The emitter owns every decision with semantic content: case dispatch, closure and constructor allocation and reuse, reference-count placement, and tail-call lowering.[^tailcall-variants] `Isa` itself is only instruction _spelling_: about forty leaf methods (`const_int`, `bin`, `load`, `store`, `call`, `switch`, `ret`, and so on) that know nothing of what a Prism program means. The LLVM backend spells them through inkwell; the MLIR backend writes them as textual `llvm`-dialect ops. The two targets are structurally identical but for one point, how control flow merges: LLVM joins branches with `phi` nodes (a value chosen by which predecessor arrived), MLIR with block arguments (the value passed to the successor block). The emitter abstracts that single difference behind `jump_merge` (hand a value to a merge point) and `open_merge` (open the block that receives it), so the shared Core walk is oblivious to which discipline the backend below it uses.

[^tailcall-variants]: A self-tail call of equal arity becomes a `musttail` loop, and a constructor- or accumulator-shaped tail call, one whose result feeds a constructor or an integer accumulator, becomes a destination-passing loop that writes its result into an address passed as a hidden parameter rather than returning it, using the same classification the `fip` check reads (see [reference counting and FBIP reuse](#reference-counting-and-fbip-reuse)).

The emitter and `Isa` split responsibilities at one boundary. The emitter walks the fully-lowered Core (after effect lowering and reference counting) and, node by node, mints an SSA operand _name_ for each result and drives `Isa` with those names; `Isa` never sees a Core node, and no third IR sits between the two. Codegen is therefore a single Core walk that emits a stream of instruction calls: `Comp`/`Value` in, `String` operand names threaded through a register map, `Isa` calls out, target text at the leaves. Every Core-level judgment (evaluation order, allocation, reference counting, tail-call and reuse classification) is made once in that walk, above `Isa`, which is why a backend inherits all of it and spells only instructions.

A new target is therefore a Rust `impl Isa` and nothing else. Retargeting Prism to some other machine, a real ISA or perhaps a 6502 or a Minecraft redstone computer, is writing those forty methods and inheriting the calling convention, reference counting, pattern-match trees, tail-call loops, and in-place reuse unchanged, never restating what the language does. The split earns two things: the two shipped backends come out byte-identical by construction, so the parity gate (see [verification](#verification)) holds for free rather than by reconciling two hand-written code generators, and a backend becomes an afternoon of instruction spelling rather than a second implementation of the compiler.

### 12.3 Symbol Namespaces {#symbol-namespaces}

Several definers emit into one flat native symbol space: Core functions, whose names come from user source; the families the emitter generates itself (one body per lambda tag, one dispatcher per apply arity, one hole-passing helper per tail-modulo-constructor loop); and the C runtime. Nothing coordinates them, and the names are not the compiler's to choose: `bump`, `alloc`, and `box` are ordinary things to call a function and are also runtime intrinsics. A program that names one of them the same way the runtime does emits a second definition of it, and the failure surfaces at the link step as a duplicate symbol rather than as a diagnostic.

Detection is the wrong instrument. Rejecting `fn bump` is a language regression, and a check against the runtime's current symbol table rots the moment the runtime gains a function. So the prefixes are chosen instead so that collision is not a thing that can be spelled: each is `prism` followed by a distinct character, so two symbols from different definers disagree at a fixed index and cannot be equal, whatever either side is renamed to later.[^symbol-namespaces] The argument is machine-checked twice over. That the prefixes are pairwise distinct is a `const` assertion in the compiler, so a change that collapsed two of them fails while the compiler itself compiles; that the runtime respects its half is a test over the embedded runtime sources, since the C side is where a stray definition would otherwise slip in unnoticed. One crossing is deliberate and is the reason the entry point is named at all: `main` is an ordinary Prism function, so the runtime calls it by its mangled name like any other, and that single name is the only place C reaches into the Core-function namespace.

[^symbol-namespaces]: `prismfn_` for Core functions, `prismlam_`, `prismap_`, and `prismtrmc_` for the emitter's generated families, and plain `prism_` for the runtime, which keeps its several hundred symbols unchanged. Discriminating on one character rather than on a longer reserved word is what keeps the property cheap to state and impossible to satisfy by accident.

A generated family earns a prefix of its own rather than a decoration on the Core name it derives from, because a decoration is forgeable. The same reasoning applies wherever a later pass wants to name a helper after a user function, which is why the emitter builds no symbol by hand and every family is minted in one place.

The prefix split makes different definers disjoint; the suffix encoder makes Core names within the function namespace injective. Core uses `.` for exported module members, `@` for private and hygienic names, and `$`, `%`, and `#` in synthesized names. Simply replacing `@` with `.` made `Wire@dec_list` and `Wire.dec_list` alias. Native names now use a reversible GHC-style `Z` encoding: `Z` doubles, common Core punctuation has a short code, and any remaining UTF-8 byte has a hexadecimal escape. Ordinary names such as `main`, `bump`, and `unwrap_or` stay readable. A test decoder proves the construction by round-tripping plain, qualified, private, specialized, generated, and non-ASCII names; the former adversarial pair is asserted distinct.

The bug this closes was quiet for a reason worth naming, because it generalizes. A collision only exists if both definitions survive to the link, so a one-line `fn bump` is inlined away and links cleanly while a recursive one does not: the defect was invisible to every small test of it and appeared only in a real program.

### 12.4 LLVM {#llvm}

The LLVM backend implements `Isa` over inkwell, emitting LLVM IR that `clang` compiles and links against the runtime. This is the default native path.

By default Prism runs no LLVM optimization passes itself: it verifies the module, writes bitcode, and hands the rest to `clang -O2 -flto=thin`, compiling the emitted bitcode and the C runtime so ThinLTO can inline the runtime into generated code. Every emitted function carries `nounwind` (Prism has no exceptions and this backend emits no invokes or landingpads), which lets the `-O2` pipeline drop unwind tables and treat each call as non-throwing. The backend knobs are distinct from the Core-to-Core `-O` of [optimization](#optimization): `--backend-opt <0|1|2|3|s|z>` (or `PRISM_BACKEND_OPT`) sets the backend pipeline level, defaulting to `2`; `PRISM_CC` picks the compiler/linker driver (default `clang`); and `PRISM_CC_FLAGS` appends arbitrary host-toolchain flags. ThinLTO stays on at every level in the default path, since it is what folds the runtime into the program.

`--direct-object` (or `PRISM_DIRECT_OBJECT=1`) is the development exception. Prism loads each emitted SCC bitcode module through the already-linked LLVM target machine, runs the selected LLVM pipeline, writes a native object in-process, and invokes `cc` only for the final non-LTO platform link against cached non-LTO runtime objects. It preserves the SCC bitcode cache boundary and changes only cost, but gives up cross-module and runtime ThinLTO; `--backend-opt 0` is therefore the intended low-latency pairing, while release builds retain the default ThinLTO path.

`StoreGet`, `StorePut`, and `StoreHas` are interpreter-only. The native backend rejects them with a diagnostic instead of emitting unresolved runtime calls because the runtime exposes no store ABI.

Native LLVM builds also retain the metadata needed to name generated code by the same content identity the interpreter's [kont envelope](#the-kont-envelope) uses. The shipped pieces are a `prism_native_kont_table` section with scheme, bundle digest, and symbol-to-definition-hash rows; an exact function-pointer table for reachable functions; and a `prism_native_kont_state_map` keyed by native symbol, definition hash, Core name, and arity.[^abi-word-slots]

[^abi-word-slots]: State-map version 1 uses `slot-format prism-native-abi-word-v1`: each row names the logical entry ABI words (`arg0=%a0:word`, `arg1=%a1:word`, ...), matching the backend convention that every Prism value crosses generated function boundaries as one `i64` word.

When `PRISM_NATIVE_KONT_FRAMES` is enabled, generated functions also maintain a bounded thread-local shadow stack of those entry ABI words, and musttail calls retarget the top shadow frame before the LLVM `musttail` call so the instrumentation does not invalidate the verifier's tail-call shape. The runtime can expose raw state-map bytes, resolve a known entry pointer or captured program counter back to a definition hash, walk native frames into stable symbol-plus-PC-offset anchors, and format any shadowed entry values in a native-kont manifest. A restricted resume primitive can re-enter an exact generated function entry by native symbol and captured ABI words through the retained pointer table, refusing arity mismatches and arities outside the small fixed C-call family.

What does not ship is arbitrary native continuation resume. The frame metadata identifies code positions and entry values; it does not serialize mid-basic-block locals, stack slots, or registers. Mid-basic-block stack/register resume remains deliberately unsupported.

The instruction-level mapping this backend drives `Isa` through, worked node by node, is [its own section](#lowering-core-to-llvm), since the MLIR backend emits the identical shape and the mapping is worth reading independent of either target.

### 12.5 MLIR {#mlir}

The MLIR backend implements the same `Isa` by writing textual MLIR in the `llvm` dialect. Sharing the emitter makes its output byte-identical to the LLVM backend's, which the parity gate (see [verification](#verification)) enforces.

It emits textual `llvm`-dialect MLIR and stops there, touching none of MLIR's other dialects, passes, or its C++ builder infrastructure. Its role is to parity-check the shared emitter rather than provide a distinct dialect pipeline.

### 12.6 WebAssembly {#webassembly}

The compiler front end and the interpreter also compile to WebAssembly, so Prism type-checks and runs in the browser. This target hosts the interpreter, not the native code generators; the LLVM and MLIR backends are absent there. The web bundle serves the playground, the in-browser REPL, and the gallery residents from this one target: the boids scrubber, double pendulum, branching timelines, chaos counter, schedule map, teleport demo, content-addressed Merkle graph, and incremental graph. The Determinism Machine residents are not separate semantics. Each is a small wasm export over ordinary Prism examples: scrubbers replay a deterministic trace to frame `N`, branching continues from a serialized boids frame, chaos batches seeded schedules and checks one final-state hash, the schedule map renders individual seeded interleavings as navigable nodes over that same export, and teleport moves a `kont` envelope only over same-origin browser contexts, with receiver readiness, transfer ids, and code-hash agreement checked before resume.

### 12.7 Threat model {#threat-model}

[Determinism](spec.md#limits-of-determinism) provides no sandbox.

| Input                     | What to trust and how to run it                                                                                                                                                                                                                                                                     |
| ------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Trusted source            | Run in-process only if you trust its dependencies and the effects its handlers can perform.                                                                                                                                                                                                         |
| Untrusted source          | Interpret in a separate, restricted process. Limit memory, time and host access. A step budget cannot interrupt blocking I/O.                                                                                                                                                                       |
| Replay or wire bytes      | [Replay checks requests](https://github.com/sdiehl/prism/blob/main/tests/lineage_suite/run_lineage.rs#L794). [Wire rejects malformed frames](https://github.com/sdiehl/prism/blob/main/tests/cases/run/wire_hostile.pr). Authenticate the sender separately and isolate decoding of hostile inputs. |
| Untrusted packages        | Verify the [index signature](https://github.com/sdiehl/prism/blob/main/tests/package/pkg_transport.rs#L277) against a trusted key and check [object digests](https://github.com/sdiehl/prism/blob/main/tests/package/pkg_transport.rs#L66). Isolate builds and execution until you trust the code.  |
| Untrusted native binaries | Treat them as arbitrary machine code. Run only in an OS sandbox or isolated VM.                                                                                                                                                                                                                     |
| Continuation migration    | Resume only within a trusted origin and bundle. [Resume rejects a different program](https://github.com/sdiehl/prism/blob/main/tests/runtime/kont_suspend.rs#L145). Cross-origin execution is unsupported. Browser isolation is **unbacked** by end-to-end tests.                                   |

#### How it has been tested {#how-it-has-been-tested}

Every harness below compares two implementations of the same semantics. The reference interpreter is the oracle unless the row says otherwise.

| Harness                                                                                       | Corpus                                                                              | What it has found                                                                                                                                                                                                                                     |
| --------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [Native parity](https://github.com/sdiehl/prism/blob/main/tests/native/parity.rs)             | 370 programs, native output and leak count against the interpreter                  | An unspent ownership loan in the shared emitter, refused at compile time on one corpus program.                                                                                                                                                       |
| [Tier equivalence](https://github.com/sdiehl/prism/blob/main/tests/tier_equiv/gate.rs)        | 128 seeded effect programs at O0, O1 and O2 against a separate output model         | 11 reduced programs now pinned in [`tests/fixtures/tier_equiv`](https://github.com/sdiehl/prism/blob/main/tests/fixtures/tier_equiv), among them a handler with wildcard parameters and a nested array update that printed wrong results on one tier. |
| [Native effect fuzz](https://github.com/sdiehl/prism/blob/main/tests/native/typed_fuzz.rs)    | 12 generated effect programs and 8 arena programs on LLVM, and on MLIR when enabled | No open finding.                                                                                                                                                                                                                                      |
| [Optimizer equivalence](https://github.com/sdiehl/prism/blob/main/tests/opt_equiv/gate.rs)    | Every runnable corpus program under each optimizer level and with each pass removed | No open finding. Two [engagement fixtures](https://github.com/sdiehl/prism/blob/main/tests/fixtures/opt_equiv) prove the sweep is not vacuous.                                                                                                        |
| [Lean oracle fuzz](https://github.com/sdiehl/prism/blob/main/tests/differential/lean_fuzz.rs) | 256 generated Core programs through the Rust interpreter and the Lean CEK machine   | No open finding.                                                                                                                                                                                                                                      |
| [Determinism](https://github.com/sdiehl/prism/blob/main/tests/differential/determinism.rs)    | Canonical hashes across compilation order, interleaving and parallel scheduling     | No open finding.                                                                                                                                                                                                                                      |
| [Runner faults](https://github.com/sdiehl/prism/blob/main/tests/tooling/prism_test.rs)        | A hanging test, an overflowing test and an empty suite                              | No open finding.                                                                                                                                                                                                                                      |

## 13. Lowering Core to LLVM {#lowering-core-to-llvm}

By the time the backend runs, [effect lowering](#effect-lowering) has removed `Handle` and `Do`, and [reference counting](#reference-counting-and-fbip-reuse) has inserted `Dup` and `Drop`. LLVM and MLIR share a planner that chooses how each direct call carries its arguments and result.

The general entry point (`prismfn_`) passes one word per value. On x86-64 and AArch64, a leaf function with a verified monomorphic signature can also have a second entry point (`prismwide_`). For example, a function taking a point `#{ x : Int, y : Int }` receives two words at that entry. The caller saves one heap allocation for the point. Nested products flatten in field order. Product results use LLVM aggregates, so the target decides how to return them. SIMD vectors travel as a packed `<2 x i64>` value, reinterpreted for each lane operation. Reference counting applies to the individual word fields and skips packed vector bits.

The planner checks the entire straight-line body before emitting a call. If a branch, dynamic lane index or opaque call prevents it from tracking the fields, it uses the general entry throughout that body. Closures, polymorphic calls and native continuation frame tracing also keep the word convention.

At a word boundary, a **value** is an immediate or a pointer encoded as `i64`. An `Int` literal uses `(n << 1) | 1`, so the literal `0` becomes `1`. `Bool` and `Unit` are also immediate. A `Ctor` allocates: `prism_alloc(arity)` returns a cell whose header the emitter fills by storing the tag at offset 8, then storing each field from offset 24 upward, and the cell's `ptrtoint` is the value word. A `Case` is the inverse and asks for exactly one shape: reinterpret the scrutinee as a pointer, `load` its tag from offset 8, and `switch`, one block per constructor plus a default that calls `prism_match_error` and falls into `unreachable` (the exhaustiveness the checker already proved, made a hard trap rather than a silent fallthrough). Each arm reaches its bound fields by `getelementptr` and `load`, and drops or retains them as the surrounding reference-count nodes direct. All of `unwrap` is one such switch (the LLVM tab is the emitter's own output at `-O0`, unoptimized so the function survives as its own definition; with optimization the backend inlines a leaf this small into its caller):

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/lower_unwrap.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/lower_core.txt}}
```

{{#endtab }}

{{#tab name="LLVM" }}

```llvm
{{#include ../examples/lower_llvm.txt}}
```

{{#endtab }}

{{#endtabs }}

`unwrap` borrows its argument, so neither arm releases the enclosing cell. In the `Som` arm, the field loaded into `%t5` must remain valid after the caller releases that cell. The call to `prism_rc_inc.word` retains the field if it points to a heap object, such as a large integer. The `Non` arm returns the immediate word `1`, which encodes zero and needs no retain.

Consider the general word convention. `Bind`/`Return` are A-normal form made literal: a `Bind` names a result as an SSA value, control runs straight down between calls, and `Return` yields the value word. A `Prim` on immediates unmasks the tag bit, applies the native `add`/`mul`/`icmp`, and re-tags, with an overflow check that falls back to the bignum runtime routine (see [integers](#integers)); the `I64`/`U64` lanes are raw `i64` machine ops with no tag. `If` is a `br`. A top-level function is a `define i64 @prismfn_<name>(i64, ...)`, a `Call` is a direct `call`, and an `App` of a closure goes through a generated `prismap_<arity>` trampoline (closures are below); a `Thunk` is a nullary closure and `Force` runs it. A tail call becomes a `musttail` self-loop or a destination-passing loop, the classification the [shared emitter](#the-shared-emitter) owns. Every `define` carries `nounwind`, because there is nothing to unwind: only values, cells, and calls.

A dozen node-to-instruction rules cover almost everything a program is made of:

| Core node          | LLVM                                                                                          |
| ------------------ | --------------------------------------------------------------------------------------------- |
| `Int n`            | the tagged immediate `2n + 1`                                                                 |
| `Ctor tag [f..]`   | `prism_alloc(arity)`, `store` tag at +8 and fields from +24; the cell pointer is the value    |
| a field read       | `inttoptr`, `getelementptr` to the offset, `load`                                             |
| `Case`             | `load` the tag at +8, then `switch`; the default calls `prism_match_error` then `unreachable` |
| `If`               | `br i1`                                                                                       |
| `Prim +` `-` `*`   | untag, native `add`/`sub`/`mul`, re-tag, with a `prism_rt_int_*` call on overflow             |
| `Prim ==` `<`      | `icmp` (a `prism_rt_int_cmp` call where a bignum is possible)                                 |
| `Bind` / `Return`  | an SSA name / the returned `i64` word                                                         |
| `Call f`           | a direct `call i64 @prismfn_f(...)`                                                           |
| `App` (a closure)  | a `call` to a generated `prismap_<arity>` trampoline (closures, below)                        |
| a self-tail `Call` | `musttail call`, which becomes a branch (below)                                               |
| `Force` a `Thunk`  | a `call` of a nullary closure                                                                 |
| `Dup` / `Drop`     | `@prism_rc_inc.word` / `@prism_rc_dec.word` unless the word is known to be immediate          |

**Function calls and tail recursion.** A `Call` is a direct call; the case worth watching is an accumulator loop. A self-tail call of equal arity is emitted `musttail`, which LLVM turns into a branch back to the function's own entry, so a loop written as recursion runs in constant stack with no call frame at all. The immediate arithmetic (untag, operate, re-tag, with the bignum runtime only on overflow) is elided here to keep the shape legible:

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/lower_sumto.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/lower_tail_core.txt}}
```

{{#endtab }}

{{#tab name="LLVM" }}

```llvm
{{#include ../examples/lower_tail_llvm.txt}}
```

{{#endtab }}

{{#tab name="ARM64" }}

```asm
{{#include ../examples/lower_tail_asm.txt}}
```

{{#endtab }}

{{#endtabs }}

The assembly is the payoff: there is no `bl _prism_sumto`. The recursive tail call is the `b Ltail` branch to the loop header, so a million-deep `sumto` never grows the C stack.

**Effects, handlers, and continuations.** By the time the backend runs no `Do` or `Handle` survives: [effect lowering](#effect-lowering) has discharged them. In the common case it fuses the handler into ordinary calls by threading each clause as an extra parameter, so a `perform` becomes a call on that parameter and a handler costs exactly a function call. The `State` handler lowers with `get`/`put` erased into calls on a threaded clause, the state carried as a plain argument, and no allocation:

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/eff_state.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/lower_eff_core.txt}}
```

{{#endtab }}

{{#tab name="Lowered" }}

```text
{{#include ../examples/lower_eff_lowered.txt}}
```

{{#endtab }}

{{#endtabs }}

A clause that captures a continuation for later use or resumes it more than once can require an explicit continuation. For such an operation a `Do` builds a counted `EOp` cell. Its `k` field holds the captured continuation, and resuming splices a clone of that frame slice back onto the running chain with `prism_kont_splice` in O(1) regardless of depth ([the interpreter](#the-interpreter) realizes the same chain). A fiber is thus not a backend construct at all: it is exactly this captured continuation, suspended at a `yield` and re-entered by its scheduler, so multishot handlers and cooperative concurrency are one mechanism.

**Polymorphism and type classes.** The general word convention lets a single function body serve different types. For example, `map` can take a list of integers or a list of strings without requiring a separate implementation for each element type. Type classes ride the same evidence mechanism as effects: a constraint becomes a **dictionary**, a record of the instance's methods, passed as an ordinary value argument, and a method call is a field load plus an indirect call on it. The `Specialize` pass (see [specialize](#pass-specialize)) then clones and inlines that dictionary away wherever the instance is known at the call site, so dictionary passing is the always-correct fallback and specialization is speed layered on top, never a prerequisite for compiling. One `i64`, one body, and dictionaries for whatever polymorphism survives.

**Closures.** A lambda is lifted to a top-level function that takes its free variables ahead of its parameters, and a closure _value_ is a heap cell holding just those captured variables, tagged by which lambda it is; no code pointer is stored in the cell. Application is defunctionalized: a `Call` to a statically known function is direct, but an `App` of an unknown closure calls a generated `prismap_<arity>` trampoline that recovers the environment from the cell and dispatches on its tag to the lifted body. Higher-order code is therefore ordinary tagged data and a switch, in keeping with the uniform representation:

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/lower_adder.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/lower_clo_core.txt}}
```

{{#endtab }}

{{#tab name="LLVM" }}

```llvm
{{#include ../examples/lower_clo_llvm.txt}}
```

{{#endtab }}

{{#endtabs }}

**In-place reuse (FBIP).** The reuse pass (see [reference counting and FBIP reuse](#reference-counting-and-fbip-reuse)) turns match-then-rebuild, the shape of every functional update, into in-place mutation when the matched value is uniquely owned. It emits a `reuse_token` on the dead scrutinee and a `reuse_alloc` for the new constructor: `prism_reuse_token` hands back the cell's shell when its refcount is 1 and null otherwise, and `prism_reuse_alloc` overwrites that shell or falls back to a fresh allocation. So a `bump` mapping over a uniquely-owned list rewrites each node's fields with `store`s and allocates nothing, while the identical source over a shared list transparently copies:

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/lower_reuse.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
{{#include ../examples/lower_reuse_core.txt}}
```

{{#endtab }}

{{#tab name="LLVM" }}

```llvm
{{#include ../examples/lower_reuse_llvm.txt}}
```

{{#endtab }}

{{#endtabs }}

This is the whole of Prism's "functional code, mutable performance": the emitter never decides to mutate, it always emits reuse, and the refcount decides at run time.

**Tail calls, and where the C stack still is not enough.** The `musttail` loop above fires for a self-tail call of equal arity, and a constructor- or accumulator-shaped tail call becomes the destination-passing loop of [the shared emitter](#the-shared-emitter). But a tail call through a closure trampoline or to an unknown function cannot be `musttail` under the borrow calling convention (argument ownership is the caller's to settle), so it returns normally and could in principle grow the C stack. That is exactly why the delimited continuations of [the interpreter](#the-interpreter) are realized natively as a heap chain of frame cells rather than left on the hardware stack: a resumption, a deep generator, or a fiber that suspends and resumes thousands of times rides that heap chain, spliced in O(1) by `prism_kont_splice`, so the one place the C stack would overflow is the one place Prism declines to use it. Self-recursion is a loop, open control is heap-reified, and nothing counts on unbounded C stack.

### 13.1 SIMD calls and packed buffers {#simd-lowering}

Consider a dot product over two pairs of doubles. Multiplication is lane-wise and the last addition is scalar.

```prism
{{#include ../../examples/fixtures/compiler/vec128_cross.pr}}
```

Run `prism dump llvm -O0 examples/fixtures/compiler/vec128_cross.pr` on x86-64 or AArch64. Look for these lines in the direct entry and its caller. The excerpt omits the intervening instructions.

```llvm
define i64 @prismwide_dot2(<2 x i64> %a0, <2 x i64> %a1) #0 {
  ; ...
  %0 = bitcast <2 x i64> %t5 to <2 x double>
  %1 = bitcast <2 x i64> %t8 to <2 x double>
  %2 = fmul <2 x double> %0, %1
  ; ...
}

; In the caller
%t28 = call i64 @prismwide_dot2(<2 x i64> %t23, <2 x i64> %t26)
```

The two arguments each carry 128 bits. The `bitcast` changes how the instruction interprets those bits without converting their numeric values. The scalar `Float` result still uses the ordinary word convention. A function returning a vector can instead return `<2 x i64>` directly. LLVM and MLIR use the same plan. Four-lane operations interpret those same bits as four floats or four integers. Floating-point minimum and maximum use ordered comparisons and select the second operand on a tie or an unordered comparison.

[Packed array operations](spec.md#packed-buffers) use the existing raw buffer. The library checks that both elements exist and, for an aligned operation, that the element index is even. The runtime checks the complete range before accessing either word. An eligible straight-line load reads both words while the buffer is live. A store passes both words directly, updating a unique buffer in place or copying a shared one first. This path needs no temporary scalar or vector cells. The general entry uses a counted vector cell with two raw words and no child pointers. Both paths preserve the exact lane bits, including signed zero.

## 14. The Runtime {#the-runtime}

The C runtime (memory and reference counting, strings, bignums, floats and the vendored libm, effects, sorting, arrays, byte buffers, typed buffers, continuations, and IO) is linked with the code each backend emits. It assumes an LP64 target (64-bit pointers and `long`) and uses `mimalloc` when available. The data representation below is shared by the backends and the runtime.

### 14.1 Value Representation {#value-representation}

The general calling convention represents a Prism value as one 64-bit word, tagged by its low bit, so that a single representation serves both scalars and pointers under polymorphism:

```text
{{#include ../examples/value-repr.txt}}
```

The compiler describes this contract with one `TypeLayout` query whose independent facets are local storage, function-boundary ABI, zero-word possibility, reference-count behavior, and, for a literal, whether it mints a cell per use or shares one interned into the program image. They are kept apart rather than collapsed into a single overloaded enum because they genuinely disagree: `Unit` and `Bool` are both immediate words but only `Unit` is zero, and an unboxed product can travel as several fields on a direct call and as one pointer through a closure. Unknown or non-executable layouts fail closed; nominal types require declaration evidence, preserved through module interfaces even when constructors are hidden, before they may be treated as non-null cells because mandatory newtype erasure can expose the wrapped representation.

A float does not fit the immediate scheme, so it is **boxed**: wrapped in a one-field cell holding the raw double bits, which are read back out (unboxed) at every float operation. Boxing makes a float field self-describing, so the collector frees it without interpreting its payload.

`Bool` is not a two-constructor data type at runtime: `false` and `true` are the integers `0` and `1`, run through the same tagging step as any `Int` (see [integers](#integers)), so the raw word is `(n << 1) | 1`, i.e. `1` for `false` and `3` for `true`. There is no heap cell, no constructor tag, and no branch to distinguish a `Bool` from any other immediate at the value level; a conditional on it is a native compare-and-branch on the raw word, and `dup`/`drop` skip it as they do any immediate.

### 14.2 Cell Layout {#cell-layout}

A heap cell is a three-word header followed by its fields.[^cell-bytes-guard]

| Offset | Field      | Meaning                                                           |
| ------ | ---------- | ----------------------------------------------------------------- |
| 0      | `refcount` | number of live references to this cell                            |
| 8      | `tag`      | constructor tag; reserved values mark String and bignum cells     |
| 16     | `arity`    | number of fields (or byte length for a String)                    |
| 24     | `fields`   | `arity` words, each a value or pointer (UTF-8 bytes for a String) |

Constructor tags follow declaration order (for `Option(a) = None | Some(a)`, `None` is 0 and `Some` is 1). Two tag values are reserved, marking cells whose payload is raw bytes or limbs rather than child values:

| Tag          | Cell                                      |
| ------------ | ----------------------------------------- |
| `0x53545200` | String (UTF-8 bytes)                      |
| `0x42494700` | bignum (limbs; see [integers](#integers)) |

The collector and the reuse pass (see [reference counting and FBIP reuse](#reference-counting-and-fbip-reuse)) read the tag to avoid recursing into them.

[^cell-bytes-guard]: Every cell allocation routes its size through one overflow-checked chokepoint, `prism_cell_bytes`, which rejects a negative field count and aborts (via `__builtin_add_overflow`/`__builtin_mul_overflow`) if the header-plus-payload word count, or its conversion to bytes, would overflow `size_t`, so a corrupt or oversized arity can never produce an undersized allocation.

### 14.3 Reference Counting {#reference-counting}

LLVM inlines the word checks in `prism_rc_inc.word` and `prism_rc_dec.word`. An immediate or unit needs no reference count. An ordinary cell can be retained or released in place if it stays live. Marked cells and final releases go through the runtime. Setting `PRISM_RC_STATS` routes count operations through the runtime for measurement.

Decrement to zero frees the cell, but freeing is _iterative_, not recursive: the dead cell's now-zero refcount word is reused as a link field in an intrusive worklist of cells pending free, so a structure of any depth is reclaimed in constant auxiliary space without growing the C stack.[^rc-hour] A string or bignum tag short-circuits the child traversal.

[^rc-hour]: Unlike a collector, which comes for your values at an hour of its own choosing, reference counting frees each one at a moment fixed in advance and knowable from the source. Whether it is more restful to know exactly when everything you have allocated will die is not addressed here.

### 14.4 In-Place Reuse {#in-place-reuse}

The reuse pass of [reference counting and FBIP reuse](#reference-counting-and-fbip-reuse) emits two runtime calls. `prism_reuse_token(v)` inspects a cell about to be dropped: if it is uniquely owned (refcount 1), it drops the cell's children and returns the shell as a token, leaving the live-cell count untouched; otherwise it decrements and returns null. `prism_reuse_alloc(token, n)` overwrites the token's header for the new constructor when the token is non-null, and falls back to a fresh allocation when it is null. A uniquely owned spine is therefore mutated in place, and a shared one transparently copies.

### 14.5 Arena Substrate {#arena-substrate}

The region allocator is on the canonical runtime manifest and rides with the memory core, so it links into every native program; CI also compiles and runs its standalone self-test. It is a block-chained bump allocator with create, aligned allocate, reset, destroy, and usage operations, and it knows nothing about Prism cells, reference counts, or handlers. The runtime keeps a stack of open regions: `arena_enter` pushes one, `arena_exit` pops and reclaims it, and `prism_bump(n)` carves a cell from the innermost open region (falling back to `prism_alloc(n)` when the stack is empty), so the `alloc`/`InitAt` lowering allocates from a region exactly where the [arena-allocation](#arena-allocation) pass reified it.

A region cell carries an arena-owned marker in its reference-count word, kept out of the tag word so match dispatch, which compares tag words directly, never sees it. `prism_rc_inc`, `prism_rc_dec`, the child-scan decrement, and the reuse-token path all treat a marked cell inertly, so `dup`/`drop` are no-ops inside a region, the region stays the cell's sole owner, and no `rc == 1` uniqueness fast path ever mistakes a shared region cell for unique. Each region cell is also threaded onto an intrusive per-region list. At `arena_exit` the runtime deep-promotes every arena-owned cell reachable from the activation's result into ordinary reference-counted cells (so a value may outlive its region for the cost of a copy, never a use-after-free), walks that list to release the reference-counted children the region's cells own, and returns the whole block chain in one pass. The promotion walk forwards as it copies: a copied region cell records its copy's address in the tag word it is about to abandon, so a cell reached along several paths is copied once and the one copy shared. Sharing inside the region therefore survives promotion instead of being expanded into a tree, which is the difference between linear and exponential cost when the escaping value is a diamond. The walk is iterative over an explicit worklist, like the child-scan decrement, so depth costs no C stack.

### 14.6 Integers {#integers}

A small integer is an immediate, `(n << 1) | 1`. An operation whose fixed-width result would overflow promotes to a **bignum**: a cell tagged `0x42494700` storing the value in sign-magnitude form (sign and magnitude kept separate).[^bignum-limbs] Each surface arithmetic operation takes a fast path on two immediates with a checked-overflow primitive and falls back to magnitude routines (add, subtract, multiply, and a shift-subtract long division) that renormalize the result, demoting back to an immediate when it again fits. The surface `Int` is this unbounded integer. The `I64` and `U64` lanes are raw machine words and wrap rather than promote.

[^bignum-limbs]: Its header word is a signed limb count whose sign is the value's sign; the magnitude follows as that many little-endian `u64` limbs (base-2^64 digits) with no leading zero limb. Zero is a count of zero with no limbs.

### 14.7 Strings {#strings}

A string is a cell tagged `0x53545200` whose field words hold its UTF-8 bytes inline, length-prefixed by the arity word and NUL-terminated for C interop. A string the program builds at run time is a counted cell, so the leak counter (see [instrumentation](#instrumentation)) accounts for it like any other allocation. A source literal is not: each distinct spelling is emitted once into the image as a static cell that every mention shares, marked in its count word so retain and release leave it alone and no uniqueness fast path ever mistakes it for unique. A literal inside a loop therefore allocates nothing, and static cells stay outside the live-cell balance by construction. Two indexing families coexist: `char_at`, `substring`, and `str_len` work in Unicode codepoints, walking the UTF-8 encoding (and so are `O(n)`), while `byte_at` and `byte_len` give `O(1)` raw-byte access for a scanner or hash. Source lint `L0109` reports a recursive scanner that calls `char_at` or `substring` at a computed position, since repeatedly walking from the start makes the scan quadratic; byte indexing is the constant-time replacement when raw UTF-8 is the intended input.

Slicing does not copy. `str_slice` returns a window: a small cell tagged `0x53565700` holding a counted reference to the parent string and a byte offset and length into it, so a slice of three megabytes costs what a slice of three bytes costs and the parent stays alive exactly as long as some window still reads through it. A window is an ordinary counted cell, so the collector, promotion, and reuse paths need no special case for it, and windows never chain: slicing a window re-aims at the same parent rather than stacking a second indirection. Two properties follow from the representation and are enforced where the window is built. A window is taken only when both endpoints sit on a codepoint boundary, which is an O(1) test on the two bytes; a span that would split a character falls back to copying, which repairs the split exactly as a byte-level slice always did. So every window is itself well-formed UTF-8 and the codepoint family works through one unchanged. The bytes are not NUL-terminated, since they sit in the middle of someone else's payload, so the conversion to a C string is the one place that materializes a copy.

### 14.8 Instrumentation {#instrumentation}

Five environment-gated counters report to stderr at exit, leaving program stdout untouched. `PRISM_CHECK_LEAKS` reports the live-cell balance, which a clean run drives to zero. `PRISM_ALLOC_STATS` reports total cell allocations on one line and the bytes those cells cost on a second; cells alone cannot see a payload that stopped being copied, because a string holds its bytes inline and a copy and a window onto someone else's bytes are both exactly one cell. `PRISM_REUSE_STATS` reports how many cells the reuse pass rewrote in place. `PRISM_EFFOP_STATS` reports how many `EOp` cells were allocated, which the performance gate asserts is zero on the fusion corpus. `PRISM_DRIVE_STATS` reports native effect-driver activity.

### 14.9 Growable Arrays {#growable-arrays}

The growable `Array(a)` (see [the standard prelude](./spec.md#the-standard-prelude)) is an ordinary cell, `{ rc, tag 0, arity cap+1, len, elem0 .. }`, with the length word stored odd-tagged (low bit set, so the collector skips it as an immediate per [value representation](#value-representation)) and unused slots held at zero. Because it is a normal cell, reference counting recurses into its live elements with no special case. Every array operation borrows its array argument. `array_get` returns a counted element; `array_set`, `array_push`, and `array_pop` write in place when the array is uniquely owned (refcount 1) and copy otherwise, so functional array code runs as mutation exactly when ownership permits. `array_push` doubles the capacity when full, making appends amortized O(1). The prelude's `HashMap` is a separate-chaining hash table layered on this array, with an FNV-1a hash written in Prism (so iteration order is a deterministic function of the inserts); it is library code, not a runtime primitive. The byte buffer behind `Bytes` and the string builder follow the same rule.

Ownership is a property of the whole program, not of the loop that does the updating. An accumulator threaded through a queue of pending continuations is not uniquely owned where it is updated, so the in-place path does not fire and each step copies what has accumulated so far: an accumulation that is linear when its enclosing code fuses is quadratic one effect row away, and the two read identically in the source. Representation selection is a cost decision and never changes what a program computes (see [effect lowering](#effect-lowering)), so no oracle that compares outputs can see the difference and only an allocation counter can. The [performance gate](#lint-telemetry-and-parity) therefore pins the allocation slope of the readers that would otherwise regress in silence, measured in cell bytes rather than cells because a copy and an alias cost the same single cell.

### 14.10 Primitive Sort {#primitive-sort}

`sort` is a runtime primitive (`prism_sort_prim`) that borrows a list and returns it sorted, dispatched on a key kind. Arbitrary-precision `Int` keys use a bignum-aware stable bottom-up merge sort, ping-ponging between two buffers; fixed-width keys use a radix sort over a derived key. When the input spine is uniquely owned, the sorted heads are written back into the existing cells with no allocation; a shared spine is copied with its elements shared. The `Cons` and `Nil` tags are read off the input spine, so no list layout is baked into the runtime.

### 14.11 Input, Output, and Randomness {#input-output-and-randomness}

The runtime provides the impure primitives. World reads live behind raw `prim_*` calls: console input (`prim_read_int`, `prim_read_line`), text and byte file reads plus existence checks (`prim_read_file`, `prim_read_bytes`, `prim_file_exists`), seeded randomness and fresh entropy (`prim_rand`, `prim_entropy`), process data (`prim_getenv`, `prim_args_count`, `prim_arg`), and the real wall and monotonic clocks (`prim_wall_now`, `prim_mono_now`). Surface wrappers perform the matching `Console`, `FileSystem`, `Random`, `Entropy`, `Env`, or `Clock` operation. The default `run_io` handler discharges the first five families into real-world calls; `Time.run_clock_real` does the same for the two physical clock reads while keeping logical `now` and `sleep` virtual.

Console output has an interceptable `Output` seam: `print` and `println` route through it when replay or a replaying incremental driver must suppress an already-observed prefix, and the ordinary `run_io` path fuses those operations back to direct primitives. File writes (`write_file`, `write_bytes`, `append_file`, `remove_file`), `system`, and stderr output remain direct `IO` builtins. Randomness is a SplitMix64 generator: `prim_rand` advances it and `srand` seeds it, so a seeded run is deterministic and reproducible; `prim_entropy` is deliberately fresh and excluded from `replayable`. The parity corpus runs every clean, on-platform program it can compare at a process boundary; interactive and off-platform filesystem/environment cases are excluded by the exact, test-pinned `CORPUS_SKIPS` inventory rather than by a blanket ban on world-facing code.

### 14.12 Elementary Functions {#elementary-functions-runtime}

Floating-point transcendentals are owned rather than borrowed from the platform, because the [determinism contract](#content-addressed-core) does not survive a math library that rounds the last bit differently on two systems. `sin(large)`, `pow(edge, edge)`, or argument reduction near a multiple of `pi/2` can differ by one ULP between glibc, macOS, BSD libm, and compiler-emitted libcalls. That is enough to break the parity oracle: a content-addressed compiler cannot say "same source, same core, same backend contract" if the final bit is delegated to whichever C library happened to be installed. Prism therefore treats elementary functions like the runtime ABI, not like an ambient host service.

The implementation is a vendored double-precision subset of musl's `libm`. musl is a pragmatic fit here: the code is small, permissively licensed, already split into plain C translation units, and has no dependency on a platform `-lm` once the handful of internal support routines are carried with it. Prism keeps the fork intentionally shallow. The public musl symbols are renamed under `prism_v_*` so they cannot collide with the host libm; a thin wrapper exposes the stable `prism_m_*` wrapper surface that the compiler and interpreter call. Local patches are limited to portability glue such as replacing musl-only headers/macros and supplying the hardware IEEE `sqrt` helper for the vendored routines.

Every elementary function routes through that wrapper surface: the unary `sin`, `cos`, `tan`, their inverses and hyperbolics, `exp`/`exp2`/`expm1`, `log`/`log2`/`log10`/`log1p`, and `cbrt`, and the binary `pow`, `atan2`, `hypot`, and `fmod`. The boxed-float shims described under [value representation](#value-representation) unbox their arguments, call the wrapper, and rebox. The native backend emits calls to the same `prism_m_*` symbols, the vendored sources compile into one embedded archive, and the driver materializes and links that archive into generated programs. The host interpreter reaches the same wrappers by FFI because the compiler binary links the same runtime. The result is bit-identical native/interpreter behavior by construction rather than by a rounding coincidence, which is exactly what the parity oracle over float programs checks.

The whole library is compiled `-ffp-contract=off` (in both the embedded archive and generated-program link step), so no platform fuses `a*b+c` into an FMA and diverges the last bit of either ordinary arithmetic or a function's internals. The contract this buys is determinism, not correctly-rounded results: the vendored routines are as accurate as the upstream musl `libm` and no more, but they are the _same_ everywhere. The one current boundary is the browser-only wasm interpreter, which has no C link step and falls back to the Rust `libm` crate; that path is documented as a wasm resident compromise rather than a native-backend parity claim.

## 15. Verification {#verification}

Compiler CI combines differential testing, sanitizer passes, structural checks, and a mechanized Core model. The parity harness uses the interpreter as its reference: it runs every clean, on-platform program in the examples and run corpus on the interpreter and each native backend, asserts identical process-visible behavior, and, with `PRISM_CHECK_LEAKS` set, zero leaked cells. The exact interactive and off-platform exclusions are named by `CORPUS_SKIPS`, and a guard fails if that list or the runnable corpus drifts silently.

What the parity harness and the tier-parity check actually diff is not raw stdout but a single typed artifact, the canonical observation trace (`ObservationTrace`). A trace is an ordered sequence of `Observation` values, one entry per externally visible event a run produces: `Stdout`/`Stderr` chunks, `Capability` events (each a `CapEvent` recording a canonical operation label, its arguments, and its result, covering environment, console, filesystem, clock, and random reads), `FileCommit` records naming a written path by content digest, the terminal `Exit` code or `Return` value, and, when execution goes wrong, a `Fault`. The whole sequence folds to one `sha256` digest (`ObservationTrace::new`, `observation_digest`) that names the run's complete behavior, so two runs "agreeing" means their traces are equal, not that someone diffed stdout by hand. The interpreter and replay build this trace directly from the observations the evaluator records as it runs; a native binary, which exposes only a process boundary, is captured through `ObservationTrace::from_process`, which folds its stdout, stderr, and exit code into the same event vocabulary, and `process_projection` derives that same projection from a full trace so an interpreter run can be compared against a native one on equal terms. This is the one artifact both the parity harness (interpreter versus each native backend) and the native comparison across optimization levels and erasure settings diff to decide pass or fail, and it is the same trace a run-lineage sidecar hashes to prove a replay reproduced its recording exactly: one comparison, one type, reused across the oracle, the backends, lowered Core, and replay, rather than an ad-hoc convention re-implemented at each site.

The lowered-Core oracle compares observation traces at O0, O1 and O2 across the runnable corpus and generated programs. The native oracle compares distinct lowered programs, including builds with local erasure disabled. It checks process output, termination and leak freedom. Interpreter comparisons independently pin the source semantics.

The trace records what a compiled program _does_, not what it _is_: it is a runtime-behavior artifact, orthogonal to the compile-time content hashes of `dump core-hash` and the stdlib Merkle root, which name a piece of core by its syntax rather than its execution. The two meet only through the oracle's guarantee[^trace-hash-distinct]: a content hash identifies a definition whose behavior the interpreter has pinned, and an observation trace is how "pinned behavior" is checked, across handler representations and backends, rather than assumed.

[^trace-hash-distinct]: Conflating them would be a category error: a core hash could in principle be reused as a memoization key for a trace, but the trace itself, standard output, capability events, file commits, exit status, and the returned value, has no compile-time analogue and is computed only by running the program.

The performance gate asserts that the optimizations actually fire, so a regression that leaves output unchanged is still caught. With `PRISM_EFFOP_STATS` set, the fused stream and multi-handler programs must allocate zero `EOp` cells. A stored-callback regression checks that an unrelated stream still lowers to direct calls. An asymptotic check runs the constant-space programs at n=1000 and n=10000 and fails if allocation grows with n, and a set of constant-stack checks run a pure tail recursion, a `var` loop, the internal control effects, and a parameter-passing `State` loop at a million iterations each under a 2 MB stack (`ulimit -s`), so a lost `musttail` or an unbounded chain of native calls overflows the stack and fails the test. With `PRISM_REUSE_STATS` set, it requires in-place reuse to fire on the reuse corpus, confirming the reuse pass of [reference counting and FBIP reuse](#reference-counting-and-fbip-reuse) rewrites drops into in-place updates. A coverage gate (`optimization_coverage`) recomputes the lowering strategy each corpus program takes, by the same decision the compiler makes, and fails if either strategy (`state-fusion`, `pure`) is left with no live witness, so silently losing a whole optimization is caught even when output and counters are unchanged.

Incremental compilation has its own oracle family: fresh, warm, edit-built, sequential, and parallel builds must converge on binary bytes, observations, query bindings, object identities, and normalized LLVM. Store fault tests interrupt every publication stage and prove that partial objects and dangling query entries are unreadable, retries converge, and immutable content survives concurrent writers.

A layout test pins the cell ABI: it reads the runtime source at compile time, parses the `#define`s for the tag offset, the header size, and the reserved string and bignum tags, and asserts each equals the constant the code generator emits against, so the runtime and the backends cannot drift apart without failing the build.

A static bar is enforced across the tree. It carries no `todo!`, `unimplemented!`, `FIXME`, or `allow(dead_code)` markers (a CI grep rejects them), and every `unsafe` block lives behind an audited local allow with a safety comment. `cargo clippy` runs clean with the `pedantic`, `nursery`, and `cargo` groups as warnings under `-D warnings`, and the C runtime compiles under `-Werror` with a broad warning set plus `clang-tidy`. Continuous integration (`.github/workflows/ci.yml`) runs on pull requests, pushes to `main`, and manual dispatch: formatting, the two lint passes, the full test suite (the parity and performance gates included), a re-run of the native parity corpus with the C runtime built under AddressSanitizer and UndefinedBehaviorSanitizer, the formatter checking its own corpus (`prism fmt --check`), a `PRISM_CORE_LINT` compile of every example, the WebAssembly playground (lint and type-check), the MLIR backend's parity test, and the default Lean targets under both `lake build --wfail` and `lake lint`.

### 15.1 The Lean Model {#the-lean-model}

Beyond the differential gates, the core calculus is mechanized in Lean 4. The formal model defines the syntax and a substitution-based small-step relation `Step` with its determinism theorem (`Step.deterministic`). A companion CEK model defines the abstract machine the compiler actually runs (see [the interpreter](#the-interpreter)): an environment machine with a continuation stack, `Rv` runtime values carrying closures and thunks, curried application, and the deep, mask-aware handler capture that makes `resume` multishot. The machine is a total, executable `step` function, so it is deterministic by construction and runnable.

The model's central theorem connects the two. A big-step natural semantics specifies what a program evaluates to, and `bigstep_runs` proves the machine implements it (a forward simulation under any continuation stack), so the abstract machine is a faithful realization of the specification rather than an independent artifact. The metatheory adds the supporting metatheory: a unique-normal-form corollary, substitution lemmas, and a progress trichotomy (every computation is a value, takes a step, or is an explicit `Stuck` error, with `stuckNoStep` confirming the classification is a genuine partition). The dynamics proofs cover the effect machinery, proving the machine reaches a handler exactly when one is in scope (`effect_progress`) and is stuck on an unhandled operation otherwise (`effect_unhandled`). These compose into the effect-safety property behind [concurrency](#concurrency): a computation performing an operation the frames a handler crosses do not name (`Tunnels`, the `args`/`bind`/non-matching-`handle`/`mask` frames a scheduler contributes) still reaches an outer handler (`effect_tunnels`), so a covered `doOp` steps while an uncovered one is provably stuck (`effect_tunnels_progress`). That is the machine-level image of the ambient-row discipline: a forked fiber's capability tunnels through the non-handling scheduler to the handler the caller's row demanded and cannot escape it. The surface typing side, that ambient-row inference forces every operation a fiber performs into the caller's row so a covering handler must exist, is not itself mechanized; the two meet at the handler-in-scope predicate, inference guaranteeing the stack covers the row and these theorems guaranteeing a covered stack is effect-safe. Every theorem is `sorry`-free; the proofs declare no axioms of their own and reduce to Lean 4's three standard ones, the entire trusted base sitting above the kernel at the top of the verification chain.

| Axiom              | What it is                                                                                                                  | What the model uses it for                                                                                                                                                                                                                     |
| ------------------ | --------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `propext`          | Propositional extensionality: `(a ↔ b) → a = b`.                                                                            | Rewriting a proposition for a provably equivalent one, so `Prop`-level equalities behave like any other equation in the metatheory.                                                                                                            |
| `Quot.sound`       | Quotient soundness: `r a b → Quot.mk r a = Quot.mk r b`.                                                                    | The computational core of quotient types, and in Lean 4 of the kernel's `funext` and the `Acc`/well-founded recursion the executable `step` and its termination proofs rely on.                                                                |
| `Classical.choice` | The axiom of choice: extracts an element from a nonempty type, underwriting excluded middle and non-constructive existence. | Only where the model evaluates IEEE floats, whose arithmetic and the shortest-round-trip `fmt_g` port ([the differential oracle](#the-model-as-a-differential-oracle)) Lean defines non-constructively; the rest of the model is constructive. |

Determinism, progress, and effect-safety therefore rest on `propext` and `Quot.sound` alone, with `Classical.choice` confined to the float-formatting path.

The trusted stack is therefore explicit: the Lean 4 kernel; the hand-written Core JSON decoder; and the correspondence between the compiler's serialized Core and the model's syntax. `Classical.choice` enters only through float evaluation; the remaining axioms are `propext` and `Quot.sound` as reported above.

A separate `Tc` model is a typechecker proof scaffold and sits in the default `lake build --wfail` target. Its concrete layer is `sorry`-free: it proves canonical row normalization as a sorted multiset, soundness of kind checking, and preservation plus idempotence of substitution under their stated hypotheses. It does **not** yet prove the Rust typechecker sound. Unification, expression inference, and the Rust-certificate boundary remain throwing stubs or explicit `.assumed` predicates, so their current soundness theorems are vacuous or hold by construction; replacing a stub or refining a placeholder deliberately resurfaces the corresponding proof obligation.

### 15.2 The Model as a Differential Oracle {#the-model-as-a-differential-oracle}

The Lean model is the top of a verification chain rather than a co-equal third oracle beside the interpreter and native backends. The machine carries [its proven guarantees](#the-lean-model), determinism and soundness against the big-step semantics, and is checked to agree with the interpreter on the compiler's own core; the interpreter is in turn the differential oracle the native LLVM and MLIR backends are held byte-identical to (the [parity harness](#verification) above). A property proved once at the top, that the machine computes the specified value and no other, therefore propagates down the chain to every native binary the gate accepts. Concretely, `prism dump core-json <file>` serializes the elaborated core to a JSON tree, which the formal decoder reconstructs as Lean syntax, and the `oracle` executable runs the verified machine on it and prints the result, rendering floats through a port of the runtime's `fmt_g` shortest-round-trip formatter so output is byte-identical. Because Lean cannot call the C and Rust `printf` machinery the other two backends use, that formatter is reimplemented from the raw IEEE-754 bits in exact arbitrary-precision integer arithmetic, choosing the fewest significant digits (one to seventeen) that round-trip back to the same double; the round-trip check is the one place the otherwise constructive model uses `Classical.choice`. The differential runner pipes each fixture through `prism dump core-json | oracle` and compares it against `prism run`, so the verified model is checked against the interpreter on the compiler's actual core, not a hand-transcription. The curated agreements are also recorded as kernel-checked `rfl` theorems. The grammar in [the specification](spec.md) is itself single-sourced from the formal grammar.

This hash-equals-behavior guarantee is what makes [content-addressed core](#content-addressed-core) sound, and the compiler already computes those hashes (`prism dump core-hash`, folded into a stdlib Merkle root): a content hash names a piece of core whose meaning is pinned by the oracle, so identifying definitions by hash inherits the parity guarantee for free rather than asserting that two equal hashes mean equal behavior.

The gate turns this same discipline back on itself. Because a native binary's output and its cell-leak result are a pure function of the source and the toolchain that built it, a passing parity verdict is content-addressable: with `PRISM_GATE_CACHE` set (off by default locally, opt-in), the parity harness records each verified case under a key hashing the program source together with a fingerprint of the whole toolchain, the C compiler in use and its version, the backend-opt level, and the extra linker flags. The compiler half of that fingerprint is chosen by `PRISM_GATE_FINGERPRINT`: by default the test executable's own bytes (so any change to the front end, code generator, or the embedded C runtime rebuilds it and moves the key), or in `source` mode a reproducible hash of the compiler source, runtime, standard library, and manifests, which two checkouts of the same commit compute identically. A re-run whose key already carries a green marker skips the build and run entirely, its verdict inherited from the earlier verification exactly as a definition inherits the oracle's guarantee through its hash. The key includes everything that can move the result and only passes are recorded, so a stale verdict can never be served after a toolchain change and a failing case is always re-run; the cache narrows re-verification to the programs whose behavior could actually have changed.

The reproducible fingerprint is what lets continuous integration cache safely across runners: the Test and MLIR jobs run in `source` mode and persist `target/gate-cache` between runs, so a pull request that touches only one example re-verifies that program while the rest of the corpus is skipped, and a pull request that touches the compiler moves the source hash and re-runs everything. The restored cache needs no trusted key of its own, a stale marker simply fails to match. The hardening re-runs are unaffected: the AddressSanitizer/UBSan and `-DPRISM_RT_DEBUG` passes set distinct linker flags, so their verdicts carry distinct keys and are never served from a plain-build marker. Safe memoization of the correctness gate is a direct consequence of the same behavior-equivalence and content-addressing contract.

### 15.3 Function Contracts {#function-contracts}

The two gates above verify the compiler. A separate machinery verifies a _program_: [function contracts](spec.md#function-contracts) let a definition declare `requires`/`ensures`, and Prism owns the logical question and its identity while an external solver merely searches for a counterexample to bytes Prism has already fixed. A small first-order logical IR (`LogicSort`, `LogicExpr`, `Contract`, and `Obligation`) is the only thing a solver sees; an independent well-formedness verifier proves every term well-sorted, a portable SMT-LIB encoder emits one standalone `check-sat` script per obligation, and an alpha-normalizer and structural digest make two obligations that differ only by binder numbering or an unused declaration hash identically. Because a solver never sees Core, an obligation's bytes are a pure function of its logical term, independent of the content hash.

The logical checker runs on the resolved program before contracts are erased at the Core boundary. It resolves each logical name in its own scope, elaborates the supported `Bool`/`Int` fragment into `LogicExpr`, inlines calls to `logic fn` declarations (so a checked contract is a pure proposition with no uninterpreted applications), and proves the result well-sorted; a malformed contract is an ordinary source error (`E8000`-`E8005`) pointing at the smallest offending subexpression. Verification-condition generation elaborates a contracted function's body into one logical term, turning an `if` into an `ite` so branch conditions ride inside the term rather than splitting into path obligations, and emits one obligation per `ensures` clause by substituting that term for the result binder; a body outside the scalar fragment is reported pending rather than rejected. `prism dump smt` prints those obligations; because they are generated from the pre-optimizer surface, their bytes are invariant across optimizer configuration, backend, and handler representation.

Discharge is out of process: `prism verify FILE` runs each obligation's script through an external solver and normalizes the answer, so an `unsat` is a discharged obligation, a `sat` is a counterexample, and a crash or unparseable output is an infrastructure failure, never a logical verdict. A function is verified only when every one of its obligations returns `unsat`, and a missing solver never yields an all-clear. The report is honest that an `unsat` is a solver-oracle receipt, not an independently checked proof. Contracts are compile-time proof data and never pollute runtime identity: a verification interface carries the logical exports and contract summaries under a digest that is a pure function of the logical content and independent of the Core hash. A contract-only edit moves that digest and only its verification dependents, never executable Core or native objects; a body-only edit moves Core and leaves the verification interface unchanged. Ordinary `check`, `build`, and `run` never invoke a solver.

### 15.4 Totality {#totality-checking}

A [totality claim](spec.md#totality) is checked by a separate verify-time analysis that never gates ordinary compilation; like a contract, the `total` claim is erased before Core regardless of the outcome. The checker consumes the resolved program, builds the call graph, and runs an iterative Tarjan pass to order functions callee-first. A `total fn` is _checked-trivial_ when its call-SCC is acyclic, its body stays in a total fragment (no effect performed, handler installed, higher-order or indirect call, mutation, typed hole, partial division, or pipeline), and every directly called top-level function is itself certified total: a constructor and a total scalar primitive count, but a plain uncertified helper does not, so one unproved leaf cannot certify a whole call graph. A single self-recursive function is _checked-structural_ when, for one matched parameter, every recursive call passes a variable bound as a strict constructor subterm of that parameter, tracked per match arm from resolved pattern binders rather than spelling. `assume total fn` is a _trusted_ source assumption, accepted without a proof and kept visibly distinct. Everything else, mutual recursion, an effect, a higher-order call, is _pending_ with a precise reason; the checker never reports "non-total", because a restriction means it could not establish the claim, not that the function diverges. `prism dump totality` prints the honest per-function badge, and a totality proof and a contract's partial-correctness proof stay separate evidence that compose into total correctness only when both close.

### 15.5 The Assurance Matrix {#assurance-matrix}

Prism's guarantees come from several mechanisms that are real but not interchangeable. This matrix names each one precisely: what it establishes, when it runs, what it trusts, and what it does not establish. No claim in this book exceeds its row.

| Mechanism                                                                        | When it runs                                 | What it establishes                                                                                         | Trusted computing base                                                                   | What it does not establish                                                                                          |
| -------------------------------------------------------------------------------- | -------------------------------------------- | ----------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------- |
| Rust phase types and typed-Core phase markers                                    | at compile time of the compiler itself       | illegal phase transitions and sugar-after-desugar are unrepresentable in the compiler's own types           | the Rust compiler; see [bootstrapping and self-hosting](#bootstrapping-and-self-hosting) | semantic correctness of any individual rewrite                                                                      |
| Independent typed-Core verifier                                                  | after construction and at pass boundaries    | scope, type, effect, handler, and reuse witnesses hold on the tree actually produced                        | the verifier itself, smaller than the passes                                             | that the tree means the same as the source; that is the oracles' job                                                |
| Runtime lints and structural checks (`fbip::balanced`, Core Lint, wire decoders) | per run / per corpus entry, some debug-gated | refcount balance, well-formed Core, total decode on hostile bytes for the exercised inputs                  | the check implementations                                                                | properties of inputs never exercised; debug-gated checks establish nothing in release                               |
| Differential oracles (interpreter parity, tier parity, backend agreement)        | the full corpus on every gate                | byte-identical observable behavior across tiers, optimization levels, and backends for every corpus program | the interpreter as reference; corpus determinism                                         | programs outside the corpus; agreement is shared-frontend diversity, not independent double compilation             |
| The Lean model and its differential scripts                                      | on the model corpus                          | the model and the implementation agree on the exercised fixtures; model-level metatheory as proved in Lean  | Lean 4 kernel correctness + the model's faithfulness                                     | a universal proof that the Rust interpreter implements the Lean semantics; the typechecker model remains a scaffold |
| SMT discharge (`prism verify`)                                                   | on demand per contract                       | the solver found the negated obligation unsatisfiable under the encoding                                    | the SMT solver, the VC encoding                                                          | a proof-producing certificate; an `unsat` answer is solver testimony, not a checkable proof object                  |
| Content hashes, roots, receipts, attestations                                    | on every build and release                   | the artifact is bit-for-bit the one hashed; a moved hash means a semantic input moved                       | the hasher, collision resistance                                                         | behavioral equivalence of two different programs; equal behavior does not imply equal hashes either                 |
| The gate cache                                                                   | on cached gate runs                          | a skipped program is byte-identical (by source and toolchain fingerprint) to one that passed cold           | the fingerprint scheme, deliberately excluding Prism's own core-hash                     | anything about changed programs; its trust is kept independent of the content hasher it audits, by construction     |

Two boundaries deserve emphasis. First, the gate cache never keys on Prism's own content hashes, so a bug in the hasher cannot make the gate skip a divergent program; the gate's trust is independent of the compiler it checks. Second, LLVM and MLIR share one frontend and one semantic emitter, so their agreement is valuable drift detection between two renderings, not two independent compilers agreeing.

## 16. Optimization {#optimization}

The mid-level Core-to-Core tier is a composable pass framework in the spirit of GHC's `[CoreToDo]` pipeline. One shared traversal (`Rewrite`/`Visit`) replaces the hand-rolled Core walkers, so newtype erasure, dictionary and higher-order specialization, free-variable collection, call collection, and substitution all ride a single visitor. The canonical hasher from [architecture](#architecture) and the tail-recursion classifier from [reference counting and FBIP reuse](#reference-counting-and-fbip-reuse) remain bespoke because byte order and tail context are semantic, but both use explicit event worklists. Typed and raw read-only descents use explicit heap worklists with canonical enter/leave scope frames and logical-depth accounting; raw structural rewrites use the same discipline with postorder reconstruction frames. Context-neutral typed rewrites can likewise reconstruct terms from their type, signature, instantiation, forwarding, binder, and pattern hooks; witness substitution and whole-function effect-row discharge use that route. Type-witness internals and control-sensitive typed policies still use the recursive rewrite path behind the finite Core stack boundary. Free-variable collection is a scope policy on the raw visitor, while latent-effect, handler-shape, allocation-grade, linearity, and reuse-token analyses use dedicated postorder reduction stacks. Typed effect queries collect operation names through the shared visitor and borrowed thunk bodies through a lifetime-aware heap worklist. Each pass is a `CorePass` keyed by a `PassStage`, and the whole pipeline runs from one ordered, level-keyed list through a single `opt::run` entry.

The pipeline spans two stages around effect lowering, so passes are not freely reorderable across it. **Pre-lowering** passes run in the front end on the elaborated core (see [the core calculus](#the-core-calculus)); **late** passes run on the verified typed lowered Core, after [effect lowering](#effect-lowering) has fixed the fusion strategy. The split is important for performance. The simplifier runs in the late stage on purpose: run before effect lowering it rewrote the Core shapes the var/State fusion analysis depends on and degraded that fusion (a regression bisected to copy-propagation), so it runs after lowering, where it cannot defeat the fusion.

The pipeline currently implements eight passes, given below in pipeline order; each pass subsection's heading is the name `--passes` uses, and the shared fact environment they draw on follows them ([the optimizer fact domain](#optimizer-fact-domain)). Three controls switch a pass on and off ([controlling the pipeline](#explicit-pass-lists)): the `-O` level enables passes in groups ([optimization levels](#optimization-levels)), a `--no-<pass>` flag subtracts a single pass from that pipeline, and `--passes` replaces the level with an exact ordered list. Each example shows the same fragment before and after the pass, with the others held off so the rewrite is the only change.

### 16.1 Fuse {#pass-fuse}

- **Stage:** pre-lowering
- **Levels:** `-O2`
- **Disable:** `--no-fuse`

Whole-program pull-sequence fusion recognizes a producer/transformer pipeline consumed by a recursive fold, symbolically drives one production step into the consumer, and residualizes one top-level join loop. Intermediate `Step` constructors and tail closures then cancel before allocation. Recognition is structural rather than tied to combinator names; effectful, captured-local, over-budget, or unfamiliar shapes are left unchanged. The pass commits only a complete rewrite, so forcing it with `--fuse` below `-O2` or disabling it with `--no-fuse` is held observationally invisible by the optimization and parity oracles.

### 16.2 EraseNewtypes {#pass-erase-newtypes}

- **Stage:** pre-lowering
- **Levels:** every level (including `-O0`)
- **Disable:** `--no-erase-newtypes` (honored, but both backends rely on it)

A `newtype` is a distinct type at compile time but identical to its single field at runtime, so this pass deletes the wrapper: each constructor application becomes its argument and each projection becomes the identity. Both backends assume it has happened, which is why it is the one pass `-O0` still runs and the one a `--passes` list should never omit.

{{#tabs }}

{{#tab name="Before" }}

```prism
newtype Age = Age(Int)

fn birthday(a) =
  match a of
    Age(n) => Age(n + 1)
```

{{#endtab }}

{{#tab name="After" }}

```prism
-- an `Age` is represented exactly as its `Int`, so the wrapper compiles away
fn birthday(n) = n + 1
```

{{#endtab }}

{{#endtabs }}

### 16.3 Specialize {#pass-specialize}

- **Stage:** pre-lowering
- **Levels:** `-O1`, `-O2`
- **Disable:** `--no-specialize` (or `PRISM_NO_SPECIALIZE`)

Type-class methods are compiled by passing a dictionary. When the instance is known at a call site, this pass replaces the dictionary-dispatched call with a direct call to that instance's method, so both the dictionary argument and the indirect call disappear.

{{#tabs }}

{{#tab name="Before" }}

```prism,ignore
-- `show` is dispatched through the `Show` dictionary `d`
fn render(d, x) = show(d, x)

render(show_int, 7)
```

{{#endtab }}

{{#tab name="After" }}

```prism,ignore
-- the instance is known, so the call resolves straight to `show_int`
fn render(x) = show_int(x)

render(7)
```

{{#endtab }}

{{#endtabs }}

### 16.4 HoSpecialize {#pass-ho-specialize}

- **Stage:** pre-lowering
- **Levels:** `-O1`, `-O2`
- **Disable:** `--no-ho-spec` (or `PRISM_NO_HO_SPEC`)

Higher-order specialization finds value parameters that reach a force-and-apply, directly or through another higher-order function. At a call site that supplies a closed eta-wrapper around one top-level function, it clones the callee with that callable fixed, removes the callable parameter, and turns the indirect application into a direct call. Recursive calls reuse the same clone, so a fold, traversal, or optic combinator stops allocating and applying the same closure on every step.

A literal lambda argument qualifies through a lifting step that runs first. Each closed local lambda that provably reaches a collapsible application is hoisted out of its enclosing function into a fresh top-level definition, and the local binding becomes a closed eta-wrapper over the hoisted name, exactly the shape the specializer recognizes. The body moves once, so devirtualization works with a single named definition instead of duplicating the lambda into every clone. Every guard fails closed: a lambda that captures a local, a body that installs a handler or names any effect operation (its discharge is placed against the lexical region the binding sits in, which a hoist would leave), a binder that never reaches an application, or an enclosing function with type or row quantifiers (whose lambda could capture a rigid variable no top-level definition may mention) all decline, and a declined lambda stays exactly where it was, compiled as an ordinary closure.

The pass is deliberately bounded and pre-lowering-aware. It makes at most sixteen callable variants of one definition and requires a ground type-and-row instantiation; an identical fixed-callable set reuses a clone only at that exact instantiation, while another ground instantiation may receive its own clone within the same bound. It leaves any handler installer or function that can forward into one unchanged: effect lowering recognizes the thunk boundary those functions install around, so cloning it away would make the handler representation observable. A declined site remains an ordinary call.

{{#tabs }}

{{#tab name="Before" }}

```prism,ignore
fn walk(step, xs) =
  match xs of
    Nil => 0
    Cons(x, rest) => step(x) + walk(step, rest)

walk(\(x) -> score(x), values)
```

{{#endtab }}

{{#tab name="After" }}

```prism,ignore
fn walk_hs1(xs) =
  match xs of
    Nil => 0
    Cons(x, rest) => score(x) + walk_hs1(rest)

walk_hs1(values)
```

{{#endtab }}

{{#endtabs }}

### 16.5 ExactSize {#pass-exact-size}

- **Stage:** pre-lowering
- **Levels:** `-O1`, `-O2`
- **Disable:** `PRISM_NO_EXACT_SIZE` (or `no-exact-size = true` in configuration)

Exact-size construction recognizes the structural list-to-array builder chain used by `Array` and `Frozen` comprehensions. When the interprocedural summary proves that a call produces exactly a literal count or the value of an integer parameter, the pass redirects that call through bounded clones: the entry allocates the destination once at its final size, writes the head, and a fill loop writes the remaining indices. The original growable builders remain for every unproved call.

Recognition fails closed. The growable function must have the expected empty/cons case, pushes must thread one destination linearly, the tail call and wrapper chain must be unambiguous, and no extra computation may be hidden in the shape. An upper bound is not exact enough; filtering, effects, unknown calls, or an unfamiliar builder keep the growable path. The transformation changes allocation cost only, preserving element evaluation, failure order, and the value returned by every backend.

### 16.6 Simplify (Gentle Simplifier) {#pass-simplify}

- **Stage:** late
- **Levels:** `-O1`, `-O2`
- **Disable:** `--no-simplify`

A gentle simplifier run to a fixed point: case-of-known-constructor (a `match` on a known constructor picks its arm), copy-propagation, dead-`let` elimination, integer constant folding, and used-once-thunk inlining. It is the workhorse, run three times in the `-O1` pipeline: once to expose call sites for `Inline`, once to clean up after it, and once more after `Cse`.

{{#tabs }}

{{#tab name="Before" }}

```prism,ignore
let p = Some(2 + 3)

match p of
  Some(n) => n * 10
  None => 0
```

{{#endtab }}

{{#tab name="After" }}

```prism,ignore
-- 2 + 3 folds, the `Some` arm is chosen, then n * 10 folds
50
```

{{#endtab }}

{{#endtabs }}

### 16.7 Inline {#pass-inline}

- **Stage:** late
- **Levels:** `-O1`, `-O2`
- **Disable:** `--no-inline`

A bounded inliner pastes a non-recursive callee into a call site, alpha-renaming every binder so no name collides. A function with one call site is admitted directly. A function with several sites is admitted only when its summary proves a constant or unchanged-parameter result, zero allocation, no callback requirement, no closure construction, and an empty effect row, and its body is at most sixteen computation nodes. Multi-site splicing additionally requires an effect-row-neutral call. Anything larger, allocating, effectful, closure-building, or unknown remains a call; the `Simplify` that follows optimizes across an admitted boundary.

{{#tabs }}

{{#tab name="Before" }}

```prism
fn scale(x) = x * 2

fn main() = println(scale(21))
```

{{#endtab }}

{{#tab name="After" }}

```prism
-- `scale` has one caller, so its body is pasted in (then Simplify folds 21 * 2)
fn main() = println(21 * 2)
```

{{#endtab }}

{{#endtabs }}

### 16.8 Cse {#pass-cse}

- **Stage:** late
- **Levels:** `-O1`, `-O2`
- **Disable:** `--no-cse`

Conservative common-subexpression elimination: a pure, non-trapping `Prim` computed twice is computed once and shared through a `let`. It is restricted to operations with no effect and no trap, so it never reorders a division or an effectful call, making it the most cautious pass in the pipeline.

{{#tabs }}

{{#tab name="Before" }}

```prism
fn f(x, y) = (x * y) + (x * y)
```

{{#endtab }}

{{#tab name="After" }}

```prism
-- `x * y` is pure, so it is computed once and reused
fn f(x, y) = let t = x * y in t + t
```

{{#endtab }}

{{#endtabs }}

### 16.9 The Optimizer Fact Domain {#optimizer-fact-domain}

The passes above share one fact substrate rather than each keeping a private map of what it has learned. Its local environment records what a binder provably holds in the region where the entry is live, in exactly four shapes: a **constant** (a literal), a **must-alias** (the binder holds exactly another in-scope name's value), a **constructor** application with its field values, and a **product** (a tuple or unboxed product with its fields). The domain stores must-facts only. Nothing speculative enters it, a binder whose value does not classify simply has no entry, and a thunk deliberately never classifies, since remembering one invites inlining that duplicates work. Every simplifier rewrite that needs a value's shape (case-of-known-constructor, projection from a known product, copy-propagation, constant branch selection) queries this environment.

Two disciplines keep the domain sound. Classification looks through representation-only wrappers (a scalar reinterpretation, an erased newtype), but every rewrite carries the original wrapped value forward unchanged, so a wrapper is never lost to a fact that saw past it. And an entry dies with its scope: binding a name removes the entries it shadows and every entry whose stored value mentions a shadowed name, so no fact survives into a region where consuming it would capture the wrong binder. Iteration over the environment is deterministically ordered, so the rewrites it drives are a pure function of the program like everything else in the pipeline.

Control flow contributes refinement facts of its own. Inside a match arm the scrutinee is proven to be that arm's constructor; the refinement records the constructor's name and the arm's field binders rather than fabricating a value (only the verifier knows a constructor's runtime tag), and a nested match on the same scrutinee collapses by rebinding those binders. The same machinery selects constant branches and deletes arms the refinement proves unreachable, and those folds survive into the emitted code: a branch the facts decide at compile time never reaches the backend.

Above those scoped facts, a per-function summary over verified typed Core records the result shape, checked effect row, allocation bound, mutable-capture class, invoked callable-parameter slots, and exact, upper-bound, or unknown result cardinality. Direct-call strongly connected components are solved callee-first to a deterministic fixed point. Unknown or opaque structure joins conservatively. The inliner consumes the result, allocation, capture, callback, and effect fields; [`ExactSize`](#pass-exact-size) consumes cardinality. Neither is allowed to change evaluation order or failure behavior on the strength of a cost fact.

The substrate has a read-only surface. `prism dump optimizer-facts` prints a versioned fact sheet (`prism-optimizer-facts-v2`) over the optimized pre-lowering core: one name-sorted row per definition, carrying its computation-node size, direct and indirect call counts, sorted callees, the original explanatory tail-result fact, and a `summary` block containing the typed interprocedural fields. The explanatory result is honest about ignorance: where no shape is provable it prints `unknown:` followed by the first construct that blocks the analysis (a branch join, an effectful tail, a computed application), so each row names exactly what a stronger fact would have to see through.

The `refusals` table counts rejected fusion, state threading, ownership and reuse proposals. Ordinary pattern misses do not count. Debug and test builds retry with the unfused program, effect cells, or conservative ownership for the affected function. Each retry must pass verification. The corpus gate requires zero refusals. Release builds still report a verifier failure immediately.

Summary encoding is canonical and name-sorted rather than interner-order-dependent. With the compiler cache enabled, a cold dump stores that encoding under the frontend subject identity, analysis schema, compiler fingerprint, pre- and late-pass fingerprints, source-input digest, and build mode; a warm dump recomputes it and requires byte equality. There is deliberately no decoder yet, so this is a determinism and invalidation-closure gate rather than reused analysis. The dump decides nothing and cannot perturb a compile. A committed fixture corpus pins its schema and isolated optimizer costs, so resolving a fact moves an expected artifact or measured number deliberately, never silently.

### 16.10 Optimization Levels {#optimization-levels}

Use `prism dump lowered -O2 --verify-opt examples/accum.pr` to check each application of `Simplify`, `Inline` and `Cse`. The same flag works on `prism build`, including warm builds. It defaults to off. Each report on stderr counts definitions for one application. The same definition can appear in several rounds.

The checker compares ordered effects, potential traps and results in verified Core. It substitutes known calls and local closures, numbers parameters by position and follows symbolic conditions and patterns. It records calls to opaque callbacks and recursive calls back to the definition being checked, comparing their order, arguments and use of the results. For returned closures it supplies matching symbolic arguments and checks delayed effects separately. It also tracks named projections from symbolic unboxed records. Each side makes the same decisions for the same symbolic value, even if inlining moved the test. Each comparison explores up to 32 paths. A difference stops compilation with the pass and definition name.

For a literal string, the checker evaluates byte length, byte indexing and equality independently of the optimizer. For example, `"é"` has two UTF-8 bytes. It also tracks negation by numeric type, preserves the sign of floating-point zero and compares math operations by their operator and operand. For other builtins, both sides must issue the same calls with the same arguments in the same order. This keeps even an unused buffer read in the comparison because it could fail a bounds check.

The `changed` count includes definitions whose erased Core changed, including binder renames. `changed_valid` counts successful checks in that subset. `cached` is the subset of `valid` reused in this process. The checker reports unsupported cases by reason, including escaping closures and pure sharing across effects or potential traps. Exhausting the path, depth, step or term budget counts as `limited`. Neither unsupported nor limited comparisons count as successful. Validation leaves the pipeline, definition hashes and emitted code unchanged.

The `-O`/`--opt` flag selects a level; the default is `-O1` and a bare `-O` is the highest. A level is a named pipeline, from which `--no-<pass>` can then subtract individual passes ([controlling the pipeline](#explicit-pass-lists)).

`-O0` is representation only. It runs just [`EraseNewtypes`](#pass-erase-newtypes), the one pass both backends require, and nothing more, so the compiled core stays a direct image of the elaborated program. This is the level to reach for when reading `dump core` or bisecting whether an optimization caused a change.

`-O1`, the default, is the real optimization level. On top of `EraseNewtypes` it runs [`Specialize`](#pass-specialize), [`HoSpecialize`](#pass-ho-specialize), and [`ExactSize`](#pass-exact-size) before effect lowering and, after it, the late pipeline [`Simplify`](#pass-simplify) -> [`Inline`](#pass-inline) -> [`Simplify`](#pass-simplify) -> [`Cse`](#pass-cse) -> [`Simplify`](#pass-simplify): dictionary and constant-callable specialization, exact-size destination selection where cardinality is proven, then a gentle simplifier brought to a fixed point around a bounded inliner and scalar CSE. This is the GHC simplify/inline/simplify shape, and it is what the compiler runs unless told otherwise.

`-O2`, the highest level, adds [`Fuse`](#pass-fuse) at the start of the pre-lowering stage and a second `Inline` -> `Simplify` round before `Cse`. Fusion collapses recognized pull-sequence pipelines before effect lowering changes their shape; the extra inlining round flattens two-hop wrapper chains exposed by the first. The exact pipeline is:

```text
Fuse -> EraseNewtypes -> Specialize -> HoSpecialize -> ExactSize,
then Simplify -> Inline -> Simplify -> Inline -> Simplify -> Cse -> Simplify
```

### 16.11 Controlling the Pipeline {#explicit-pass-lists}

Below the `-O` level, two mechanisms drive the passes directly. The `-O`/`--opt`, `--passes`, and `--no-<pass>` flags are global, so they apply to building, running, and `dump core` alike.

A `--no-<pass>` flag subtracts a single pass from whatever pipeline is otherwise in effect, an `-O` level or a `--passes` list. There is one per pass, and they stack:

```console
prism PROGRAM -O1 --no-inline             # the -O1 pipeline, minus Inline
prism PROGRAM -O1 --no-inline --no-cse    # ...minus Inline and Cse
prism PROGRAM --no-specialize             # default -O1, minus Specialize
prism PROGRAM --no-ho-spec                # default -O1, minus HoSpecialize
prism dump core PROGRAM -O0 --no-erase-newtypes   # the raw elaborated core, nothing run
```

`--no-specialize` and `--no-ho-spec` are the flag forms of `PRISM_NO_SPECIALIZE` and `PRISM_NO_HO_SPEC`; each disables only its named pass. Exact-size construction currently exposes the environment/configuration switch documented in its pass section rather than a command-line subtraction flag. `--no-erase-newtypes` is honored but rarely wise, since both backends assume newtype erasure has run.

`--passes` instead replaces the level outright with an explicit, ordered list, the LLVM `opt -passes=` / GHC `[CoreToDo]` analogue; it is mutually exclusive with `-O`. The spec names the two stages around effect lowering:

```text
--passes '[pre:<names>][;late:<names>]'
```

`<names>` is a comma-separated list in run order; a bare list with no marker is the pre stage. The pre passes are `Fuse`, `EraseNewtypes`, `Specialize`, `HoSpecialize`, and `ExactSize`; the late passes are `Simplify`, `Inline`, and `Cse`. Each section is exactly the passes named, with no level defaults filled in, so explicit means explicit. The `-O1` pipeline written out in full, and a pre-only run that stops after specialization:

```console
prism PROGRAM --passes 'pre:EraseNewtypes,Specialize,HoSpecialize,ExactSize;late:Simplify,Inline,Simplify,Cse,Simplify'
prism dump core PROGRAM --passes 'pre:EraseNewtypes,Specialize,HoSpecialize'
```

A `--no-<pass>` flag still applies on top of an explicit list, filtering it:

```console
prism PROGRAM --passes 'late:Simplify,Inline,Simplify' --no-inline   # Inline dropped from the list
```

The parser rejects an unknown name (suggesting the closest known one), a pass placed in the wrong stage, a pre section that orders `Specialize` before `EraseNewtypes` or `HoSpecialize` before `Specialize`, and an empty spec.

### 16.12 Controlling LLVM Codegen {#controlling-llvm-codegen}

The `-O` level and the controls above tune the Core-to-Core optimizer, which runs identically on both backends. A separate set of knobs tunes the native backend's own codegen, the last step where the emitted bitcode and the C runtime are compiled and linked. They are independent of the Core `-O`: a program can pair an aggressive Core pipeline with a light backend, or the reverse, for granular control of the generated code.

The default path verifies each module, writes bitcode, and hands it to `clang -flto=thin`; ThinLTO optimizes across SCC modules and the runtime. `--direct-object` (or `PRISM_DIRECT_OBJECT=1`) is the development path: Prism uses its linked LLVM target machine to optimize each cached bitcode module and emit a native object in-process, then invokes `cc` once for an ordinary non-LTO platform link against cached runtime objects. Direct-object mode preserves the SCC bitcode cache boundary and observable behavior but gives up cross-module and runtime ThinLTO, so `--backend-opt 0` is the intended minimum-latency pairing. Every emitted function carries `nounwind` in either mode.

| Control                    | Default | Effect                                                                                                            |
| -------------------------- | ------- | ----------------------------------------------------------------------------------------------------------------- |
| `--backend-opt`            | `2`     | backend pipeline level: `0`, `1`, `2`, `3`, or `s`/`z`; Clang in the default path, in-process LLVM in direct mode |
| `--direct-object`          | off     | emit program objects in-process and retain one non-LTO `cc` link; also `PRISM_DIRECT_OBJECT`                      |
| `PRISM_CC`                 | `clang` | compiler/linker driver for runtime objects and the final platform link                                            |
| `PRISM_CC_FLAGS`           | (none)  | arbitrary host-toolchain flags appended after the defaults                                                        |
| `PRISM_NATIVE_KONT_FRAMES` | off     | preserve frame pointers, unwind tables, and non-mandatory call frames for experimental native-kont frame capture  |

In the default path, `PRISM_CC_FLAGS` is appended last and a trailing `-O0` overrides `--backend-opt`; the same hook adds `-march=native`, `-g`, or a sanitizer such as `-fsanitize=undefined`:

```console
prism PROGRAM --backend-opt 3                       # heaviest backend pipeline
prism PROGRAM --direct-object --backend-opt 0       # shortest native development path
PRISM_CC_FLAGS='-march=native -g' prism PROGRAM     # native tuning plus debug info
PRISM_CC=clang-18 prism PROGRAM --backend-opt z     # a pinned compiler, optimized for size
PRISM_NATIVE_KONT_FRAMES=1 prism PROGRAM            # make native frame capture less optimizer-dependent
```

These controls affect native compilation only; `prism run` invokes no compiler, so they do not affect the interpreter. The native-kont frame mode is deliberately not a native suspend/resume switch: it defines `PRISM_NATIVE_KONT_FRAMES` for the runtime, asks the toolchain to preserve enough call-frame structure for `prism_native_kont_capture_frames` to produce stable symbol and PC-offset anchors, and enables the generated entry-ABI shadow stack used to report function argument values. Arbitrary suspended locals, stack slots, and registers remain unserialized.

### 16.13 Lint, Telemetry, and Parity {#lint-telemetry-and-parity}

A Core Lint well-formedness check, pipeline idempotence, and per-pass tick telemetry gate every pass, alongside the triple-backend parity oracle (see [verification](#verification)). Parity is the invariant: compiled behavior at every level, and under any `--passes` spec, is byte-identical under the oracle, so optimization can only change cost, never meaning.

Several environment knobs aid debugging, all off by default.

| Variable              | Effect                                                                                 |
| --------------------- | -------------------------------------------------------------------------------------- |
| `PRISM_OPT_STATS`     | dumps per-pass rewrite counts                                                          |
| `PRISM_CORE_LINT`     | lints between passes                                                                   |
| `PRISM_DUMP_CORE`     | writes the Core after each pass to a stream or to run-namespaced files under `target/` |
| `PRISM_OPT_LEVEL`     | overrides the level when no `-O` flag is given                                         |
| `PRISM_NO_SPECIALIZE` | disables dictionary specialization                                                     |
| `PRISM_NO_HO_SPEC`    | disables higher-order constant-callable specialization                                 |
| `PRISM_NO_EXACT_SIZE` | disables exact-size destination construction                                           |

## 17. The Interactive Shell {#the-interactive-shell}

Running `prism` with no arguments starts a read-eval-print loop backed by the interpreter described under [backends](#backends). It is a _typed_ REPL: an entered expression is parsed through the expression entry point of [parsing](#parsing), inferred, elaborated, and evaluated, and its type and effect row are shown above the value.

A session accumulates state. An expression is evaluated and its result bound to `it`; a `let` binds a name for reuse; and a top-level `import`, `fn`, `type`, `class`, `instance`, `effect`, `error`, `alias`, or `pattern` declaration is added to the session so later input sees it. Imports and declarations are transactional: the REPL rebuilds the resolver and checker namespace first, commits the input only on success, and replaces a repeated import or named declaration instead of duplicating it. Declarations entered for a name shadow earlier ones.

Completion reads that rebuilt namespace rather than a token scan. Expression and `:type` completion offers values, `:kind` offers types, `:info` offers both, `:browse` offers open modules, and an interactive `import` offers importable modules. Qualified names complete through module aliases without exposing resolver-private symbols. `:info` uses the same canonical declaration/type printers as the batch tools, and `:browse M` lists only the public names of the open module `M`.

Commands begin with `:`; any unambiguous prefix resolves to its command, GHCi-style, so `:r` is `:reload` and `:lo` is `:load`.

| Command          | Action                                                        |
| ---------------- | ------------------------------------------------------------- |
| `:type e`        | show the type and effect row of expression `e`                |
| `:kind T`        | show the kind of a type constructor                           |
| `:info n`        | describe a binding, type, or class                            |
| `:browse [M]`    | list session bindings, or public names in the open module `M` |
| `:core`          | dump the lowered core IR of the session                       |
| `:load f`        | load declarations from a file, making it the active file      |
| `:reload`        | re-read the active file from disk                             |
| `:edit [f]`      | open a file (or a scratch buffer) in `$EDITOR`, then load it  |
| `:explain Ennnn` | print the page for a diagnostic code, as `prism explain` does |
| `:set [+-]flags` | toggle options; bare `:set` lists them                        |
| `:quit`          | leave the shell                                               |

| Flag | Name      | Default | Action                                                                           |
| ---- | --------- | ------- | -------------------------------------------------------------------------------- |
| `t`  | `types`   | on      | Show each inferred result type.                                                  |
| `e`  | `effects` | off     | Restore an explicit `! {}` on pure types.                                        |
| `s`  | `timing`  | off     | Report evaluation time.                                                          |
| `h`  | `holes`   | off     | Permit [typed holes](./spec.md#typed-holes) as deterministic interpreter faults. |

Empty-row elision is a REPL presentation policy shared by expression results, declaration echoes, and `:type`; non-empty or open rows remain explicit, and the canonical type printer is unchanged. Even with hole deferral enabled, `:type` reports a hole rather than executing it. A multi-line block runs between `:{` and `:}`, or is auto-detected when a line opens a layout block that remains unclosed.

## 18. The Formatter {#the-formatter}

`prism fmt` is a rustfmt-style canonical formatter: it parses a file to the surface AST and prints that tree back from scratch (layout is reconstructed, not reflowed), so an already-formatted file is a fixed point that `prism fmt --check` verifies byte-for-byte. What lifts it above a plain pretty-printer is that it preserves **trivia** (comments and deliberate blank lines) and the original _surface syntax_, restoring sugar the parser had already desugared (UFCS, string interpolation, `?`-binding) instead of printing the lowered form, and it never destroys code: a node it cannot otherwise print falls back to its verbatim source bytes, and an unparseable file is an error rather than a mangled rewrite. The trivia and span bookkeeping ride on [`marginalia`](https://crates.io/crates/marginalia), a small crate written for this compiler but published independently. The formatter is part of the compiler rather than a separate parser.

## 19. Documentation Generation {#documentation-generation}

`prism docs` generates Markdown API documentation for a project, one page per module, from the two things the compiler already produces: the comment trivia the [formatter](#the-formatter) also relies on, and the types the [checker](#type-and-effect-inference) infers. It is a general tool; the [standard library](./stdlib/index.md) reference in this book is its first output, produced by `prism docs --stdlib` with the output redirected into the book source.

Documentation comments are the only convention it layers on top of the language. A `-- |` line comment (an ordinary `--` comment marked with a bar) directly above a declaration is that declaration's docstring, and one at the top of a file is the module description; every other comment is ignored. This adds nothing to the lexer or grammar: the comment never reaches the AST, and the generator recovers it from the [`marginalia`](https://crates.io/crates/marginalia) trivia table by span, exactly as the [formatter](#the-formatter) re-associates leading comments. So `-- |` is a documentation convention, not a syntactic form.

Signatures are not read from the source but taken from the checker, because most standard-library functions carry no written signature: the generator type-checks each module and renders the declaration's inferred type (`Type::show`). Types, classes, and effects are printed from the surface AST with the formatter's own declaration printers, so they read exactly as written.

A fenced `prism` code block inside a docstring is a doctest. `prism docs --test` extracts every such block and compiles it, running it when it produces a program to run, so an example that drifts out of sync with the code fails the build. An example need not spell out a `main`: a block without one is wrapped as the body of an implicit `main`, so a bare expression like `unwrap_or(0, Some(5))` or a short `let`-block runs like a REPL line and shows its value, which keeps examples to the point. The in-browser Run button (and the playground) apply the same wrapping. An example also runs with its enclosing module glob-imported, and a line beginning `#` compiles as part of the example but never appears on the rendered page, so setup a reader does not need (a sample value, a helper binding, an extra import, which is hoisted above the wrap) stays out of the documentation while the checked program stays complete. Per-fence attributes gate the treatment: `ignore` skips a block, `no_run` compiles without running, and `compile_fail` expects a type error, for the cases where a snippet is illustrative or is meant to be rejected. Every successfully checked block is replaced during book generation by static HTML carrying the ordinary book color scheme and nested `prism-typespans-v1` ranges; hovering a pointable subterm, function name, parameter, `let`/`var`/`where` binder, or record field shows its inferred type, with the effect row shown only when it is non-empty. Type-level names get their own tooltip registers, each visually distinct: a type constructor shows its kind, a class its parameter (with kind when higher-kinded), superclasses, and methods, a type variable its kind, an effect its graded operations, and a typed hole its inferred type. Intentionally failing, ignored, signature-only, and definition-only blocks are not analyzed for tooltips. Every fact is baked into the page (no wasm compiler runs when a reader hovers), and the payload uses the same stable schema as the browser tooling. The standard-library pages are committed to the book, and `prism docs --stdlib --check` in continuous integration regenerates them in memory and fails if the checked-in Markdown has drifted, the same contract `prism fmt --check` enforces for source.

A doctest may also pin its output: an `output` fence immediately after a `prism` fence is the example's expected text, checked by `prism docs --test` against the actual print transcript (or the result's `show` when nothing prints). When an expectation goes stale, `prism docs --test --accept` (alias `--bless`, wrapped as `just bless`) rewrites the expected block in the source file in place, touching only the expectation lines and preserving every byte of surrounding code and comment trivia; blocks rewrite bottom-up so earlier spans never shift, a file that changed on disk since parsing is refused, and the run exits nonzero whenever anything was rewritten, so continuous integration can check expectations but can never silently bless them.

## 20. Editor Integration {#editor-integration}

Editor support is, to put it generously, nascent. What exists today is a dependency-free Neovim highlighter consisting of a file-type map and a syntax highlighter whose keyword set tracks the lexer. That is the whole story: no semantic highlighting, no go-to-definition, no inline diagnostics.

## 21. Content-Addressed Core {#content-addressed-core}

Prism identifies every top-level definition by a hash of its elaborated core rather than by its name. `prism dump core-hash` computes that hash over the core after three normalizations. Every free reference to another top-level symbol is replaced by that symbol's own hash, so a definition's hash transitively commits to everything it calls and the program becomes a Merkle DAG.

Bound variables are alpha-normalized to positions, and source spans, comments, and formatting are erased. The hash commits to both the term and the elaboration inputs an importer reads: the generalized type, the principal effect row, the `fip`/`fbip` mode, and the borrow mask. A recursive group is hashed as one strongly-connected component (reusing the shared Tarjan machinery from [name resolution](#name-resolution-and-modules)) with members keyed by a structural equivalence-class index. The canonical encoder emits the same bytes from an explicit event worklist carrying delimiters, de Bruijn scopes, handler-order phases, and value fields, so deep valid Core does not inherit thread-stack depth. The result is a name-independent, position-independent identifier for behavior: a rename, a reformat, or a local-variable rename leaves it unchanged, while any change to type, effect row, or computed result changes it.

Declarations with no term body are committed the same way by structural digest: a datatype or effect by the shape of its constructors and operations, a type class by its interface, and an instance by its identity, meaning its class, head type, and the behavior hashes of its methods. Top-level constants, which the compiler inlines rather than compiling to a node, are elaborated as zero-parameter definitions for hashing, so nothing a reader sees on a page is left unaddressed except transparent aliases, which have no content of their own.

Precisely, every hash below is a BLAKE3 digest of a token stream in which every field is self-delimiting: a name rides length-prefixed, no node opens with a digit, and any field ending in digits is closed by a terminator. Both halves are necessary because a length prefix is itself digits, so a numeric field left open would be read as part of the length of the name after it. Resolving one variable reference, inside the structural walk of a `Comp`/`Value` tree, is a four-way case split:

```text
tok(s)     = len(s) : s          a length-prefixed token
end(x)     = x ";"               closes a field that ends in digits

refer(s)   = "b" ++ end(i)       s bound at de Bruijn depth i (a param, let, or match binder)
           | "r" ++ end(idx(s))  s is a member of this definition's own recursive group (SCC)
           | "h" ++ end(H(s))    s is an external dependency, already hashed (Merkle substitution)
           | "g" ++ tok(s)       otherwise, a free leaf: a builtin, a constructor, an effect op

encode(f)  = "fn" ++ arity(f) ++ "d" ++ end(dicts(f)) ++ walk(body(f))
```

`walk` tags each node with its variant name and then its children, resolving every variable through `refer`. Every definition belongs to a strongly-connected component `{f1, ..., fn}`; an ordinary non-recursive definition is the singleton case, and mutual recursion supplies two or more members. The component's index is computed by partition refinement, because a member's class depends on the classes of the members it calls:

```text
class0(fi) = rank(encode(fi, self = "r?"), meta(fi))
classN(fi) = rank(classN-1(fi), encode(fi, self = "r" ++ classN-1(·)))
classes    = repeat classN until the partition stops changing
order      = sort members by classes(fi)
blob       = SCHEME ++ concat  [ meta(fi) ++ encode(fi, self = "r" ++ classes(·))  for fi in order ]
component  = blake3(blob)
H(fi)      = blake3(component ++ ":" ++ classes(fi))
```

The seed sees each member's metadata and body with every intra-group reference behind the neutral placeholder `"r?"`. Each later round substitutes only the prior structural class of a referenced member; no source name ever enters the key. A changing round strictly refines the partition, so the process terminates. Members still tied at the fixed point have byte-identical metadata and bodies up to references into the same classes: they are bisimilar recursive definitions and deliberately share one content address. Distinct classes receive distinct hashes from the shared component digest. `meta(f)` folds in the elaboration inputs above (type, row, `fip`/`fbip` mode, borrow mask) as one more length-prefixed field.[^effect-op-canon]

[^effect-op-canon]: Effect-op names canonicalize too: a `var`-desugared `get@x@n`/`set@x@n` becomes `get@#k`/`set@#k`, a per-definition id assigned by first occurrence, so renaming the `var` or reordering top-level definitions never moves the hash; a genuine effect operation's name is committed verbatim, since renaming one of those is a behavior change.

`prism dump stdlib-hash` folds every standard-library definition's hash together with every datatype, effect, class, and instance digest into a single Merkle root, a Unison-style namespace hash stamped with the scheme tag and the compiler version, computed over the pre-optimization core so it is reproducible and independent of optimizer flags. The generated [Standard Library Reference](stdlib/index.md) anchors that root on its index page and gives every documented definition a subtle content-hash badge beside its signature; both are regenerated and byte-diffed in CI (`prism docs --stdlib --check`), so any behavioral change to the library moves the root and fails the gate until the documentation is regenerated. The hashing spans every declaration kind and is surfaced where a reader can see it; the source files remain the authority, and the store is a cache derived from them.

The same fold that builds one module's namespace builds the whole library's:

```text
defs       : Sym  -> Hash  = hash_program(core, meta)
shapes     : Name -> Hash  = shape_digests(types, effects)
classes    : Name -> Hash  = class_digests(classes)
instances  : Name -> Hash  = { inst.name -> instance_digest(inst)  for inst in instances }
```

An instance's digest folds its class, its head type, and its methods into one identity:

```text
instance_digest(inst)  = blake3(SCHEME ++ "|instance" ++ tok(inst.class) ++ encode_ty(inst.head) ++ methods_blob(inst))
methods_blob(inst)     = "{" ++ concat [ tok(name) ++ tok(hash)  for (name, hash) in sorted(inst.methods) ] ++ "}"
```

`inst.head`'s type variables are alpha-normalized positionally, so `Eq(List(a))` and `Eq(List(b))` share one identity, and methods fold in sorted by name so declaration order never matters. Every kind then merges into one namespace, keyed by kind so a value and an instance, both lowercase surface syntax, cannot collide:

```text
entries = { "def "      ++ sym  -> h     for (sym,  h) in defs      }
        | { "shape "    ++ name -> h     for (name, h) in shapes    }
        | { "class "    ++ name -> h     for (name, h) in classes   }
        | { "instance " ++ name -> h     for (name, h) in instances }

root(entries) = blake3(SCHEME ++ concat  [ "|" ++ len(name) ++ ":" ++ name ++ "=" ++ hash
                                            for (name, hash) in sorted(entries) ])
```

One fold, sorted by key, is both a module's root and the stdlib's: `root` moves under any rename or content change, entry by entry, but never under reordering. `stdlib_root = root(entries)` over the whole library's `entries` is exactly the value the docs anchor and CI byte-diffs. The same construction now reaches values and persisted formats: a derived [`Hash`](spec.md#type-classes) instance folds a runtime value through the identical BLAKE3 tokenization, so a value's digest is canonical across backends for the same reason a definition's is, and each frozen rung of a [`stable` block](spec.md#stable-blocks) commits its shape digest in source, checked at compile time and reseated only by the explicit `prism store wire --accept`, which extends the committed-golden discipline from the standard library's docs to every user-declared wire format.

Prism is an unusually good host for the Unison-style managed codebase this points at, because two of the hardest preconditions are already paid. Name resolution canonicalizes every definition to a globally unique symbol ([modules](spec.md#modules)), and the [differential oracle](#the-model-as-a-differential-oracle) makes "equal hash means equal behavior" a verified property rather than an assertion, since the hash is taken over the very core the parity gate runs byte-identically across three backends. The direction is the codebase as a content-addressed database: names become a mutable index over immutable `hash -> core` entries, so a rename is an O(1) metadata edit, two versions of a dependency coexist as two hashes with no version solver, an unchanged hash is already compiled and parity-verified so a rebuild touches only a definition's Merkle closure, and a computation named by a hash can be shipped across a wire and run with a proof it is the same computation.

The same content hash is exposed to programs directly. The `Incr` standard-library module ([incremental computation](spec.md#incremental-computation)) is self-adjusting computation whose early-cutoff test is exactly this digest: a memoized derivation that recomputes to a value with an unchanged blake3 hash stops propagating to its dependents, and the durable form persists the memo table to a snapshot that cold-starts on a digest mismatch, so a warm run's result is byte-identical to a cold one. Where the compiler recompiles only a change's Merkle closure, an `Incr` program recomputes only a change's demand cone, and it is the same hashing that decides the boundary in both.

### 21.1 The On-Disk Store {#the-on-disk-store}

The Store persists the content-addressed graph to disk under a single store root, in the two layers the [`dump namespace`](#dump-phases) export mirrors. The **anonymous** layer is an immutable object directory, written to but never rewritten (an entry leaves only through [reclamation](#storage-reclamation), which is a correct future miss rather than an edit): each definition is serialized by the same [wire codec](spec.md#stable-blocks) the language exposes, hash-consed per node, and written to `objects/<first two hex>/<rest>`, the git-style sharding that keeps a single directory from growing unbounded. Writing an object that already exists re-verifies byte-identity and treats a mismatch as a hard collision rather than an overwrite, so an object address always denotes exactly one byte string. The per-node codec writes a variable as a de Bruijn index, its outward binder distance, which is what makes the stored form invariant under var-local renaming and under reordering the definitions of a recursive group. The **metadata** layer (`meta/`) is mutable and keyed by the same hash: it holds the facts a reader needs but that are not part of a definition's identity (a name, a rendered type, a doc comment), so a rename or a doc edit touches this layer and never the object the hash commits to.

Those two layers sit under a store root beside a version stamp, an index directory, and the verified, certificate, and package artifacts the later sections build on:

```text
<store root>/
├─ VERSION                      hash-scheme tag, then store-format tag, one per line
├─ objects/ <2 hex>/<62 hex>    immutable anonymous layer: one encoded definition per hash
├─ meta/    <2 hex>/<62 hex>    mutable facts beside the object (name, type, doc)
├─ index/
│  ├─ names                     name          -> content hash
│  ├─ deps                      content hash  -> its direct dependents
│  ├─ canonical                 (class, head) -> canonical instance hash
│  ├─ refs                      caller-named tag -> content hash
│  └─ lock                      advisory lock serializing the index writers
├─ queries/<kind>/<2 hex>/...   durable cache bindings, one subtree per query kind
├─ decisions/<kind>/<locator>   the query-fact ledger a rebuild is explained from
├─ verified/ <2 hex>/<62 hex>   the checks each hash has already passed
├─ certs/    <2 hex>/<62 hex>   immutable parity certificates, one per attested subject
└─ pkg/
   ├─ index                     signed  origin/name/tag -> root-hash table
   ├─ index.sig                 detached signature over index (absent when unsigned)
   └─ log                       append-only transparency log of published pointers
```

Every file outside the two opaque blob layers (`objects/` and `certs/`) is line-oriented, tab-separated, and header-versioned: its first line is a `<kind><TAB>v<n>` stamp, so a format change is a header bump an old reader refuses rather than misreads.

| File                 | First line                     | Record (fields tab-separated)                                 |
| -------------------- | ------------------------------ | ------------------------------------------------------------- |
| `index/names`        | `prism-store-names<TAB>v1`     | `<name><TAB><hash>`                                           |
| `index/deps`         | `prism-store-deps<TAB>v1`      | `<hash><TAB><dependent-hash> <dependent-hash> ...`            |
| `index/canonical`    | `prism-store-canonical<TAB>v1` | `<class><TAB><type-head><TAB><instance-hash>`                 |
| `index/refs`         | `prism-store-refs<TAB>v1`      | `<tag><TAB><hash>`                                            |
| `meta/<sharded>`     | `prism-store-meta<TAB>v1`      | one `name` / `type` / `doc` key per line, `<key><TAB><value>` |
| `verified/<sharded>` | `prism-store-verified<TAB>v2`  | `<check-kind><TAB><scheme><TAB><identity><TAB><pass or fail>` |
| `pkg/index`          | `prism-pkg-index<TAB>v1`       | `<name><TAB><tag><TAB><root-hash>`                            |
| `pkg/log`            | `prism-pkg-log<TAB>v1`         | `<seq><TAB><nanos><TAB><name><TAB><tag><TAB><root-hash>`      |

The root `VERSION` carries the [hash-scheme](#content-addressed-core) tag and the store-format tag on their own lines, and a store whose either tag this build does not speak is refused outright rather than read under the wrong assumptions. Every hash-keyed layer shards git-style on the first byte of the hex digest (`<first two hex>/<rest>`) so no directory grows without bound: both blob layers, both hash-keyed metadata layers, and each query kind's own subtree.[^atomic-write] The four `index/` files, which read-modify-write a whole file, additionally serialize their writers through the advisory `index/lock`, best-effort because a lost index binding is recovered on the next commit.

[^atomic-write]: Every publication lands atomically: bytes go to a uniquely named `.tmp.*` file in the destination directory, then the commit point hard-links an immutable entry or renames a mutable one into place. An ordinary write flushes before publishing. A native compile with the compiler cache enabled instead gives its session an isolated transaction: workers share that transaction's pending queue and read their own staged objects, while unrelated store handles cannot observe or publish them. A successful compile pays one durability barrier per device before publishing the queue in staging order; dropping the final joined handle is a best-effort cache-only backstop. Read-modify-write indexes and verification records remain eager under their advisory lock, which spans both the read and publication. There is no process-global pending-write state.

The store is off by default and enabled with `PRISM_STORE`, its location chosen by `PRISM_STORE_PATH` (resolved through `store::resolve_store_path`). When it is on, a build commits every definition's object and prints a one-line summary, `store: N unchanged, M recompiled`, counting the objects served from the store against those written fresh, so the Merkle-closure property, that a change recompiles only its own closure, is visible at the command line. A from-scratch build and an incremental build are held to the same result by an oracle pair: a cold build and a warm incremental build of the same program must produce byte-identical artifacts, a change must move only its Merkle closure, and a reformat or a rename must move nothing at all.

### 21.2 Bounded Storage and Reclamation {#storage-reclamation}

Sharding bounds how wide a directory grows, not how large the store grows, and everything below `index/` is a cache whose loss is a correct future miss rather than a lost fact. Each high-churn layer therefore bounds itself at publish time. A shard carries a watermark pair on both dimensions that can run away, the entry count and the byte total, and a publish that leaves its own shard over either cap retires that one directory's oldest entries until the overflowing dimension sits at its low mark. Because keys are hashes, shards fill uniformly, so bounding every shard bounds the layer; retirement is paid continuously and locally instead of deferred to a whole-store crawl that grows more expensive the longer it is postponed. Eviction never consults liveness, because it does not need to: age is the only signal, a hit refreshes the entry's age so a republished entry is not retired for being old, and an evicted entry reads as an ordinary miss on the next lookup. One publish also never retires more than a bounded batch, so a shard inherited far above its budget is ground down across many publishes rather than stalling one.

| Layer               | Per-shard budget       | Resulting layer ceiling      |
| ------------------- | ---------------------- | ---------------------------- |
| `objects/`, `meta/` | 1024 entries or 16 MiB | about 256K entries and 4 GiB |
| `queries/<kind>`    | 256 entries or 1 MiB   | about 64K bindings per kind  |

Publish-time bounding is the continuous defense; `prism store gc` is the deep clean, and it collects only what the store can actually prove unreferenced. The mark set is the outputs still bound by surviving query entries plus every hash the name, dependency, canonical, and ref indexes point at, and the sweep removes an object or metadata blob only when it is both absent from that set and older than the age cutoff (`--days`, thirty by default). The cutoff is the safety margin for the store's one blind spot and for one race: content addressed by something outside the store, a lock pin in another project for instance, is invisible to the mark phase, and a commit that has not yet reached its query or index binding must not be swept out from under itself. A caller holding content the store cannot see records a ref for it, which makes the reference visible and the object permanent until the ref moves. The sweep fans its per-shard scans out across a bounded worker pool and beats progress once per finished shard directory, a census of every layer prints before it and after it, and `--dry-run` computes the same figures without touching a file.

A layer that predates publish-time bounding, or one whose eviction path stopped firing, can hold millions of files, and walking such a tree in place would grind for hours before reclaiming anything. A layer or query kind whose census sits far past its eviction ceiling is therefore retired wholesale rather than swept: a manifest recording the tree's origin is written inside it, then one rename moves it to a dot-prefixed sibling at the store root. Readers only ever open exact live paths, so the store is healthy the instant the rename lands and the visible cost is that single rename. The retired tree then drains offline, salvaging by hard link the entries the live set still references or that were written recently enough to be an in-flight commit, refreshing each salvaged entry's age so the next eviction sees it as current, and removing the rest. A crash mid-drain leaves the tree in place; the next sweep finds it by prefix, reads the manifest, and resumes.[^retire-data] Because a broken eviction path is what puts a layer in that state, publishes also carry a tripwire: one publish in 256 lands in a sample shard, counts that one directory, and past a threshold names the layer-wide estimate once per process, long before the layer grows into a disk-eating catalog.

[^retire-data]: The origin travels as data inside the tree rather than encoded in the directory name, which is a case of the same rule the compiler's generated identifiers follow: a fact a later phase needs is carried on the thing itself, never parsed back out of a name. The query layer keeps its own layout stamp for the same reason, so a layout change there can never refuse the objects and certificates beside it; a tree predating the stamp is not opened through the current paths at all, reads as ordinary misses, and has its relics removed rather than migrated.

### 21.3 Verification Caching {#verification-caching}

A stored object carries its verification verdicts alongside it. A check that a definition passed, its interpreter [parity](#lint-telemetry-and-parity), its doctests, or its expect tests, is recorded as an append-only verified record keyed by the definition's content hash and carrying both the hash scheme and the full behavior-affecting artifact identity. A later build reads a matching verdict rather than re-running the check, so an unchanged definition does not re-run its tests, doctests, or parity comparison, and the total cost of verifying a change tracks the Merkle closure of that change rather than the size of the program. A scheme bump invalidates every prior verdict at once; a toolchain, target, backend, or flag change moves the artifact identity. Neither can silently reuse a stale pass. Because the content hash is invariant under formatting and renaming, those edits keep otherwise matching verdicts intact.

Store-level instance coherence extends the compile-time [coherence check](spec.md#coherence-and-resolution) across programs. At commit time each canonical `(class, head)` binding records its instance's identity digest in the canonical index, and a second program that commits a divergent canonical instance for the same key is rejected as a hard error before anything is written, the cross-program form of the ambiguity the single-program checker already forbids. This is the enforcement the instance identity digest of the previous section was the primitive for.

A verified record is local to the build that wrote it; a **parity certificate** is the transferable form of the same idea, an immutable object in a `certs/` layer beside the verified records. `prism store attest` compiles a program through two of the three backends (LLVM and MLIR, or LLVM and the interpreter) and, once their output is byte-identical, emits a certificate whose body records the claim (`parity-passed`), the hash scheme, and which backend pair agreed, addressed by the hash of its own envelope so it is itself content-addressed. `prism pkg audit` reads the certificate back and reports it per root, and a certificate that fails to verify (a foreign scheme or a subject mismatch) blocks the audit, while a certificate whose claim a reader does not recognize is reported unverifiable rather than treated as corruption, so an older build reads a newer certificate without rejecting it. Exactly one claim is live, parity agreement across backends; a Lean-checked claim that would let the certificate carry the [differential oracle](#the-model-as-a-differential-oracle)'s verdict too is reserved.

### 21.4 Incremental Compilation as a Query {#incremental-compilation}

The compiler cache is a demand-driven query graph over semantic identities. Its principal front-end cutoff is the split between a module's **interface** and its checked **body**. A `ModuleInterface` contains name-sorted exported value schemes and structural contracts for types, effects, classes, and instances. An importer rehydrates those facts and depends on the interface digest rather than the dependency body; an implementation-only edit may therefore rebuild the edited module while leaving its importers reusable. This is early-cutoff incrementality: recomputation whose result identity stays fixed stops propagating to dependents.

The durable compiler cache is distinct from the opt-in definition store described above. It is enabled by default (`PRISM_COMPILER_CACHE=0` disables it) and uses the same root selected by `PRISM_STORE_PATH`; disabling it does not create a store transaction. Its artifacts reflect the granularity each phase has proved sound. SCC-local optimizer passes (`EraseNewtypes`, `Simplify`, and `Cse`) cache fixed-point certificates over current Core binders; non-local optimizer passes remain whole-program. Effect lowering is always recomputed as the verified whole-program authority; its former durable query is retired and intentionally inert, and durable caching resumes at the post-lowering optimizer boundary. Backend SCC bitcode commits reachability, direct-callee ABI, used constructor layouts, and closure summaries; separately sharded closure adapters and arity dispatch, program objects, and the final link are durable queries too. A hit is accepted only after the artifact's format, content address, and phase-specific invariants validate; corruption is a hard error, while a policy-skipped oversized write leaves compilation successful. Successful cache writes publish through the compile-scoped transaction described above, so their batching changes only durability cost, not visibility between compiles or the cache's semantic authority.

### The prepared prelude {#the-prepared-prelude}

Cold builds and the playground use the standard library fingerprint to detect duplicate definitions. Native builds also use it for artifact identity and continuation tables. Computing the fingerprint requires checking and elaborating the entire library. Prism embeds the result in `src/driver/prepared_prelude.tsv` so a new process or worker can skip that work.

On a cache miss, Prism checks the embedded table against the library sources, front-end sources, compiler version, hash scheme and payload checksum. A stale or damaged table falls back to ordinary elaboration. Both paths write the same durable cache entries. The table contains digests only. Module checking still validates its dependencies.

Run `just prelude` after changing the front end or standard library. The command regenerates the table from source. `just artifacts-check` checks for drift. To compare against a fresh computation, set both `PRISM_PREPARED_PRELUDE=0` and `PRISM_COMPILER_CACHE=0`.

One cost-only layer remains under `--no-compiler-cache`: the embedded C runtime's translation units are prebuilt once per exact runtime profile, target, Clang identity, and flag vector. They contain no program Core or compiler-pass result, so reusing their byte-identical objects removes subprocess work without skipping compiler semantics; generated program objects and the final link still run from scratch. These hits and misses are deliberately excluded from compiler lineage and are exposed on the `cc.link` timing row instead.

This combines three prior disciplines rather than overloading one digest. Early cutoff follows rustc's red-green algorithm and Salsa: a dependent reruns only when a dependency's result changes, not merely its revision. Immutable content-addressed artifacts follow Nix, and normalized definition identity follows Unison. Prism's query families have separate versioned key schemas composed from the semantic inputs each phase actually observes: compiler and configuration identity, source and dependency identities, pass or lowering plans, reachability, ABI facts, and exact binder identity where rehydration requires it.[^bsalc]

Because worker count is not a semantic input, sequential and parallel schedules (`PRISM_QUERY_THREADS`) may visit ready queries in different orders but must converge on byte-identical artifacts. Results and worker failures are folded in input order; a worker panic becomes a structured internal compiler error after every scoped worker has been joined, never an unwind through the embedding caller. The query oracles compare dependency-layer checking and decisions across worker counts, then compare fresh, incremental, sequential, and parallel stores, including binaries, canonical observations, query bindings, object identities, and normalized whole-program/SCC LLVM structure. The scheduler is thereby held to the language's determinism contract from inside the compiler, as parity holds generated programs to it from outside.

[^bsalc]: The conditions under which a memoized, dependency-tracked build is order-independent, and therefore safe to cache and to parallelize, are formalized by Mokhov, Mitchell, and Peyton Jones, "Build Systems à la Carte" (ICFP 2018).

### 21.5 The Kont Envelope {#the-kont-envelope}

Where the store's codec serializes the compiler's own anonymous core (a `def`), a second codec serializes the interpreter's _runtime_ representation: the live continuation of a suspended program, so it can be written to a file, moved to another process, and resumed. This is the wire under [suspend and resume](spec.md#suspend-and-resume). The two codecs are distinct wires over distinct domains, but an operator (a `CoreOp`, `Builtin`, `FloatOp`, or `NegLane`) means the same thing in both, so its wire number is drawn from the one canonical home in `store::codec` rather than re-typed here.

The envelope is the same self-describing frame every Prism wire uses, read left to right, each header part checked before the next byte is touched:

```text
+------------+------+------------------+--------------------------------+
| scheme tag | kind |  bundle digest   |              body              |
+------------+------+------------------+--------------------------------+

scheme tag     length-prefixed "prism-core-hash-v2"; a foreign scheme is rejected first
kind           uvarint, WireKind::Kont
bundle digest  length-prefixed: the code identity of the program this continuation runs in
body           the machine snapshot below
```

The body is the whole interpreter machine frozen as data: the scalar registers (the `rand`/`srand` generator state so a resumed run continues the same stream, the current function name, the observation count, an optional exit code, and the [replay trace](spec.md#record-and-replay) recorded up to the cut so the prefix's world reads stay pinned across the resume), then one hash-consed **node table**, then the roots that point into it, the frame stack (bottom to top) and the pending state (mid-evaluation of a computation under an environment, or about to return a value).

The node table is what makes freezing a call stack tractable. Every recursive object the machine holds, across six domains (a runtime value, a lowered computation node, an atom, a stack frame, an environment, a handler record), is interned once into one shared table and referenced by index, and a child's index is always strictly below its parent's. The graph is acyclic by construction, decode is a single forward pass with no fixups, and an environment shared by twenty frames is stored once.

One canonical uvarint tag table (`TAGS`) spans all six domains, so encode and decode cannot drift. An index is untyped on the wire, and the builder validates each referent's tag against the domain it is used in, so a cross-domain reference in a hostile frame is rejected rather than misread.[^suspend-depth]

[^suspend-depth]: The frame stack itself is encoded iteratively, so the depth bound (`MAX_SUSPEND_DEPTH`, 256) limits nested runtime data (a cons-list, a tree) and the source-bounded computation depth, not the count of pending frames, which keeps both the recursive encoder and the recursive decoder inside the native stack.

Unlike the `def` wire, a binder here keeps its interned name, since the interpreter resolves variables by symbol through the environment rather than by de Bruijn distance; environment and handler-op orderings are canonicalized by name, because symbol ids are process-local. Code references resolve **reference-or-inline**: a call to a top-level definition rides as the callee's _name_ and is resolved at resume against the resumer's function table, whose identity the matching bundle digest guarantees, so same-bundle wire cost is the captured state alone; an inline lambda or thunk body travels inline.

Decoding is total on the same discipline as every other Prism wire: `decode_kont` never panics on hostile bytes.[^kont-decode-total] Encoding is fallible in the other direction: a value that cannot cross the suspend boundary (a graph nested past the suspendable depth, the fingerprint of a cycle or an unserializable capture) is refused by name at suspend time rather than written into a snapshot that would fail on the far side.

[^kont-decode-total]: Totality holds because every varint is byte-capped, every length is bounded, the scheme, kind, and bundle are checked before the body, child indices are range-checked against the already-parsed prefix, reconstruction runs against an expansion budget, and trailing bytes are rejected.

The field that matters is the bundle digest. It is not a checksum of the envelope bytes; it is the program's **namespace root**, the Merkle fold of the [content-addressed core](#content-addressed-core): `root` over `{"def " ++ sym -> H(sym)}` for every definition the program reaches, the standard library included. That digest is a name-independent, dependency-complete fingerprint of all the code the continuation could run.

A resumer recomputes the namespace root from its own copy of the program and refuses a snapshot whose digest differs. The kont envelope is therefore the content-addressed Merkle DAG applied to a live computation: because the code already has a canonical identity, a running computation over it can travel with a compact proof that the far side is the same program.

### 21.6 Source, Surface, and Core Identity {#three-identities}

A source file carries three identities, and keeping them apart is what lets a tool be honest about what it has actually proved. **Source identity** is the digest of the exact bytes, comments and formatting included, which the compiler embeds in every syntax artifact it emits. **Surface identity** is the canonical semantic surface tree with source positions erased: the identity of the tree the parser built, rather than of the text that produced it. **Core identity** is the content hash above, taken over the elaborated definition.

The standard library computes the first two from a syntax artifact and cannot compute the third from one. `Syntax.Identity` reads the embedded digest for source identity and renders the schema tag and item tree with every span stripped for surface identity, both pure functions of the artifact bytes; Core identity is absent from that module because it is not recoverable from syntax, needing resolution and elaboration that no syntax artifact carries. Given the elaborated subject instead, published as the [identity surface](#the-identity-surface), the standard library does recompute it, which is the whole point of the separation: the third identity costs a different artifact, not a different hash function. Each edit below moves exactly the identities it should:

| edit                                | source | surface | Core  |
| ----------------------------------- | ------ | ------- | ----- |
| rewriting a comment                 | moves  | holds   | holds |
| reflowing the same tokens           | moves  | holds   | holds |
| writing the same call as a pipeline | moves  | moves   | holds |
| changing a literal                  | moves  | moves   | moves |

The negative directions carry the weight. Equal Core identity does not require equal surface or source identity, so a tool that caches on a syntax digest is not caching on behavior. Equal source bytes do not imply equal Core identity either: the same text, under a different set of imported modules, elaborates to a different subject and computes a different answer. A syntax hash is evidence about text or about trees, never about what a program does.

## 22. The Package Manager {#package-manager}

The package manager is deliberately a synthesis, not a clone. It takes the fast command surface of Bun-style package UX, the Nix idea that installed code lives in an immutable content-addressed store, and the git idea that distribution can be hash-addressed and cheaply mirrored.

The Prism-specific move is the unit of identity. A package is not a tarball, a registry row, a checkout, or a semver range; it is the compiler's content-addressed Core/source bundle and the complete dependency closure reachable from that bundle, folded to one Merkle root. Names, tags, manifests, and indexes are mutable ways to find the root. The root is the package.

Distribution is therefore the content-addressed store carried across a network. A package's manifest carries its required name, version, authors, maintainers, and validated SPDX license identifier, plus optional descriptions, project URLs, and changelog, license, and readme file lists. This is catalog metadata, not build identity: the content hash remains authoritative. `prism check --licenses` reduces the transitive dependency graph to a sorted `package version - license` audit, reading a vendored dependency's rows from its bundles.

A project declares its dependencies in a `[dependencies]` table in the same manifest, in one of three forms: a `path` to a local directory, a `git` URL paired with an opaque tag, or a bare content-hash pin naming an exact definition graph. The three are the same `DepSource` the resolver consumes, differing only in how a name is turned into a root hash. Edits to the table go through a format-preserving manifest writer that rewrites only the dependency lines and leaves every comment, blank line, and untouched byte exactly where the author put it, so `prism pkg add` does not reformat a hand-maintained manifest.

All dependency spellings are explicit about where the eventual root hash comes from:

```toml
[dependencies]
geometry = { path = "../geometry" }
legacy_geometry = "../legacy-geometry"
crypto = "prism-core-hash-v2:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
http = { git = "github.com/prism-lang/http", version = "2.0" }
```

`path` is a local Prism project, with the bare string accepted as its shorthand unless it carries the `prism-core-hash-v2:` prefix. Path dependencies are editable source roots, not accountable artifacts: they are for local development and enter the compiler as explicit module search roots. The hash string is the fully explicit pin: no name lookup, no network resolution, and no version label. The `git` form is the human release surface; `version` is an opaque tag, not a range, and the signed package index maps the full package identity `(git URL, display name, tag)` to the exact source-bundle identity that enters the lockfile: origin, package name, artifact kind, hash scheme, and root.

A hash pin names a source bundle. A package bundle is a short text header followed by its module table: the hash scheme, the package's name, version and license, the standard library root it was made against, and one `dep` line for each pin it needs. `prism pkg vendor` writes bundles into a project's `vendor` directory as `<digest>.bundle`, and the resolver reads the `vendor` directory of the project and of each path dependency before the package store, rehashing the bytes wherever they came from. A bare module table with no header is still read; it names no package and answers to whatever name a manifest gives it.

The packages found by following the pins form a world that one pure function judges. It refuses, in this order, a cycle, a package wanted at two pins, a pin with nothing behind it, a bundle that holds another package, and a bundle made against another standard library. An accepted world comes back with every package after the ones it needs, which is the order its roots enter the module search path. The standard library carries the same judgment as `Project.Resolve` over `Data.Graph`, and a differential test holds the two to the same verdict in the same words.

Resolution is a Merkle-closure walk, not a version solver. Given a set of root hashes, `resolve_closure` reads each definition's stored frame and follows its dependency edges until the closure is complete, fetching any object it does not already hold. Every fetch crosses a `Transport` seam that re-hashes the received bytes and rejects a mismatch, so a definition is trusted because its content hashes to its address and for no other reason; a `DiskTransport` serves a local store and a `GitTransport` clones, pulls, and pushes a store held in a git repository by shelling to the system `git`.

The resolved closure is frozen into a v2 `prism.lock` whose header pins the lock format and whose Std and dependency rows carry both hash scheme and root hash. Its entries are terminal: a locked hash on a warm cache is never re-resolved, re-fetched, or re-verified, because a content hash cannot mean two things.

`prism pkg export` writes a project's closure back out as source text and a v2 `.namespace` manifest naming the hash scheme, artifact kind, and namespace root; consumers verify all three before trusting the projection. Its guarantee is source stability, the exported text round-trips through the parser, and it deliberately stops short of promising that re-ingesting that text reproduces the same store hashes.

Trust over that graph is a signed package-identity-to-root index and a local transparency log. A publish signs the `(origin, name, tag, hash scheme, artifact kind, root)` row of the index, through one of three interchangeable seams selected by [`PRISM_SIGN_MODE`](#environment-variables): an `ssh-keygen -Y sign` signature verified against an allowed-signers file, a `minisign` signature, or an explicit unsigned mode for a private store. Verification classifies each artifact `Ok`, `Unsigned`, or `Bad`.

Alongside the index a project keeps an append-only transparency log that verifies each entry as it is appended and assigns it a dense, monotonic sequence number. A package identity silently repointed at a different root leaves a detectable gap in the log after the fact rather than passing unnoticed. The verbs are `prism pkg init`, `add`, `why`, `export`, `publish`, `audit`, `check-world`, and `accept-usage`; they are tabulated with the rest of the surface under [commands](#commands).

## 23. Lineage {#build-lineage}

Every served artifact explains itself through one typed graph. The lineage subsystem defines a single format, `prism-lineage-graph-v1`, whose nodes are content-addressed inputs, capability observations, produced artifacts, and the verification edges between them; a node's identity is derived from its own digest, so the graph is content-addressed the same way Core is ([content-addressed core](#content-addressed-core)). Four variants ride that one format, `Variant::ProjectBuild`, `Variant::Run`, `Variant::Docs`, and the world resident's timeline, and they share one envelope, one renderer, one verifier, and one differ. A new kind of served thing becomes a new node family and a variant tag, not a new file format, a second explainer, or a parallel verifier.

The identity every variant records is computed in one place. `BuildIdentity` folds the compiler version, hash scheme, target, backend, optimizer surface, scheduler, behavior-affecting flags, and, for a native backend, the linker toolchain inputs, into the identity rows the sidecar carries. Every consumer that previously assembled those rows piecewise now derives them from this one computation, so a build sidecar, a run sidecar, and a docs manifest cannot disagree about what "the compiler that produced this" means.

A **project build** writes a `.prl` sidecar beside the emitted binary, naming the root request, the source namespace root, the Std root, every store-served package root, the `BuildIdentity` rows, emitted artifact digests, store cache hits when the store is enabled, and diagnostics. It records facts the explicit driver already knows, without introducing a second scheduler or cache protocol.

A **run** sidecar is the same graph over an executed program. `prism run PROGRAM --record run.replay --lineage run.prl` writes it beside the `.replay` trace it explains, naming the source/Std/package roots, the `BuildIdentity`, `argv`, each environment read, each input file by content digest, each file the run wrote, the stdout digest, and the trace digest. The trace's own file relation is recorded as an edge, so verification reads the graph rather than a filesystem convention. `--lineage` is gated on `--record` in the CLI definition, because a run sidecar's whole point is to explain a trace.

Those observations are backed by the **provenance event protocol**. Every capability the run performs, every `Console`/`FileSystem`/`Random`/`Env` operation, is recorded as an event carrying a canonical hash of its kind and its payload, and a variable-length value commits a content digest rather than raw bytes, so a hostile input cannot forge an event boundary by embedding a delimiter. The protocol's guarantee is asserted by test, not claimed: recording a run and replaying its trace produce identical event hashes, so the trace a sidecar explains is provably the trace the program performed. A mismatched replay names the failing event index and the operation it expected, rather than diverging silently.

Verification comes in the three strengths the variants need. `prism lineage verify SIDECAR` **rehashes**: it recomputes the digests the sidecar recorded and confirms they still match, cheap and offline. `--replay` **re-runs**: it replays the trace through the interpreter and re-checks the result, catching a divergence the recorded numbers alone could not. The world variant **verifies structurally**: a timeline's node ids are self-certifying, so `verify` confirms the graph is well-formed (its laws, states, and forks are consistent) and honestly reports that re-derivation of the cellular evolution is not implemented rather than claiming a re-execution it did not run. `prism lineage show` and `prism lineage why` render an explanation from any variant, and both work after the source files are gone, because every fact is in the graph. In a project, bare `prism diff` compares the `.pr` sources at Git `HEAD` with the working tree (including staged changes), reports the semantic delta, then prints only the changed definitions as a compact surface diff; `prism diff OLD NEW` still compares explicit source revisions. Over two `.prl` sidecars it reports preserved, moved, added, and removed digests by logical key, exiting nonzero when anything moved; sidecar content, not a filename convention, selects the lineage reader.

Why a query rebuilt and why it was reused come from the same fact model, not separate logs. `QueryFact` gives each decision a `QueryKind`, stable logical identity, ordered semantic inputs, optional output identity, outcome (`hit`, `miss`, `write`, or `cutoff`), and deterministic reasons. The six active families are module checking, SCC-local optimization, backend SCC codegen, closure planning, object emission, and linking. One `FactRecorder` collects them in canonical `(kind, identity)` order; the store's `decisions/query-facts` ledger persists previous and current `prism-query-fact-graph-v1` graphs for a workspace scope. The historical `effect` kind remains a readable wire tag for old ledgers, but the compiler no longer publishes it; an upgraded build retires a stale current effect fact to the previous side of the diff. Likewise, old `queries/effect-lowering-plan` and `queries/effect-lowering-result` directories are ignored and left inert, and are reclaimed by [`prism store gc`](#storage-reclamation) as unreferenced bindings. These facts explain cache decisions but never authorize reuse.

`prism lineage why-recompiled` runs the ordinary query path and prints the previous/current graph diff: `reused foo.bar`, or, for example, `recompiled backend-scc ...: ... changed`. If source has since disappeared, the persisted graphs can still explain the last recording. There is no instrumented shadow build or forward-only trace: the explanation is the same ordered input identity data from which query changes are diagnosed.[^native-cache-explain]

[^native-cache-explain]: `PRISM_EXPLAIN_CACHE` is the terse immediate stderr view of final and backend-IR cache status. `prism lineage why-recompiled` is the durable graph view across the six active query families and any historical kinds still present in an older ledger.

A passed verification can be **persisted as a certificate**. `prism lineage verify SIDECAR --certify out.cert` mints a digest-named certificate over the sidecar it verified, claiming `replay-verified` under `--replay` or `lineage-verified` otherwise. The certificate rides the store's existing certificate discipline ([verification caching](#verification-caching)): it shares the one claim number space parity certificates use, is addressed by the hash of its own envelope, and is checked by scheme, subject digest, and claim recognition. `prism lineage check-cert out.cert SIDECAR` rejects a certificate whose subject digest does not match the named sidecar, and a certificate carrying a claim the reader does not recognize is recognized-but-untrusted, reported unverifiable rather than honored, so a newer certificate read by an older build is neither trusted nor treated as corruption.

`prism docs` is the one **docs-manifest** writer. Alongside the rendered pages it emits `docs.prl`, the docs variant of the graph, naming the same roots and `BuildIdentity` a build carries, plus the generator format (`prism-docs-markdown-v1`), every page digest, and every doctest output hash. Regenerating under the same roots is byte-identical. `prism docs --verify-manifest` rehashes the committed pages and confirms the roots have not drifted, rejecting a stale page or a moved root by name; `prism pkg check-world` runs the same check as one of its per-package gates.

`prism pkg check-world [path]` applies the identity discipline to a whole package universe. It discovers package projects under `path` (default `packages/`), resolves each project's explicit Std and dependency roots, and reports the package set keyed by source-root digest, with a compatibility summary: all observed Std roots, compiler surfaces, packages grouped by declared name, store dependencies grouped by package identity, and problems such as duplicate package names with different source roots or one dependency identity resolving to multiple roots. `--strict` turns incompatibility into a nonzero CI gate. Each package now carries **per-package gates**, the build lineage, examples run through the compiler-owned runner, doctests, committed replay traces, and the docs manifest, each reporting `passed`, `failed`, or `not-run`. The `not-run` distinction is essential: a gate that does not apply says so rather than passing silently, so a green report never overstates what was checked. Each package also exposes a **public-API surface** of definition behavior hashes; given a prior report as `--baseline`, check-world names exactly which public definitions changed behavior, by digest and never by path, so an API break is reported as which definitions moved rather than which files were touched.

```console
$ prism pkg check-world packages
checked 1 package(s) in packages
validation: typecheck-only
  typecheck: passed
  doctests: not-run
  replay: not-run
  native: not-run
compatibility: compatible
  tzdb: prism-core-hash-v2:b9e853148727...
    gates: check=passed example=not-run doctests=passed replay=not-run docs=passed usage=passed root=passed dependency=passed
    stdlib: prism-core-hash-v2:ac8a7aa43202...
```

The useful invariant across all of this is that any served artifact, a binary, a run's output, a documentation set, a package universe, answers "which source root, Std root, package roots, compiler scheme, target, and flags produced you?" by digest, without reading ambient process state, and says whether it is internally coherent without implying gates it has not run.

## 24. Metaprogramming {#metaprogramming}

Prism has no macro system, and that is a considered omission rather than a gap waiting to be filled: I am, by temperament, allergic to metaprogramming, having been burned by Template Haskell and OCaml's metaprogramming fire and watched it trade a moment's convenience for code that no reader and no tool can follow. The honest status, in one sentence, is that doing it _well_ in a typed setting, weaving phase distinctions and Lisp-style hygienic macros into the type system so that generated code is as principled, type-safe, and legible as code written by hand, is still an open research problem rather than a solved one, and Prism is waiting for the right model instead of bolting on the wrong one. If anything, the [content-addressed core](#content-addressed-core) and the verified [differential oracle](#the-model-as-a-differential-oracle) are an unusually disciplined substrate to host such a thing once the design is clear. I am genuinely open to new ideas here: if you know a model that does this elegantly, [get in touch](https://www.stephendiehl.com/hire/). Until then it stays an open problem.

## 25. Open Compiler {#open-compiler}

Prism is becoming an **open compiler**: its syntax machinery is an ordinary, versioned Prism library rather than a facility available only behind the compiler executable.[^open-compiler] The `Syntax.*` modules expose source files and byte spans, tokens and trivia, an ordered semantic surface AST, structured diagnostics, parser entry points, resolved bodies, generic traversal, and byte-idempotent codecs for those artifacts. A Prism program can decode, inspect, parse, traverse, and re-emit syntax values under the same explicit-input determinism contract as the rest of the language. The Rust/LALRPOP parser remains the production authority while the Prism parser and its diagnostics complete parity.

The lossless document and the semantic AST are deliberately separate. Source tools need declaration order, comments, punctuation, layout events, and exact literal spelling; resolution, checking, and elaboration need a smaller tree that omits semantically irrelevant spelling. Keeping both representations makes format-preserving refactors and documentation tools ordinary library clients without leaking formatting accidents into the semantic pipeline.

The front end bootstraps through the same opening. A Prism-written lexer, interpolation scanner, layout pass, and parser families run beside the Rust/LALRPOP implementation and are diffed against its versioned artifacts across accepted, negative, generated, and hostile corpora. The self-parse harness exercises the Prism source itself, while Rust/LALRPOP remains the comparison implementation until the full front end and its diagnostics converge. The compiler selects the implementation from its pinned toolchain and standard-library root, so a project cannot change the language it is compiled with by shadowing a `Syntax` module.

Speed is an acceptance condition for that front end rather than a later optimization, because a reimplementation that is asymptotically worse than the oracle it shadows cannot become the oracle. Both layers are measured against Rust on a doubling ladder of input sizes per corpus class, reporting throughput, peak resident set, and the fitted slope of time against bytes; a size-dependent divergence is a hard failure, while a constant factor is a recorded cost. The measurement earned its keep immediately by finding a quadratic layout pass, which recounted the line number from byte zero once per token, and a raw layer that rebuilt and linearly scanned its spelling tables per token. Both are now linear.

The architecture has three explicit boundaries. The **base level** remains the fixed, verified pipeline described in this chapter. At the **meta level**, ordinary Prism modules play the useful role of metaobjects: they consume versioned source, AST, and eventually IR values and produce analyses, diagnostics, edits, or transformed values without privileged access to compiler state. **Intercession**, in which a metaobject intercepts a compiler decision, replaces a pass, or changes a target mapping, is deliberately absent from the initial design.

This provides white-box reuse: tools can use the real lexer, parser, representations, and printers, then add modular analyses and transformations without forking the compiler. Macros, quasiquotation, user-defined syntax, and arbitrary compilation hooks remain deliberately absent. A fully open Prism-in-Prism compiler is the long horizon: rebuilding the floor while standing on it is hard enough, and also extremely cool.

[^open-compiler]: The term comes from John Lamping, Gregor Kiczales, Luis H. Rodriguez Jr., and Erik Ruf, “An Architecture for an Open Compiler,” _Proceedings of the IMSA '92 Workshop on Reflection and Meta-level Architectures_, 1992, pp. 95–106.

## 26. Bootstrapping and Self-Hosting {#bootstrapping-and-self-hosting}

The reference compiler is written in Rust. A second compiler, written in Prism, compiles itself to a native fixed point. Rust is stage 0 and builds the Prism compiler's sources as stage 1. Stage 1 builds stage 2, and stage 2 builds stage 3. Stages 2 and 3 agree byte for byte at Typed Core, lowered Core, LLVM IR and the linked executable.

The Prism compiler is two programs. The frontend parses, checks and elaborates a project to Typed Core, then optimizes it and lowers effects. The driver inserts ownership operations, emits LLVM IR through the `llvm` package, and calls clang to link the C runtime. Both are built from the standard library's lexer, layout pass, parser families, syntax codecs and compiler-facing data structures.

The fixed point is a claim about the compiler's own sources, not the whole language. It is verified on macOS arm64 at clang `-O0`. The Rust compiler remains the reference: it ships as `prism`, defines the diagnostics, and is the oracle that every program compiled by the Prism compiler is compared against. Both compilers share the C runtime and clang.

At the endpoint, the compiler is an open compiler architecture: ordinary Prism modules expose the compiler as a standard-library surface, and the compiler can inspect, transform, and rebuild itself.

`prism bootstrap check FILE` runs the T1 checker from the `tc` package. Rust first accepts the program and exports `tc-input`, resolved syntax, surface syntax, and checker facts. Prism decodes those artifacts and independently infers the supported declaration subset, including polymorphic effect rows and handlers. Handler type arguments are lexical evidence: anonymous bodies and named private instances share one instantiation with their clauses, while clause bodies remain in the surrounding scope. `Data.Diff` locates the first fact that differs.

The checker compares bindings, schemes, constraints and dictionary evidence. A disagreement fails the command. Rust remains authoritative for instance bodies, resource claims, ownership and rejections.

Run `just tc-coverage` to compare every standard library and checker source. For modules that need their own namespace, use `prism bootstrap check --library-root lib/std lib/std/Arena.pr lib/std/Json.pr`. This includes private helpers. It writes one JSON report per file and exits nonzero on partial coverage, disagreement or a failed input.

Use `prism bootstrap check --native --json FILE...` to compile the Prism checker once for a batch and run each target in a fresh native process. The default runs the interpreter. Both modes use the same Rust evidence and report format. Native mode requires the native toolchain and passes large input artifacts through temporary files. With `--time-compile`, `checker_native_build` measures preparation and `shadow_native` includes file transfer, process startup, decoding and inference for one target. Batch several targets to amortize the build.

The following local checks exercise the native components without changing the compiler that accepts the program.

| Command                          | What it checks                                                                                                                                                                                                                     |
| -------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `just bootstrap-check`           | Builds the previous compiler from its pinned local release tag, then compiles the current syntax worker, checker and Core worker in a clean directory.                                                                             |
| `just bootstrap-build`           | Builds the syntax worker, feeds its verified layout streams for `Syntax.Lex`, `Syntax.Layout` and `Syntax.Parse` through the Rust parser, compares LLVM and links a second worker.                                                 |
| `just bootstrap-compare`         | Checks the build receipt and runs the rebuilt worker on its own frontend sources in reverse order. Both workers must reproduce Rust’s token and syntax artifacts byte for byte.                                                    |
| `just bootstrap-history`         | Repeats every available dump after two different warm-up programs and compares the results, including errors, on the sentinel corpus.                                                                                              |
| `just bootstrap-shadow --corpus` | Runs two fresh native worker sessions in opposite file orders. The worker receives source text and metadata, rebuilds tokens, trivia, layout and surface syntax, and returns the complete artifacts for byte comparison with Rust. |
| `just coreprobe`                 | Captures typed Core, checks dead bindings and literal branch choices in Prism, then verifies the edited tree and compares it after simplification and inlining.                                                                    |
| `just bootstrap-perf --qualify`  | Measures syntax, checker and Core workloads. The optional instruction check reports each raw lexer and layout workload separately. A successful measurement can still report a failed performance target.                          |

Run `just bootstrap-build` before `just bootstrap-compare`. The mixed build retains Rust trivia for reflection and uses the normal Rust resolver, checker, optimizer, emitter and linker. It checks LLVM text and worker outputs. Executable hashes identify each binary and can differ across links.

The compatibility check builds the pinned `v0.31.0` tag. Only the staged copy of `Tc.pr` derives `Plate` for `VTy` and imports `PlateTraverse` to supply `traverse_children`. The receipt identifies the adapter and the staged solver. Current builds derive `Traverse` directly. The Core worker uses the portable `ProbeWord` implementation on v0.31 and checks byte order with a multi-byte use index.

The worker checks require a Unix host. The JSON receipts under `target/` include input and binary digests. The instruction comparison requires a host whose system timer reports retired instructions. A missing measurement cannot qualify a component. The small-file rows include process startup and are unsuitable for deciding throughput.

Batch checks prepare and verify the checker once from isolated tool-package roots, then run each target with fresh evaluator and effect state. Project modules therefore cannot shadow the checker, and no target facts or mutable machine state leak into the next comparison.

The `prism-bootstrap-check-v2` report separates parity from coverage. Unsupported syntax reduces coverage and stays visible in `unsupported`. Compare the number of supported nodes as well as the verdict. The `prism-scheme-structural-v6` protocol compares type trees under paired type and row binders, including nested quantifiers, row arguments to data types and latent rows omitted from display. Printed schemes use first-use numbering for readability. Each fact lists the inference rules in tree order. The corpus test compares them with the Rust trace by node ID, omitting checking wrappers.

Two parsers exist today and that is not a permanent arrangement, so the terms under which one of them stops being maintained are written down before the question is live rather than after. Should parser authority move to the Prism implementation, the Rust/LALRPOP parser becomes a diverse comparison oracle for exactly one release and nothing else. Operationally that means the differential and self-parse gates keep running it, a grammar change lands in the Prism parser first and is mirrored into the oracle only so far as keeping the diff meaningful requires, and a divergence between the two is judged with the Prism parser as the authority and the oracle as the second opinion. The release after the transfer either deletes the oracle or records an explicit decision to keep paying for it, with the cost named. The one outcome ruled out in advance is drifting into maintaining two changing grammars because nobody chose, which is the failure this paragraph exists to prevent. A rollback path to the Rust parser stays available during the transition, and it is explicit and visible in the gates rather than a silent production fallback, because a fallback nobody can see is indistinguishable from the transfer not having happened.

This is also a whole-program compiler experiment in the spirit of Stalin and MLton. Rust sets a deliberately high performance bar. Prism sets a second bar by measuring how much shorter the compiler becomes when its own language and libraries express the implementation. The interesting result is the code delta between the Rust implementation and the Prism implementation. The fixed point makes that delta measurable. It does not retire the Rust compiler.

The project is a one-person hobby project built to explore language and compiler architecture. That makes the loop unusually direct: design a feature, use it in the compiler, then measure whether the compiler became clearer, smaller, or faster.

## 27. Command-Line Interface {#command-line-interface}

The `prism` binary is one executable with a handful of subcommands. With no subcommand, a bare path argument compiles that file or project and no argument at all opens the [interactive shell](#the-interactive-shell). This section tabulates the public surface defined by the command-line parser.

### 27.1 Commands {#commands}

The surface is nineteen top-level commands plus five noun groups (`exec`, `lineage`, `patch`, `pkg`, `store`), each group collecting the verbs that share a subject.

#### Top-level

The everyday commands: build, run, check, format, inspect, index, document, compare, explain.

| Command                              | What it does                                                        |
| ------------------------------------ | ------------------------------------------------------------------- |
| `prism`                              | Start the interactive shell.                                        |
| `prism PROGRAM`                      | Compile a source file to a native binary.                           |
| `prism <dir>` / `prism <manifest>`   | Compile a project.                                                  |
| `prism build [path]`                 | Compile the enclosing project.                                      |
| `prism run [PROGRAM]`                | Run a source file or the enclosing project.                         |
| `prism check [PROGRAM]`              | Type-check a source file or the enclosing project.                  |
| `prism search TYPE`                  | Search available interfaces for values matching a type.             |
| `prism synth [PROGRAM] --at-hole N`  | Generate expressions for a named typed hole.                        |
| `prism bootstrap check PROGRAM`      | Check a program with the bootstrap checker.                         |
| `prism verify PROGRAM`               | Verify function contracts with an SMT solver.                       |
| `prism test [path] [FILTER]`         | Discover and run tests in a source file or project.                 |
| `prism fmt [paths..]`                | Format Prism source files.                                          |
| `prism lint [paths..]`               | Judge source files against the house style rules.                   |
| `prism dump <phase> PROGRAM`         | Print a compiler pipeline artifact.                                 |
| `prism docs [path]`                  | Generate API documentation.                                         |
| `prism index [path]`                 | Write or compare code-index artifacts for the definition viewer.    |
| `prism diff [<old> <new>]`           | Show semantic differences between source revisions or lineage data. |
| `prism report PROGRAM`               | Print every compiler pipeline phase for a program.                  |
| `prism explain CODE`                 | Explain a diagnostic code.                                          |
| `prism why-output ARTIFACT [OUTPUT]` | Explain how a built artifact or output was produced.                |
| `prism clean [path]`                 | Remove a project's build artifacts.                                 |
| `prism repl`                         | Start the interactive shell.                                        |

`prism lint` uses the nearest manifest for each source file: the `lints` of a `prism.pr`, or in a `prism.toml`,

```toml
[lints.prism]
L0203 = "allow"
L0202 = "warn"
L0109 = "deny"
```

`allow` counts suppressed findings, `warn` reports them without failing, and `deny` fails the command (the default). Local `-- lint: allow(...)` and `-- lint: allow-file(...)` directives still take precedence. `--advisory` keeps findings nonfatal. Unknown rule codes and levels are errors.

Test compilation has an explicit production-neutral boundary. Production mode removes `test fn` declarations before module interfaces, Core identities, and backend artifacts are taken; test mode retains them, validates the restricted signature and effect world, and builds a deterministic manifest whose logical ids, Core digests, and dependency-closure digests are independent of discovery order. The runner synthesizes one private entry point per selected test and evaluates each in a fresh interpreter world, classifying normal return, `fail`, fault, unhandled effect, explicit exit, and harness failure without allowing state or captured output to leak between cases.

The project-shaped diff keeps the source view intentionally smaller than a file patch. It names each definition whose own behavior changed and shows only its old and new surface forms; unchanged files, surrounding declarations, and the dependent definitions whose own source did not move are omitted. The `-` rows are red and `+` rows green on an interactive terminal, with no ANSI escapes when output is redirected.

```console
$ prism diff
diff: 2 changed, 0 added, 0 removed, 95 unchanged
  ~ europe_london  a7a093434a3fa41e -> 2f10d6906e3fcb96
  ~ utc  7c2ae112ad1a57be -> 88caf0b8780e1e01
cone: 1 affected (find_zone)
surface:
  europe_london
    - fn europe_london() : Zone = Zone { name = "Europe/London", offset_minutes = 0 }
    + fn europe_london() : Zone = Zone { name = "Europe/London", offset_minutes = 1 }
  utc
    - fn utc() : Zone = Zone { name = "UTC", offset_minutes = 0 }
    + fn utc() : Zone = Zone { name = "UTC", offset_minutes = 4 }
```

#### `prism patch`: digest-pinned semantic edits

**Semantic patches** are code changes described at the intent level rather than as exact line-by-line edits. They target checked semantic identities and let the compiler derive and judge the textual and behavioral consequences.

Semantic patches let an agent propose one complete top-level declaration without granting it an unjudged source-file write. `fetch` returns the canonical surface term, its current Core identity, and the whole namespace root; `impact` returns the transitive importer cone; `create` packages a replacement as a content-addressed `prism-patch-v1` artifact pinned to both the definition and that namespace. `submit` (an alias of `apply`) compiles the replacement, emits a structured judgment with base/result namespace roots, and stages it in the content store without changing the source. `commit` rechecks the source, namespace, and byte-identical judgment before an atomic rename; `discard` clears the staged ref.

The language-level contract and rationale behind this boundary are specified under [semantic patches](./spec.md#semantic-patches).

```console
$ prism patch fetch PROGRAM increment > fetched.json
$ prism patch impact PROGRAM prism-core-hash-v2:8cf0... > impact.json
$ prism patch create PROGRAM prism-core-hash-v2:8cf0... REPLACEMENT > patch.json
$ prism patch submit PROGRAM patch.json > judgment.json
$ prism patch behavior PROGRAM patch.json corpus.json > behavior.json
$ prism patch commit PROGRAM
```

The judge reports the definition's before/after Core hashes, whole namespace roots, structural shape, effect and interface deltas, and importer cone. Tier 0 is an exact replacement, tier 1 changes the surface term without changing Core identity, and tier 2 changes Core while preserving the definition shape, effects, grade, and public module interface. Stale namespaces or targets, malformed artifacts, checker failures, and interface-moving edits produce content-addressed versioned JSON refusals rather than partial writes. The optional `claimed_delta` field is carried as reserved, unjudged metadata.

`patch behavior` runs the old and replacement programs through the unoptimized interpreter oracle for every case in an explicit `prism-patch-behavior-corpus-v1`. A source corpus file contains `format` and a nonempty, uniquely named `cases` array; each case supplies `stdin` and `args`. The resulting `prism-patch-behavior-v1` receipt records both namespace roots, the patch judgment, corpus digest, old/new trace digests, and either `equivalent-on-corpus` or the first exact divergent observation. The relation is scoped to that corpus, never universal equivalence. This first version refuses ambient file, environment, store, process, clock, and probe operations before execution; stdin, argv, deterministic random, faults, exits, and captured console output are supported.

`prism patch serve PROGRAM` accepts one `prism-patch-protocol-v1` request per line. Its `fetch`, `impact`, `create`, `submit`, `behavior`, `commit`, and `discard` verbs use the same request payloads and return the same response payloads as the corresponding CLI commands. A reference client exercises this interface through a child process; no editor or MCP transport is required.

The server retains interned names until it exits. After a session adds one million symbol identities, the server flushes the current response, writes a restart notice to stderr and exits. Start a new process for the next request. The limit applies between requests, so a single large request can exceed it.

#### `prism exec`: recorded and suspended execution

Verbs over a run as a value: replay a trace, cut a running program into a snapshot, resume one, step through a recording.

| Command                                 | What it does                                      |
| --------------------------------------- | ------------------------------------------------- |
| `prism exec replay PROGRAM <trace>`     | Replay a recorded program execution.              |
| `prism exec steps PROGRAM [--json]`     | Show each observation and its execution step.     |
| `prism exec suspend PROGRAM`            | Pause execution and save its continuation.        |
| `prism exec resume PROGRAM <snap.kont>` | Resume a saved continuation.                      |
| `prism exec debug PROGRAM <trace>`      | Debug a recording with forward and reverse steps. |

#### `prism lineage`: explaining artifacts

New sidecars use `.prl`. Readers also accept `.plineage` and prefer `.prl` when discovering a sidecar beside an artifact.

Verbs over a `.prl` sidecar ([lineage](#build-lineage)): render it, interrogate it, verify it, certify a verification.

| Command                                     | What it does                                      |
| ------------------------------------------- | ------------------------------------------------- |
| `prism lineage why-recompiled [PROGRAM]`    | Explain why compiler work was reused or repeated. |
| `prism lineage show <file> [--json]`        | Show and explain a lineage sidecar.               |
| `prism lineage why <sidecar> <output>`      | Explain why an output exists.                     |
| `prism lineage verify <sidecar> [--replay]` | Verify a lineage sidecar.                         |
| `prism lineage check-cert <cert> <sidecar>` | Verify a certificate against its sidecar.         |

#### `prism pkg`: the package manager

Verbs over projects and the package universe ([the package manager](#package-manager)).

| Command                                            | What it does                                   |
| -------------------------------------------------- | ---------------------------------------------- |
| `prism pkg init`                                   | Create a project.                              |
| `prism pkg add <dep>`                              | Add a dependency.                              |
| `prism pkg why <name>`                             | Explain why a definition is included.          |
| `prism pkg export <path>`                          | Export a package as source.                    |
| `prism pkg publish <path> --tag <tag>`             | Publish a signed package version.              |
| `prism pkg audit`                                  | Verify the package index and transparency log. |
| `prism pkg check-world [path] [--json] [--strict]` | Check compatibility across a package universe. |
| `prism pkg accept-usage [path]`                    | Update a package's usage summary.              |

#### `prism store`: the content-addressed store

Verbs over content-addressed code identity ([the store](#content-addressed-core)).

| Command                                   | What it does                              |
| ----------------------------------------- | ----------------------------------------- |
| `prism store wire PROGRAM [--accept]`     | Manage stable migration goldens.          |
| `prism store attest PROGRAM`              | Verify reproducible compilation.          |
| `prism store query <kind> <name> PROGRAM` | Query the definition graph.               |
| `prism store lock PROGRAM [--accept]`     | Manage a program's stable migration lock. |
| `prism store gc [--days N] [--dry-run]`   | Reclaim unreferenced cache entries.       |

### 27.2 Flags {#flags}

Optimizer, effect-lowering, query, and compiler-diagnostic controls are global because they affect multiple commands; output and operation-specific flags belong to the command shown. `-h`/`--help` works on the binary and every subcommand, and `-V`/`--version` on the binary.

| Flag                             | Applies to               | Default                        | Meaning                                                                                                                                                                                                                                                                                                       |
| -------------------------------- | ------------------------ | ------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `-o`, `--out <PATH>`             | bare build, `build`      | source stem, or `target/<pkg>` | Output path for the compiled binary.                                                                                                                                                                                                                                                                          |
| `--mlir`                         | bare build, `build`      | off (LLVM)                     | Lower through the MLIR backend instead of the textual LLVM emitter (requires the `mlir` build feature).                                                                                                                                                                                                       |
| `--watch`                        | `build`, `check`, `test` | off                            | Keep the compiler session resident and rerun the verb when the watched sources change: a project's manifest, lock, and source roots, or a single file's own directory. Under `build --verbose` it also prints unit/Merkle impact and rebuild timing.                                                          |
| `-O`, `--opt [LEVEL]`            | global                   | `1` (bare `-O` is `2`)         | Core optimizer level (`0`/`1`/`2`); see [optimization levels](#optimization-levels).                                                                                                                                                                                                                          |
| `--passes <SPEC>`                | global                   | unset                          | Run an explicit ordered pass list, overriding `-O` (mutually exclusive); see [controlling the pipeline](#explicit-pass-lists).                                                                                                                                                                                |
| `--no-<pass>`                    | global                   | off                            | Remove one pass from the pipeline: `--no-fuse`, `--no-erase-newtypes`, `--no-specialize`, `--no-ho-spec`, `--no-simplify`, `--no-inline`, `--no-cse`; see [controlling the pipeline](#explicit-pass-lists).                                                                                                   |
| `--fuse`                         | global                   | on only at `-O2`               | Force whole-program pull-sequence fusion below `-O2`; `--no-fuse` takes precedence.                                                                                                                                                                                                                           |
| `--backend-opt <LEVEL>`          | global                   | `2`                            | Native LLVM-backend opt level: `0`, `1`, `2`, `3`, or `s`/`z` for size. The default path hands it to Clang; direct-object mode selects the corresponding in-process LLVM pipeline. Distinct from `-O`, which tunes Prism's Core optimizer.                                                                    |
| `--direct-object`                | global                   | off                            | Development native path: optimize and lower LLVM bitcode to objects inside Prism, omit ThinLTO, and retain one `cc` invocation for the final platform link. Pair with `--backend-opt 0` for minimum build latency; release builds retain ThinLTO by default.                                                  |
| `--scheduler <POLICY>`           | global                   | `cooperative`                  | Select the default scheduler policy: `cooperative` (FIFO) or `lifo`.                                                                                                                                                                                                                                          |
| `--core-lint`                    | global                   | off                            | Run Core Lint between optimizer passes.                                                                                                                                                                                                                                                                       |
| `--verify-opt`                   | global                   | off                            | Check the behavior of supported definitions before and after each late pass.                                                                                                                                                                                                                                  |
| `--opt-stats`                    | global                   | off                            | Print per-pass rewrite counts to stderr.                                                                                                                                                                                                                                                                      |
| `--compiler-stats`               | global                   | off                            | Print compiler-query hit, miss, and write counts.                                                                                                                                                                                                                                                             |
| `--explain-cache`                | global                   | off                            | Print immediate native artifact-cache decisions after a build.                                                                                                                                                                                                                                                |
| `--query-threads <N>`            | global                   | host parallelism, capped at 8  | Set the positive worker count for independent compiler queries; result collection remains deterministic.                                                                                                                                                                                                      |
| `--verbose`                      | global                   | off, or `PRISM_VERBOSE=1`      | Show affected units, Merkle changes, cache decisions and timing during `build --watch`.                                                                                                                                                                                                                       |
| `--no-compiler-cache`            | global                   | off                            | Disable persistent semantic compiler artifacts for a from-scratch build; invariant, toolchain-keyed C runtime objects remain a cost-only prebuild layer.                                                                                                                                                      |
| `--dump-core <SINK>`             | global                   | unset                          | Dump Core after each pass to `stdout`, `stderr`, or a directory.                                                                                                                                                                                                                                              |
| `--time-compile`                 | compiling commands       | off, or `PRISM_TIME_COMPILE=1` | Emit one tab-separated timing row per compiler phase on stderr: phase, wall time, abbreviated input artifact key, cache status, output key and counts where they exist. Native `cc.link` rows separate in-process LLVM object emissions from compiler probes, runtime-object compilation, and the final link. |
| `--warn-dupes[=LEVEL]`           | global                   | off                            | Report (`warn`) or reject (`strict`) user definitions with equal behavior hashes; bare `--warn-dupes` means `warn`.                                                                                                                                                                                           |
| `--warn-stdlib-dupes[=LEVEL]`    | global                   | `warn`                         | Report or reject standard-library reimplementations; `off` silences the diagnostic.                                                                                                                                                                                                                           |
| `--warn-prelude-capture[=LEVEL]` | global                   | `warn`                         | Report or reject a definition taking a name the prelude already opened; `off` silences the diagnostic.                                                                                                                                                                                                        |
| `--no-warn-shadowing`            | global                   | off                            | Silence name shadowing warnings. The equivalent project setting is `warn-shadowing = false`.                                                                                                                                                                                                                  |
| `--deny-warnings`                | global                   | off                            | Fail a compile that reports any warning; `PRISM_DENY_WARNINGS=1` does the same. The warnings still print, and the compile ends in an error that counts them.                                                                                                                                                  |
| `-h`, `--help`                   | binary, all commands     |                                | Print help.                                                                                                                                                                                                                                                                                                   |
| `-V`, `--version`                | binary                   |                                | Print the version.                                                                                                                                                                                                                                                                                            |

The same compiler controls can be set in a project's `[flags]` table with kebab-case names. Built-in defaults are overlaid by the manifest (the `flags` of a `prism.pr`), then `PRISM_*` environment variables, then explicit CLI flags; unknown manifest keys and invalid values are rejected.

### 27.3 Dump Phases {#dump-phases}

`prism dump <phase> PROGRAM` prints one intermediate form. The optimizer flags above apply, so `dump core` reflects the selected `-O` level.

| `<phase>`               | Output                                                                                                                      |
| ----------------------- | --------------------------------------------------------------------------------------------------------------------------- |
| `tokens`                | The token stream after lexing and layout.                                                                                   |
| `syntax-tokens`         | Versioned JSON containing source, raw and post-layout token streams, and trivia.                                            |
| `ast`                   | The surface AST.                                                                                                            |
| `surface-syntax`        | The ordered semantic surface AST as versioned, source-embedding JSON.                                                       |
| `syntax-diagnostics`    | Every lex or parse refusal as versioned JSON, or the empty list on acceptance; refusal is the payload, so it never fails.   |
| `types`                 | Each definition's inferred type and effect row.                                                                             |
| `typespans`             | Versioned JSON ranges with each pointable subterm's canonical type and explicit effect row.                                 |
| `occurrences`           | Versioned JSON ranges pairing each written name with the definition it resolves to (see [the code index](#code-index)).     |
| `hir`                   | The [checked HIR](#the-checked-hir) fixture: per-declaration schemes and per-node checker facts as versioned JSON.          |
| `interface`             | The entry module's checked interface (exported schemes, digests) as JSON, the importer-cutoff artifact.                     |
| `module-graph`          | The module dependency graph as JSON, the shape the incremental query walks.                                                 |
| `tc-input`              | The resolved declaration interface consumed by the checker, as versioned JSON.                                              |
| `resolved-syntax`       | Each user function's resolved Core-phase body as a node-id-carrying tree, the traversable companion to `tc-facts`.          |
| `tc-facts`              | The checker's principal schemes, effect rows, resolutions, evidence, and node facts, as versioned JSON.                     |
| `elab-input`            | One versioned envelope composing `tc-input` and `tc-facts` for elaboration.                                                 |
| `verify`                | The module's logical declarations and contract summaries, without invoking a solver.                                        |
| `smt`                   | Canonical SMT queries for postconditions and termination-ranking obligations.                                               |
| `totality`              | Per-function checked, assumed, or pending totality status.                                                                  |
| `core`                  | The CBPV / ANF core after elaboration and the optimizer.                                                                    |
| `dupes`                 | Groups of distinct definitions sharing one behavior hash, one line per clone group.                                         |
| `optimizer-facts`       | The versioned [optimizer fact sheet](#optimizer-fact-domain): per-definition sizes, call counts, callees, and result facts. |
| `core-json`             | The core as a JSON tree the Lean model reads (the [differential oracle](#the-model-as-a-differential-oracle)).              |
| `core-identity`         | The [identity surface](#the-identity-surface): the exact pre-optimizer core, metadata, groups, and dependency hashes.       |
| `core-hash`             | A [content-addressed hash](#content-addressed-core) of each definition's elaborated core.                                   |
| `native-kont-table`     | The deterministic native-symbol-to-definition-hash table embedded into native LLVM builds.                                  |
| `native-kont-state-map` | The versioned native state map for entry ABI-word slots embedded into native LLVM builds.                                   |
| `fbip`                  | Core after reference-count insertion and in-place reuse.                                                                    |
| `lowered`               | Core after [effect lowering](#effect-lowering) (handlers and operations removed).                                           |
| `tier`                  | The [effect-lowering](#effect-lowering) strategy the program's handlers compile to.                                         |
| `effect-plan`           | The reachability, escape, and purity facts used to choose the effect-lowering strategy.                                     |
| `tier-explain`          | Effect and capture facts for each reachable definition, with a call path where available.                                   |
| `captures`              | Closure-capture facts, each classified portable, nonportable, or unknown for a move across a suspend boundary.              |
| `usage-summary`         | A per-definition table of allocation, `fip`/`fbip`, borrow, and effect-row facts, committable as a golden.                  |
| `usage-summary-md`      | The same usage facts as a markdown pipe table, the projection `prism pkg check-world`'s usage gate compares.                |
| `usage-summary-json`    | The same usage facts as a JSON object, for tooling that consumes the summary programmatically.                              |
| `shape`                 | The structural shape digest of each datatype, effect, and class.                                                            |
| `stdlib-hash`           | The standard library's Merkle root ([content-addressed core](#content-addressed-core)).                                     |
| `prepared-prelude`      | The standard library's fingerprint table as the binary embeds it ([prepared prelude](#the-prepared-prelude)).               |
| `namespace`             | The versioned definition-layer export, wrapped in the wire envelope header.                                                 |
| `llvm`                  | The emitted LLVM IR.                                                                                                        |
| `mlir`                  | The emitted textual MLIR (requires the `mlir` build feature).                                                               |

`dump effect-plan` reports the strategy, operation reachability, escaped computations and captured thunks. A `pure` program needs no further effect translation after preparation. The `state-fusion` label includes direct calls, threaded state and reified continuations. If the builder must retry with every operation represented by cells, a `cells-only` row explains why the first construction stopped. A handler that uses cells from the outset needs no retry. Verification failure stops compilation and reports the first violation, including its location and the conflicting types or rows for a mismatch.

Each `suspension` line in `dump effect-plan` names a prepared function and gives the reason for its classification.

- `NonSuspending` means the paths stay inline. A handler can resume directly and still qualify. This says nothing about termination.
- `MaySuspend` means a continuation is captured or used as data, or an outstanding operation has a possible saving handler in the program. A particular run may never park.
- `Unknown` means the answer depends on an opaque call or a handler supplied by the caller.

For lifetime review, treat both `MaySuspend` and `Unknown` as potential waits. Keep the resource alive until the wait completes or cancellation finishes. These lines are diagnostic only. They do not change type checking, lowering or scheduling.

`dump tier-explain` renders these facts in words for each definition, with a call path from the entry point where available.

`dump captures` lists the bindings and scoped operations used by each closure. A top-level function travels as a content-addressed code reference. A local mutable cell or handler instance needs its owning scope. For captured data the dump uses the same constructor summaries as `@ portable`. A required capture must have positive evidence. The dump can instead explain an unknown result.

`prism dump type-properties FILE` lists declarations in name order. It lists parameter variance in declaration order and reports deep immutability, reachable mutable cells, closures, scoped references, structural portability and support in the suspension codec. For `type Box = Box(() -> Int)`, the closure field is certain and portability is unknown. Both the dump and E6060 give the reason `Box → field 0 → function environment unknown`.

For a generic datatype, `all(a, b)` means both stored arguments must satisfy the property. `any(a, b)` means either can introduce the indicated kind of value. Phantom arguments contribute no storage. Recursive groups start with no known hazards and accumulate evidence from every constructor until the summaries stop changing. Opaque declarations, including imported `Frozen`, keep their fields private. An explicit `deriving (Portable)` exports the checked storage requirements for capture and suspension. The interface carries positional dependencies and variance. Field names and diagnostic paths stay out of this encoding. Dependent checks use the interface digest, so a changed contract invalidates earlier decisions. Arrays have value semantics and inherit their element requirements. A suspension still needs its own live environment and cleanup checks. These summaries do not establish a Wire instance or permission to leave a scope.

`dump usage-summary` prints one tab-separated line per definition, name-sorted, of the usage facts the compiler already holds: the `@ noalloc` allocation certificate, the `fip`/`fbip` discipline, the per-parameter borrow mask (`b` for a borrowed parameter, `-` for an owned one), and the checked effect row. A header names the format version and the whole-program [lowering tier](#effect-lowering); the tier is a whole-program cost decision, so it heads the table rather than repeating on every line. The table is scoped to the program's own definitions, the entry file plus the modules its own source directories serve, so an imported library's rows never appear and a committed summary drifts only when the program's own source changes. Every fact is read from its canonical source and none is recomputed.

The same facts project three ways: `usage-summary` is the tab-separated form above, `usage-summary-md` renders them as an aligned markdown pipe table (cells escape `|`, so a row-polymorphic tail like `{X | e}` cannot break the table, and the alignment matches the repository formatter so a committed file is stable under it), and `usage-summary-json` emits one JSON object for tooling. A package may commit the markdown projection as `usage-summary.md` at its root; `prism pkg check-world` regenerates it and reports drift as the `usage` gate, naming the first differing line. `prism pkg accept-usage <pkg>` writes that golden, creating it the first time and reseating a drifted one with the same byte-stable regeneration, the same accept discipline as the effect inventory and the wire format goldens. The gate is report-only by default: drift is printed but excluded from `--strict` failure, so packages can adopt the golden incrementally, and a package that commits no summary reports the gate as missing rather than failing. `--strict-usage` opts a CI lane in, promoting usage drift to a strict failure while a missing summary stays non-fatal, since missing means not opted in rather than wrong. In the `--json` report the gate carries its evidence: `usage` (`missing`, `passed`, `failed`), `usage_drift` naming the first differing line with expected and actual, `usage_format` naming the artifact format the golden is compared under (`usage-summary-md`), and `usage_tier`, the whole-program lowering tier that heads the summary, present only when a summary was regenerated. The tier is deliberately a single whole-program scalar, the same fact the summary's header states; per-definition rows carry no tier, so the JSON claims none.

### 27.4 Environment Variables {#environment-variables}

These are read by the compiler at build time. They select toolchain inputs, cache policy, deterministic query scheduling, or diagnostic and opt-out behavior.

| Variable                     | Effect                                                                                                                                                                                                                                                                       |
| ---------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `PRISM_CC`                   | C compiler used to assemble and link the runtime (default `clang`).                                                                                                                                                                                                          |
| `PRISM_CC_FLAGS`             | Extra flags passed to the C compiler (e.g. `-march=native`, `-g`, `-DPRISM_RT_DEBUG`).                                                                                                                                                                                       |
| `PRISM_BACKEND_OPT`          | LLVM-backend opt level (same values as `--backend-opt`); the flag wins when both are set.                                                                                                                                                                                    |
| `PRISM_DIRECT_OBJECT`        | `1` selects in-process LLVM object emission and a non-LTO final platform link; off by default.                                                                                                                                                                               |
| `PRISM_OPT_LEVEL`            | Core optimizer level used when `-O` is not passed (same values as `-O`).                                                                                                                                                                                                     |
| `PRISM_SCHEDULER`            | Default cooperative scheduler policy, `cooperative`/`fifo` or `lifo`; overridden by `--scheduler`.                                                                                                                                                                           |
| `PRISM_ERASURES`             | `0` disables local variable and loop-control erasure before effect lowering.                                                                                                                                                                                                 |
| `PRISM_EFFECT_ROUTE`         | Restrict effect lowering to one construction: `auto` (default), `selective`, or `cells`, which reifies every operation and skips state specialization. Output is identical on every route; only cost changes.                                                                |
| `PRISM_PASS_FUEL`            | Limit Core passes and lowering steps. Required conversions still run at zero. Use `scripts/bisect-passes.py FILE [EXPECTED]` with a release build to find the first divergent step.                                                                                          |
| `PRISM_THREAD_NONTAIL`       | By default the compiler can thread work after a resumption as an answer transformer. Set to `0` to disable this rewrite.                                                                                                                                                     |
| `PRISM_NATIVE_KONT_FRAMES`   | If set, add frame-preservation flags to native builds so experimental native-kont frame capture is less optimizer-dependent; off by default.                                                                                                                                 |
| `PRISM_NO_SPECIALIZE`        | If set, skip the dictionary-specialization pass.                                                                                                                                                                                                                             |
| `PRISM_NO_HO_SPEC`           | If set, skip higher-order constant-callable specialization without disabling dictionary specialization.                                                                                                                                                                      |
| `PRISM_FUSE`                 | Boolean override that forces whole-program pull-sequence fusion below `-O2`; `--no-fuse` still disables it.                                                                                                                                                                  |
| `PRISM_BORROW_INFER`         | Infer borrow masks for provably pure functions at reference-count insertion, loaning read-only arguments instead of retain/release pairs; on by default, `0` leaves only declared annotations.                                                                               |
| `PRISM_CORE_LINT`            | If set, run Core Lint (IR well-formedness) between every optimizer pass.                                                                                                                                                                                                     |
| `PRISM_RT_CHECKS`            | If set, compile the C runtime with `-DPRISM_RT_DEBUG` (cell-validity backstop); off by default so release builds stay zero-overhead.                                                                                                                                         |
| `PRISM_OPT_STATS`            | If set, print per-pass optimizer telemetry to stderr.                                                                                                                                                                                                                        |
| `PRISM_DUMP_CORE`            | Dump Core before and after each pass to `stdout`, `stderr`, or the named directory.                                                                                                                                                                                          |
| `PRISM_DUMP_TC_TRACE`        | Append one JSON line per inference rule the whole-program checker applies (node, rule, mode, type, effect row) to the named file.                                                                                                                                            |
| `PRISM_COMPILER_CACHE`       | Byte-identical semantic compiler-query reuse; on by default, set to `0` for a from-scratch compiler build. Invariant C runtime objects retain their separate cost-only prebuild cache.                                                                                       |
| `PRISM_PREPARED_PRELUDE`     | Use the embedded standard library fingerprint on a cache miss. Set to `0` to bypass the embedded table.                                                                                                                                                                      |
| `PRISM_COMPILER_STATS`       | If set, print command-scoped compiler-query hit, miss, and write counts.                                                                                                                                                                                                     |
| `PRISM_EXPLAIN_CACHE`        | If set, print the final and backend-IR query decisions after a native build.                                                                                                                                                                                                 |
| `PRISM_QUERY_THREADS`        | Positive worker count for independent compiler queries (default: host parallelism, capped at 8); collection and artifacts remain deterministic.                                                                                                                              |
| `PRISM_SCC_BACKEND`          | `0` forces the whole-program backend oracle instead of SCC recomposition; on by default and semantically unobservable.                                                                                                                                                       |
| `PRISM_TIME_COMPILE`         | Boolean environment equivalent of `--time-compile`; off by default.                                                                                                                                                                                                          |
| `PRISM_QUIET`                | Silence the non-fatal fallback / matcher-drift warnings on stderr.                                                                                                                                                                                                           |
| `PRISM_VERBOSE`              | Enable verbose watch reports, as with `--verbose`. Off by default.                                                                                                                                                                                                           |
| `PRISM_MDBOOK_STRICT`        | Make the mdBook preprocessor fail when a checked Prism block does not type-check.                                                                                                                                                                                            |
| `PRISM_STORE`                | Enable the opt-in definition [content-addressed store](#the-on-disk-store); distinct from the compiler query cache.                                                                                                                                                          |
| `PRISM_STORE_PATH`           | Where the store's object and metadata layers live (resolved through `store::resolve_store_path`).                                                                                                                                                                            |
| `PRISM_TOOL_PACKAGES_ROOT`   | Load the compiler-owned Prism tool packages from this `packages/` directory while developing them; installs use the sources embedded in the binary. A developer input, never read from the checked project, so a project cannot choose the checker or linter that judges it. |
| `PRISM_SOLVER_TIMEOUT_MS`    | Positive per-obligation wall-clock timeout for the external contract solver, in milliseconds.                                                                                                                                                                                |
| `PRISM_SIGN_MODE`            | Package-index signing seam: `ssh` (default), `minisign`, or explicit `unsigned` development mode.                                                                                                                                                                            |
| `PRISM_SIGN_KEY`             | Signing key path used by package publishing; required in `ssh` and `minisign` modes.                                                                                                                                                                                         |
| `PRISM_SIGN_IDENTITY`        | Signer principal recorded in and checked against the package-index signature.                                                                                                                                                                                                |
| `PRISM_SIGN_ALLOWED_SIGNERS` | OpenSSH allowed-signers file or minisign public key used to audit a signed package index.                                                                                                                                                                                    |
| `PRISM_WARN_DUPES`           | Own-definition duplicate severity: `off` (default), `warn`, or `strict`.                                                                                                                                                                                                     |
| `PRISM_WARN_STDLIB_DUPES`    | Standard-library reimplementation severity: `warn` (default), `strict`, or `off`.                                                                                                                                                                                            |
| `PRISM_WARN_PRELUDE_CAPTURE` | Prelude name capture severity: `warn` (default), `strict`, or `off`.                                                                                                                                                                                                         |
| `PRISM_DENY_WARNINGS`        | Fail a compile that reports any warning, as with `--deny-warnings`. Off by default.                                                                                                                                                                                          |
| `LLVM_SYS_221_PREFIX`        | Where the LLVM 22 dev libraries live, for linking the compiler itself (a build-of-`prism` setting).                                                                                                                                                                          |

A second set is read at runtime by the generated program, for the instrumentation the test gates assert. They print to stderr and never change output.

| Variable              | Effect                                                                                                           |
| --------------------- | ---------------------------------------------------------------------------------------------------------------- |
| `PRISM_CHECK_LEAKS`   | At exit, report any heap cell allocated but not freed (the deterministic leak gate the parity oracle asserts).   |
| `PRISM_ALLOC_STATS`   | Report the total number of runtime cell allocations, and the bytes those cells cost.                             |
| `PRISM_REUSE_STATS`   | Print how many constructor allocations were satisfied by in-place FBIP reuse.                                    |
| `PRISM_EFFOP_STATS`   | Print the number of `EOp` cells allocated (zero on the fully fused path).                                        |
| `PRISM_PROMOTE_STATS` | Report what escaping a region cost: cells promoted, edges that reused a copy, and the promotion walk's own size. |
| `PRISM_DRIVE_STATS`   | Print native effect-driver statistics.                                                                           |
| `PRISM_PROBES`        | Enable named `probe` blocks from a comma-separated allow-list, or `*` for every probe.                           |

The runtime also has two compile-time switches. `-DPRISM_RT_DEBUG` inserts a structural validity check at every cell dereference (non-null, aligned, positive refcount, in-bounds field), aborting with a diagnostic instead of corrupting memory; the canonical way to turn it on is `PRISM_RT_CHECKS` (which adds the define to the `cc` invocation), and `PRISM_CC_FLAGS=-DPRISM_RT_DEBUG` also works. It is off by default so release builds and the parity oracle stay byte-identical and zero-overhead; it is the always-available structural backstop for builds where ASan/UBSan are unavailable. The `mimalloc` cargo feature routes the runtime's allocations through mimalloc.

### 27.5 REPL Commands {#repl-commands}

Inside the shell, input beginning with `:` is a command; anything else is an expression or declaration to evaluate. The full command set, the `:set` toggles, and the multi-line block syntax are documented under [the interactive shell](#the-interactive-shell).

### 27.6 Typed-Hole Workflow {#typed-hole-workflow}

A [typed hole](./spec.md#typed-holes) is a named expression placeholder written `?name`. The checker infers what must fit there from the surrounding program. Normal checking and every code-generation path reject unresolved holes; the commands here are explicit development tools.

#### Querying a Hole {#at-hole}

`prism check FILE --at-hole` retains holes while checking and reports each expected type, permitted effect row, and ranked in-scope candidate set. Other type errors remain errors.

```console
$ prism check widget.pr --at-hole
?answer at widget.pr:5:29
  expected   Widget
  effects    {}
  candidates 1
    base : Widget (exact)
  in scope   340 bindings
```

Exact candidates have the expected type without instantiation. Compatible candidates are more general values that fit by ordinary subsumption. Text output prints at most twelve, exact matches first; `--json` lists all candidates, and the reported count always names the full set.

Positions refer to the user's file rather than the prepended prelude. A hole inside the prelude is identified as such and has no user-file position.

#### Filling a Hole {#fill}

`--fill` rewrites a hole only when exactly one in-scope binding has the expected type. It never synthesizes an expression, applies a constructor, selects a merely compatible value, or chooses among several exact matches.

```console
$ prism check widget.pr --at-hole --fill
?answer at widget.pr:5:29
  expected   Widget
  effects    {}
  candidates 1
    base : Widget (exact)
  in scope   340 bindings
filled ?answer -> base
```

Unfilled holes report whether no exact candidate exists, several are ambiguous, or the hole belongs to the prelude. Edits are applied from right to left and the result is checked again. A failed verification restores the original bytes. Because filling edits one file, project inputs are refused.

#### Synthesizing a Hole {#synth-hole}

`prism synth FILE --at-hole answer` searches for expressions, not only names. It uses in-scope values, literals, bounded applications, constructors, and lambdas. The checker rechecks every result in the original program.

```console
$ prism synth widget.pr --at-hole answer --depth 2 --limit 5
?answer at widget.pr:5:29 : Widget
  make_widget(size)
  Widget(size)
```

`--depth` defaults to two and is capped at six. `--limit` defaults to ten and is capped at one hundred. Search order is deterministic. The command does not edit source or add imports.

`prism search TYPE` uses the same subsumption relation over checked interfaces. It searches the active project, its packages, and the standard library, including unimported modules in a project.

```console
$ prism search '(String) -> Bool' --limit 3
fs_file_exists : (String) -> Bool  [stdlib:Base]
Control.Validate.refute : forall e a. (e) -> a  [stdlib:Control.Validate]
Syntax.Lex.lex_incomplete : (String) -> Bool  [stdlib:Syntax.Lex]
```

Use `--in PATH` outside an enclosing project. Search and synthesis both support stable JSON output.

#### JSON and Deferred Execution {#hole-json}

`--json` emits one array whose entries include the hole name and span, expected type and effects, in-scope bindings, ranked candidates, and the same fill verdict `--fill` would apply. Tooling can therefore preview every proposed edit without changing the file.

`prism run --defer-holes FILE` and REPL `:set +h` permit holes through the interpreter. Reaching one produces a deterministic fault containing its name and span, also recorded as the terminal observation-trace event. An execution path that never reaches the hole behaves normally. Deferral never selects a candidate or relaxes another type error.

## 28. Diagnostics {#diagnostics}

A diagnostic is a value, not a string. Every error the compiler can produce is a variant of a structured catalogue, each variant owning one stable `E`-code; the rendered message is payload, never the discriminator a caller or renderer matches on. A code is permanent once assigned, so a diagnostic can be looked up years later, scripted against, and searched, and a message can be reworded freely without breaking anything that keyed on the code.

The philosophy is that an error message is the interface the language presents at the moment of failure, and it owes the user three things. First, **the site**: every diagnostic carries a span and renders a source ribbon pointing at the offending characters, and a type error raised while checking a definition names its enclosing frame (`in \`main\`: unbound variable 'MkCelsius'`), so an error deep in an application still says whose body it fired in. Second, **the cause in the program's own vocabulary**: the unknown constructor by name, the two rows that failed to unify, the arity that did not match, not the internal state of the checker. Third, **the remedy where one is mechanical**: an unknown name close to a name in scope gets a "did you mean" hint (Damerau-Levenshtein distance with a threshold that scales with the name's length, so a long name tolerates a proportionally larger typo without matching wild guesses), and a removed or re-spelled construct gets a migration error that states the new spelling outright rather than a generic parse failure, so an upgrade is a series of pointed instructions instead of an archaeology project.

The suggestion machinery is one implementation the whole compiler routes through, so an unknown class, type, field, variable, effect operation, module, or pass name is matched the same way. The distance is Damerau-Levenshtein, counting an adjacent transposition as a single edit, so `flie` is one slip from `file` rather than two. The budget is one edit for a name of three characters or fewer, where two edits would reach most of the namespace, and two edits for anything longer. Up to three candidates are named, closest first with ties broken alphabetically, because a tie is exactly where picking one is most likely to pick wrong: `countr` yields ``did you mean `count` or `counter`?``. An exact match is never offered, since a candidate identical to the unknown name is a scoping bug rather than a typo, and a hint the checker cannot make honestly is omitted rather than widened.

Codes are banded by the phase and domain that owns them, walking the pipeline in order:

| band    | domain                                                 |
| ------- | ------------------------------------------------------ |
| `E1xxx` | types and unification                                  |
| `E2xxx` | scope and unbound names                                |
| `E3xxx` | classes, instances, and coherence                      |
| `E4xxx` | patterns and matching                                  |
| `E5xxx` | effects, handlers, and usage contracts                 |
| `E6xxx` | declarations and desugaring                            |
| `E70xx` | lexing                                                 |
| `E71xx` | parsing                                                |
| `E72xx` | module, project, and package resolution                |
| `E74xx` | codegen, documentation, formatting, dump, verification |
| `E75xx` | runtime evaluation, replay, and the debugger           |
| `E76xx` | file and process IO                                    |
| `E9xxx` | internal compiler errors                               |

The `E1xxx` through `E6xxx` bands are the type checker's structured catalogue, keyed by what the user wrote; the `E7xxx` bands are the phase errors that cross the compiler's API boundary, keyed by which subsystem failed. `E9999` is the internal-invariant band: a condition the compiler believed impossible, rendered with an apology and a request to report it, because an internal error is a compiler bug by definition. Warnings ride the same channel with the same discipline (a deprecation names the definition, the suggestion, and the use site) but never stop a build: by the determinism contract a warning is a diagnostic, not a semantic.

### 28.1 Explaining a Code {#explaining-a-code}

A code in a message is a handle, and `prism explain CODE` is what it opens. The page is the same four parts for every code: the code and a one-line title, prose saying what the compiler saw and why it is an error, a minimal program that reproduces it, and the fix. The example is indented four spaces so it can be pasted straight into a file, and the last line always begins `Fix:`, so the remedy is findable without reading the page.

```console
$ prism explain E1002
E1002: too many type arguments

A type constructor was applied to more arguments than it declares
parameters. `Option` takes one parameter, so `Option(Int, Bool)` supplies
one too many. The arity comes from the `type` declaration, so this is a
disagreement between the annotation and that declaration.

Example:

    fn f(x : Option(Int, Bool)) : Int =
      0

Fix: Drop the extra arguments, or nest them in a type that does take them, such as a tuple.
```

A code is usually copied off a terminal, where it may have lost its prefix or its case, so `E1002`, `e1002`, and `1002` all name the same page. Anything that is not four digits is not a code and is refused as unknown rather than silently missing, and the refusal restates the spelling: codes are `Ennnn`, as printed at the head of a diagnostic. The REPL exposes the same pages as `:explain Ennnn`, so a code read off an interactive error is looked up without leaving the session.

Coverage is not aspirational. A test pins that every code assigned in the two diagnostic catalogues has an entry here, and that no entry names a code the compiler no longer emits, so adding a diagnostic without its page fails the build, and deleting one leaves no orphan prose behind.

## 29. Prism as a Library {#prism-as-a-library}

The `prism` crate is usable as a compiler library when you want the language machinery without the CLI wrapper. The high-level entry points are: `prism::check(src)` type-checks a Rust `&str` and returns the inferred declarations, `prism::interpret(src)` runs it in the tree-walking interpreter with output captured in the returned `eval::Run`, and `prism::build_at(src, base, out)` / `prism::build_on(src, roots, out, cfg)` compile native binaries when the `native` feature is enabled. For live IO, use `prism::interpret_io_on(src, roots, out_sink, input, cfg)` or `prism::interpret_io_on_with_args` so stdin, stdout, argv, scheduler, optimizer level, and effect-lowering flags are all explicit values rather than ambient CLI state. For inspection, `prism::dump_on(phase, src, roots, cfg)`, `prism::core_of(src)`, `prism::core_ir(src)`, `prism::emit_ir(src)`, `prism::namespace_root(src, roots)`, and `prism::shape_digests_of(src)` are the same surfaces the command line uses.

Underneath that surface the tree is a Cargo workspace, split bottom-up so a consumer can depend on the layer it needs instead of the whole compiler. `prism-common` holds the substrate every other layer shares: interned symbols, digests, the byte primitives, and the SCC and fixpoint machinery. `prism-syntax` holds keywords, canonical names, diagnostics, the lexer, the grammar, the AST, and the formatter. `prism-core` holds `DynFlags`, the type language, CBPV Core, and the typed passes over it. `prism-native` holds LLVM and MLIR emission and the C runtime build. `prism-store` holds the content-addressed disk store and `prism-lineage` the provenance graph and its queries. The root `prism` crate keeps the driver, the checker, the elaboration bridges, the interpreter, the CLI, and the WebAssembly entry points, and re-exports every moved module at its former `crate::` path, so the split is invisible to code written against the paths named in this chapter.

The smallest embedding is just a string:

```rust,ignore
let src = prism::with_prelude("fn main() = print(1 + 2)");
let checked = prism::check(&src)?;
let run = prism::interpret(&src)?;
assert_eq!(run.term, "3");
```

For projects or custom module sources, pass explicit roots instead of relying on the current directory: `prism::default_roots(base)` gives the normal single-file search path, while `prism::project_roots`, `prism::project_roots_with_std`, and `prism::project_roots_with_packages_and_std` are the project/package forms. The important rule is the same identity rule the CLI follows: module roots, Std roots, package roots, stores, lockfiles, and behavior-affecting flags are inputs to the driver call, not hidden globals.

A different front end should target the same `syntax::ast::Program<Surface>` or go lower and produce `core::Core` directly. The ordinary route is `lex::lex` / `parse::parse`, module resolution through `resolve::resolve_modules_in`, desugaring through `syntax::desugar::desugar`, typechecking through the driver (`check_on`) or the internal checker, and elaboration through `core::elaborate` into Core. If you produce Core yourself, you have taken responsibility for the invariants the front end usually proves: names are resolved, types and effects are coherent, builtins are used with the right arity, and the Core is well-formed enough for optimization, effect lowering, reference counting, interpretation, and codegen.

The tool that checks those invariants is Core Lint, exported as `prism::core::lint_core`. It is stage-aware: a `PassStage` argument says where in the pipeline the Core sits, because the two families of node have opposite legality across the effect-lowering seam. Effect nodes (`Do`, `Handle`, `Mask`) are legal only before lowering, and the reference-counting and local-cell nodes (`Dup`, `Drop`, `WithReuse`, `Reuse`, `RefNew`/`RefGet`/`RefSet`) are legal only after it. Lint at `PassStage::PreLowering` on Core you assembled or transformed by hand and it rejects any runtime node that leaked in early; lint at `PassStage::Late` on lowered Core and it rejects any effect node lowering should have erased. It also checks scoping (every free variable resolves to a parameter or a top-level function) and reuse-token linearity (no token spent twice on one path). A violation comes back as `Err(Vec<String>)`, one message per problem, attributed to the offending function.

```rust,ignore
use prism::core::{lint_core, Comp, Core, CoreFn, PassStage, Value};
use prism::sym::Sym;

// fn main = return 42
let prog = Core {
    fns: vec![CoreFn {
        name: Sym::new("main"),
        params: vec![],
        body: Comp::Return(Value::Int(42)),
        dict_arity: 0,
    }],
};
assert!(lint_core(&prog, PassStage::PreLowering).is_ok());
```

This snippet mirrors the runnable doctest on `prism::core::lint_core`, which CI compiles and runs under `cargo test --doc`. That doctest, including the companion case where a pre-lowering lint rejects a stray runtime node, is the tested source of truth; the block here cannot drift from it silently.

To read Core back out, the pretty printers are exported from `prism::core`. `pp_core_pretty` renders a whole program in the indented, one-bind-per-line notation `dump core` prints; `pp_core` renders the same program in the compact single-line form the snapshot tests pin; `pp_comp` renders a single computation and `pp_value` a single value. They are the same functions the `dump` surfaces call, so Core you produced or rewrote prints in exactly the notation the rest of the toolchain reads.

A different backend should start from Core, not from the surface language. The easiest pattern is the shared emitter, which walks lowered Core once and delegates instruction spelling to the `Isa` trait, with LLVM and MLIR as the two current instances. For an out-of-tree target, implement the public `prism::codegen::Isa` interface and pass it with the lowered Core and constructor table to `prism::codegen::emit_with_isa`; the associated `Buf`, `IntOp`, `Cmp`, `FloatBinOp`, and `FloatIntrinsic` types are exported from the same module. If the target can share Prism's runtime representation, implement the small instruction vocabulary (`load`, `store`, `call`, `switch`, `ret`, merge blocks, tail calls, and the primitive arithmetic/float operations) and let the existing Core walk keep evaluation order, reference counting, handler lowering, and FBIP reuse centralized. If it cannot share that representation, treat `core::Core` as the semantic contract and write a backend that re-proves the same byte-parity obligations the LLVM path is held to.

In other words: the library API is quite usable and the compiler internals are fairly modular, so it should be easy to hack on if you feel so inclined to do something weird.

## 30. The Code Index {#code-index}

`prism index` writes a deterministic JSON view of a codebase for browsers, review tools, and agents. It indexes every listed module, not only definitions reachable from the program entry point. The result is a projection of facts the compiler already computes, so it shares names, types, effects, dependencies, documentation, and identity with the build rather than running a separate analysis.

Each definition records its canonical name, kind, source, documentation, signature, effect row, claims, and the content address appropriate to that kind. Constructors, effect operations, and class methods are recorded as searchable members of their owning declarations. The artifact also contains the relationships needed for navigation: `calls`, `uses-type`, `performs`, `handles`, `instance-of`, and `tests`. Edges may point outside the indexed unit, and the test layer records whether tests were included, absent, or unavailable because test elaboration failed.

Definitions are addressed rather than identified by file and line. Source ranges remain useful for rendering, but content addresses let tools align revisions across formatting, file moves, and local renames. This is the main architectural goal of the index: review and navigation state should follow the code's identity instead of being discarded whenever its location changes.

Identical inputs produce byte-identical artifacts. `prism index --check` can therefore gate a committed index in CI. Source text is embedded by default so a consumer does not need the working tree; `--no-source` omits it when the consumer already has the files.

```console
$ prism index --stdlib --out target/stdlib-index.json
wrote target/stdlib-index.json (44 modules, 1372 definitions, 3886 edges)
```

### 30.1 The Viewer {#code-viewer}

The [code viewer](https://sdiehl.github.io/prism/viewer/) is the first consumer. It searches modules, definitions, declaration members, and source text, then opens definitions as a working set of cards instead of replacing the current view. This follows the working-set approach explored by [Bragdon et al. (2010)](bibliography.md#bragdon-2010).

A card shows the definition's signature, documentation, source, address, claims, effect row, tests, and relations in both directions. Compiler-produced occurrence rows make names in the body navigable, and type spans provide hover types for parameters, locals, and pattern binders. Collecting those hover types instruments the checker, so the index takes them on a separate pass and grafts them onto a definition checked the ordinary way: the addresses an index publishes are exactly the ones [`dump stdlib-hash`](#dump-phases) reports, because a fact that exists to be displayed is never allowed to reach a hash. Signatures and bodies use syntax-highlighting spans produced by Prism's lexer. Compiler primitives and references outside the artifact are labelled rather than presented as broken links.

The viewer loads an index directly, including one supplied with `?src=<url>`, and does not run the compiler or load the WebAssembly build. This keeps it useful for private or independently generated indexes as well as the published standard-library index.

### 30.2 Revisions {#index-revisions}

`prism index --diff` compares two artifacts using both source and content identity. It classifies definitions as unchanged, cosmetic, changed, moved, or in the dependency cone. The cone category separates definitions whose own source is unchanged but whose address moved because a dependency changed. An unambiguous rename is reported as a move rather than as a deletion and addition.

```console
$ prism index --diff before.json after.json
1 changed, 0 added, 0 removed, 0 moved, 3 in the cone, 0 cosmetic, 1 unchanged
  Changed   Lib.base
```

The artifact carries both revisions of every definition that moved, and the edges one revision has and the other does not, so a consumer holding the new index recovers the old dependency graph exactly without a second index.

The viewer accepts the older artifact through `?diff=<url>` and shows every field of a changed definition as a diff against the other revision: the body line by line with the words that moved marked inside an edited line, the signature, effect row and docstring the same way, the claims, visibility and deprecation tags as what left and what arrived, and each relation row (callers, calls, tests, uses, members) as the set it was against the set it is. The status line names which fields moved. A page-wide control lays the pairs out split (old beside new) or unified (old above new), remembered across visits, and any card can choose its own layout. Authored changes lead the review; cosmetic and dependency-cone changes remain available without overwhelming the primary diff.

### 30.3 Review State and Questions {#review-state}

The viewer stores read marks and notes locally against definition addresses. When the code changes, it can distinguish a reformat from an authored edit or a dependency change and ask for attention only when the recorded identity warrants it.

The index can also assemble a context packet for a selected set of definitions, including source, types, effects, callers, tests, and a budgeted transitive call closure. There is no question-answering interface for packets today. The longer-term goal is to let review tools and agents ask questions over explicit compiler facts without turning the index into another compiler database or embedding model-specific behavior in the artifact.

### 30.4 Occurrences {#occurrences}

`prism dump occurrences` exports the source ranges of resolved names with their canonical targets. Read forward, the rows provide go-to-definition; grouped by target, they provide find-references. They are collected by the renamer that decides what each name means, so a local shadowing a definition is never mistaken for it and unqualified imports resolve to canonical names. Local bindings (parameters, `let` and `var` binders, pattern variables, handler and comprehension binders) are rows too: the binder and each of its uses carry a `local` field holding the binder's offset, so grouping on it finds a local's references and the row starting there is its definition. A `defs` table sits beside the rows: each top-level definition, constructor, effect operation, and class method, with the module and range where its name is written, under the same canonical name a reference's `target` carries. A target with no entry is a builtin, which has no source.

The index combines these rows with type spans and declaration-member data to make rendered code navigable. The export remains intentionally narrower than a full syntax tree: it records the name positions the compiler can identify precisely and leaves broader source constructs to the ordinary syntax artifacts.

## 31. Warranty {#warranty}

Prism is released under the vanilla [MIT License](https://github.com/sdiehl/prism/blob/main/LICENSE). Which in lawyer speak is essentially, do whatever the fuck you like. Fork it, sell it, embed it in a toaster, put it in a spaceship. Whatever.

What MIT also means, in the traditional all-caps liturgy, is that the software is provided "as is", without warranty of any kind. Do take that clause seriously here. If you have downloaded software written by some random compiler nerd in London and you are expecting it to be production-ready, bug-free, or in any sense safe to put under real money, you must be truly, magnificently mad.

This is an experiment. The entire premise is to see how far one person can push modern language design as a hobby: principal effect inference, content-addressed everything, a Lean model checking the compiler against itself, running continuations you can freeze to bytes and move between same-origin browser contexts, incremental computation you can pause in the middle of and warm back up across a restart, six effect-lowering strategies that are supposed to be observationally identical and deterministic. The fun stuffz. It is one dude with a family, some late evenings, and an unreasonable amount of love for functional programming. It compiles. It even runs. Whether it should be anywhere near your infrastructure is a question the license already answered, in capital letters, and I am inclined to agree with it.

If it breaks, you get to keep both pieces, and you are welcome to return it for a full refund of the purchase price. If it works, that is frankly as much a surprise to me as it is to you. Enjoy responsibly.
