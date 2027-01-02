# The Prism Compiler {#the-prism-compiler}

This is a tour of the compiler that builds `prism`, starting with the text you type and ending with the executable you run. The compiler is itself a fairly substantial Prism program, so at some point on the tour we'll have to explain where we got the compiler to compile it.

## 0. Design Principles {#design-principles}

Fifteen ideas keep turning up in the compiler. Here they are in one place.

0. **The World is an Effect.** The unfortunate existence of reality intrudes on our pure functional fun, so the best we can do is constrain the world's heterogeneous effects and categorize them in a principled way. Prism makes that compromise explicit: effect rows delimit the world's authority, totality evidence says whether a computation comes back, traces pin what crossed the boundary, content hashes name the program and the artifacts that emerged, and lineage records the causal path between them. Once every intrusion from the real world is typed, pinned, or named, the result is finally _truly_ pure. And finally then our programs can safely never be run. [^p-accountability]
1. **Determinism is the contract.** Every observable behavior of a compiled program is a pure function of the source and the pinned input trace. The effect-lowering strategy, the optimization level, the backend, the scheduler, and the compiler's own prior workload are cost decisions and must be unobservable. Replay, content addressing, and cross-backend attestation are corollaries of this one theorem, not features beside it.[^p-determinism]
2. **One semantic pipeline, whole-program.** Modules are checked independently for incrementality, but they compose into one merged program before the middle end, so specialization, effect strategy, closure planning, and reachability range over everything at once. Module artifacts join the whole-program path. They never route around it.[^p-wholeprogram]
3. **Make the next decision explicit.** A use of a name has to find its binder. An overloaded call has to pick an instance. Put each answer in the tree that the next pass reads. A spelling is a particularly bad place to hide the answer.[^p-representations]
4. **The core is call-by-push-value in A-normal form.** Values and computations are syntactically distinct, so every effect operation, allocation, and evaluation-order decision sits in a distinguished position. This is what makes the middle-end passes tractable and is where the language's meaning and its content-addressed identity are fixed.[^p-cbpv]
5. **The checker decides and elaboration transcribes.** Inference records types, effects and the evidence for overloaded calls. Elaboration turns that evidence into arguments.[^p-checker]
6. **Check the output.** You can write a perfectly sensible inliner and still get variable capture wrong. Check scope, types and effects on the Core it produces, then check the invariants of each later representation separately.[^p-verify]
7. **Effect lowering preserves observations.** One typed pass can erase local handlers, thread evidence and state, or represent resumptions as continuation cells. The source and pinned input trace determine all observable behavior. Differential tests check that the representation preserves this contract.[^p-effects]
8. **Memory is garbage-free reference counting with reuse.** Ownership is inserted as explicit dup/drop operations, verified balanced on every path, and matching allocations reuse cells in place, so functional updates compile to mutation without a tracing collector.[^p-perceus]
9. **Give a definition a name that survives an edit elsewhere.** A content address lets the compiler tell what changed. A check receipt records which answers are still good.[^p-content]
10. **Make the backends check one another.** Interpret typed Core and run the generated code on the same inputs. If the two answers differ, we have a lovely small question to ask the compiler.[^p-backends]
11. **The store remembers.** Throwing away the cache should cost you time. It should never buy you a different answer.
12. **Every guarantee names its witness.** A phase type, an independent verifier, an interpreter comparison, a Lean theorem, a solver receipt, a digest, and a replay certificate establish different things. Every claim says which witness supports it, what that witness checked, and what remains trusted. No claim is allowed to grow stronger in the retelling.
13. **Every dependency is data.** A row tells us which bits of the world the program can touch. A trace records what it saw. A content address names the definition we ran, and a lineage graph lets us work backwards from an artifact to the inputs that produced it.[^p-no-ambient]
14. **The compiler should be fun to hack on.** If it is not fun, what is the point? Prism does not need to be useful or do anything in particular. It just needs to be fun.

[^p-accountability]: "Effect" in this principle is the broad semantic sense, not a claim that determinism and termination are surface row labels. Prism realizes the account through separate mechanisms: the effect row bounds permitted authority, totality analysis records what is known about return, the trace fixes actual external observations, deterministic semantics relates those inputs to one result, hashes name exact content, and lineage records the claimed relation and whatever validation or replay evidence was actually obtained. A digest alone does not prove behavior. Each part is weaker alone, and lineage must say honestly when an edge was recorded, rehashed, structurally checked, or replay-verified.

[^p-determinism]: The oracle discipline is differential testing ([McKeeman, 1998](bibliography.md#mckeeman-1998)). The replay-as-contract stance is shared with record-and-replay debuggers such as rr and with deterministic-simulation testing as practiced by FoundationDB.

[^p-wholeprogram]: Whole-program compilation as the semantic baseline follows MLton ([Weeks, 2006](bibliography.md#weeks-2006)) and Stalin, Prism's two direct compiler precursors. The join of separately checked modules into one optimized program deliberately trades separate codegen for cross-module truth.

[^p-representations]: See [checked HIR](#the-checked-hir) for what survives inference and [elaboration](#elaboration) for how those facts become code.

[^p-cbpv]: Call-by-push-value is Levy's calculus ([Levy, 2004](bibliography.md#levy-2004)). A-normal form is from [Flanagan et al. (1993)](bibliography.md#flanagan-1993).

[^p-checker]: Bidirectional higher-rank inference follows [Dunfield & Krishnaswami (2013)](bibliography.md#dunfield-krishnaswami-2013), with local type inference tracing to [Pierce & Turner (2000)](bibliography.md#pierce-turner-2000). Principal row-typed effects follow Koka ([Leijen, 2017](bibliography.md#leijen-2017)). Type classes compile by dictionary passing ([Peterson & Jones, 1993](bibliography.md#peterson-jones-1993)). Pattern matches compile to decision trees ([Maranget, 2008](bibliography.md#maranget-2008)).

[^p-verify]: The lint lineage is GHC's Core Lint. The verify-each-output stance is translation validation ([Pnueli, Siegel & Singerman, 1998](bibliography.md#pnueli-1998), [Necula, 2000](bibliography.md#necula-2000)).

[^p-effects]: Algebraic effects and handlers descend from [Plotkin & Pretnar (2009)](bibliography.md#plotkin-pretnar-2009). Prism combines evidence passing ([Xie et al. (2020)](bibliography.md#xie-2020), [Xie & Leijen (2021)](bibliography.md#xie-leijen-2021)) with explicit continuation queues ([Kiselyov & Ishii, 2015](bibliography.md#kiselyov-ishii-2015)).

[^p-perceus]: Garbage-free reference counting with reuse is Perceus ([Reinking et al., 2021](bibliography.md#reinking-2021)), with frame-limited reuse ([Lorenzen & Leijen, 2022](bibliography.md#lorenzen-leijen-2022)). The in-place discipline continues in FP^2 ([Lorenzen, Leijen & Swierstra, 2023](bibliography.md#lorenzen-fp2-2023)). The destination-passing tail lowering is tail recursion modulo cons ([Bour, Clément & Scherer, 2021](bibliography.md#bour-clement-scherer-2021)).

[^p-content]: Content-addressed definition identity is Unison's founding idea. The demand-driven query graph with early cutoff follows the incremental architecture of rustc's query system and Salsa, and the immutable content-addressed store echoes Nix.

[^p-backends]: See [LLVM](bibliography.md#lattner-adve-2004) for the intermediate language and [verification](#verification) for how the comparisons work.

[^p-no-ambient]: A definition's “behavior hash” is the digest of its canonical elaborated Core and semantic metadata, not a proof that extensionally equivalent programs share a hash. Replay likewise requires a recorded trace. The principle is that an influence cannot remain unnamed while still being covered by Prism's guarantee, not that reality has ceased to contain surprises.

## 1. Architecture {#architecture}

Suppose you write `println(inc(41))`. By the time we get to the machine there had better be an addition somewhere, unless we've already done it. Where did the overloaded `+` go? Why does `inc` get to return an integer directly when some other function has to stop halfway through and ask a handler what to do? Those questions have different answers at different points in the compiler.

### Phases {#phases}

The command you run is a single executable. Inside it, `Compiler` handles the command line and the driver chooses the work to do. `Main` handles frontend requests. The two can talk in process. The same requests can go to a separate worker when bootstrapping or inspecting a build. You don't need a second installation sitting beside `prism`.

| Question                                  | Where to look                                                                                                                         |
| ----------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------- |
| What did I write?                         | `Frontend.Lexer` and `Frontend.Parser` turn source into a tree with spans.                                                            |
| Which definition does that name refer to? | `Frontend.Resolve` follows imports. `Infer.Project` builds scopes and checks groups of mutually dependent declarations.               |
| What does the expression mean?            | `Infer.HIR` pairs the resolved expressions with the checker's answers. `Elaborate` makes calls, dictionaries and effects explicit.    |
| What can we simplify?                     | `Driver.Native` chooses the Core passes and checks the resulting program.                                                             |
| Where can execution stop and resume?      | `Lower.Analysis` and `Lower.Convention` choose a calling convention. `Lower.Drive` runs the general case.                             |
| Who owns this value?                      | `Ownership.Pipeline` inserts transfers and checks the balance.                                                                        |
| What do we run?                           | The [interpreter](#the-interpreter) can run typed Core. The code generators take the lowered program on to [machine code](#backends). |

There are two fairly different senses in which a compiler can fail. If you made a typo we'd like to point at it. If we lost the type of a perfectly good expression we'd very much like to know where we lost it. `Common.Refusal` lets a pass stop with a structured problem. At the request boundary the caller can recover that problem, attach the source file and render a [diagnostic](#diagnostics).

### Intermediate Representations {#intermediate-representations}

| Representation       | What you can see here                                      | How to inspect it                                                  |
| -------------------- | ---------------------------------------------------------- | ------------------------------------------------------------------ |
| Source               | Layout, spelling and comments                              | Open the file.                                                     |
| Checked HIR          | The type of a use and the evidence picked for it           | `Infer.HIR` in the compiler                                        |
| Typed Core           | Values, computations, explicit calls and handlers          | `:core` in the shell or `prism dump core FILE` at the command line |
| Lowered Core         | Calling conventions, closures and the suspension machinery | `prism dump lowered FILE`                                          |
| Owned program        | Transfers, drops and opportunities to reuse a cell         | `prism why alloc FUNCTION FILE`                                    |
| Machine instructions | Blocks, operands and external calls                        | `prism dump machine FILE`                                          |
| LLVM IR              | The text passed to Clang                                   | `prism dump llvm FILE`                                             |

The dumps are views. A normal build doesn't write each of these files and then read it back in. Try [the same little program at several stages](#dump-phases).

### What the passes share

A call graph earns its keep several times. `Driver.Incremental` uses `Data.Graph` to walk imports and their reverse edges. `Lower.Analysis` uses strongly connected components to find recursive calls. `Optimize.Graph` keeps a worklist of callers whose answers might change. When the worklist empties we have a fixed point for that question. You still have to say which question. Knowing that a function can't suspend tells you very little about whether it keeps its argument.

Copying a function body is another recurring nuisance. `Optimize.Traverse` walks under binders with a scope from `Optimize.Substitute`. `Control.Fresh` gives the copy fresh names. Two occurrences of `x` can now look exactly alike when printed and still be quite unambiguously different variables.

## 2. Lexing and Layout {#lexing-and-layout}

Try putting a second declaration underneath the first one, and then indent it. You've changed the program without changing a single word. `Syntax.Lex` recognizes the words and punctuation. `Syntax.Layout` accounts for indentation and supplies the block boundaries. `Frontend.Lexer.tokenize` hands the resulting token stream to the parser.

A span is a half-open interval of byte offsets into the source. Hang on to those offsets. A character in a string can occupy several bytes, and a tab on your screen can take up several columns. The [diagnostic renderer](#diagnostics) gets to worry about the difference.

## 3. Parsing {#parsing}

`Frontend.Parser` calls `Syntax.Parse.parse_program_tokens`. The [surface grammar](spec.md#surface-grammar) describes the language. The parser builds `Syntax.Ast` nodes and keeps the spans on them. A program, a declaration and the expression you just typed at the prompt are different entry points into the same syntax library.

The formatter wants to know that you wrote a range. The checker wants to know what function you called. That is a good reason to keep a surface tree around until we've decided what we're going to do with it.

## 4. Name Resolution and Modules {#name-resolution-and-modules}

An import raises two questions. Where is the module, and which of its names did I just bring into scope? `Frontend.Resolve` searches the module roots and records the source graph. `Infer.Module` deals with exports, aliases and imports. Finding the right file doesn't entitle you to its private definitions.

A local binding can hide an imported name. The resolver has to remember which one you meant even if an optimizer subsequently moves the expression into another function. Core uses a binder identity for a local, with a spelling kept for our benefit.

## 5. Desugaring {#desugaring}

Desugaring gives a small language a fairly generous wardrobe. Look at the source in each example, then switch to Core to see which bits survived. The Core tabs show selected functions from `prism dump core -O0 FILE`. This uses the same printer as `:core` in the shell. The numbers on the local variables can change between runs.

`Frontend.Desugar` expands the surface forms before inference. Some choices need a type or a dictionary, so you'll see their consequences only after [elaboration](#elaboration).

Function composition lowers to a lambda, kept as sugar only so the operator survives formatting.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/compose_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn main() =
  return 10 to v4148
  return thunk (lambda (v4144) -> return v4144 to v4145
    inc(v4145) to v4146
    dbl(v4146)) to v4147
  (force v4147)(v4148) to v4149
  print(v4149) to v4150
  newline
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
fn main() =
  return 1 to v4204
  return 5 to v4205
  enum_from_to(v4204, v4205) to v4226
  Data.Foldable.sum(thunk (lambda (v4206, v4207, v4208) -> return v4206 to v4209
    return v4207 to v4210
    return v4208 to v4211
    $prelude.$instance.foldableList.fold_r(v4209, v4210, v4211)), thunk (lambda (v4212, v4213, v4214) -> return v4212 to v4215
    return v4213 to v4216
    return v4214 to v4217
    $prelude.$instance.foldableList.fold_l(v4215, v4216, v4217)), thunk (lambda (v4218, v4219) -> $prelude.$instance.numInt.plus(v4218, v4219)), thunk (lambda (v4220, v4221) -> $prelude.$instance.numInt.minus(v4220, v4221)), thunk (lambda (v4222, v4223) -> $prelude.$instance.numInt.times(v4222, v4223)), thunk (lambda (v4224) -> $prelude.$instance.numInt.negated(v4224)), thunk (lambda (v4225) -> $prelude.$instance.numInt.from_int(v4225)), v4226) to v4227
  print(v4227) to v4228
  newline to v4229
  return 1 to v4230
  return 3 to v4231
  return 9 to v4232
  enum_from_then_to(v4230, v4231, v4232) to v4253
  Data.Foldable.sum(thunk (lambda (v4233, v4234, v4235) -> return v4233 to v4236
    return v4234 to v4237
    return v4235 to v4238
    $prelude.$instance.foldableList.fold_r(v4236, v4237, v4238)), thunk (lambda (v4239, v4240, v4241) -> return v4239 to v4242
    return v4240 to v4243
    return v4241 to v4244
    $prelude.$instance.foldableList.fold_l(v4242, v4243, v4244)), thunk (lambda (v4245, v4246) -> $prelude.$instance.numInt.plus(v4245, v4246)), thunk (lambda (v4247, v4248) -> $prelude.$instance.numInt.minus(v4247, v4248)), thunk (lambda (v4249, v4250) -> $prelude.$instance.numInt.times(v4249, v4250)), thunk (lambda (v4251) -> $prelude.$instance.numInt.negated(v4251)), thunk (lambda (v4252) -> $prelude.$instance.numInt.from_int(v4252)), v4253) to v4254
  print(v4254) to v4255
  newline
```

{{#endtab }}

{{#endtabs }}

The comprehension below emits each element that survives the guard. The interesting question for [effect lowering](#effect-lowering) is whether a producer and a consumer can talk directly.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/comp_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn main() =
  return 1 to v4240
  return 6 to v4241
  srange(v4240, v4241) to v4245
  return thunk (lambda (v4242) -> return v4242 to v4243
    return v4242 to v4244
    v4243 * v4244) to v4246
  smap(v4245, v4246) to v4247
  scollect(v4247) to v4268
  Data.Foldable.sum(thunk (lambda (v4248, v4249, v4250) -> return v4248 to v4251
    return v4249 to v4252
    return v4250 to v4253
    $prelude.$instance.foldableList.fold_r(v4251, v4252, v4253)), thunk (lambda (v4254, v4255, v4256) -> return v4254 to v4257
    return v4255 to v4258
    return v4256 to v4259
    $prelude.$instance.foldableList.fold_l(v4257, v4258, v4259)), thunk (lambda (v4260, v4261) -> $prelude.$instance.numInt.plus(v4260, v4261)), thunk (lambda (v4262, v4263) -> $prelude.$instance.numInt.minus(v4262, v4263)), thunk (lambda (v4264, v4265) -> $prelude.$instance.numInt.times(v4264, v4265)), thunk (lambda (v4266) -> $prelude.$instance.numInt.negated(v4266)), thunk (lambda (v4267) -> $prelude.$instance.numInt.from_int(v4267)), v4268) to v4269
  print(v4269) to v4270
  newline
```

{{#endtab }}

{{#endtabs }}

A record update rebuilds the constructor along the named fields. On a uniquely owned value the rebuild is the in-place write of [reference counting and FBIP reuse](#reference-counting-and-fbip-reuse).

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/record_update_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn main() =
  return 1 to v4136
  return 2 to v4137
  return Vec2(v4136, v4137) to v4138
  return v4138 to v4139
  case v4139 of
    Vec2(v4140, v4141) => return 7 to v4142
    return Vec2(v4142, v4141) to v4143
  return v4143 to v4144
  case v4144 of
    Vec2(v4145, _) => return v4145 to v4146
  print(v4146) to v4147
  newline to v4148
  return v4143 to v4149
  case v4149 of
    Vec2(_, v4150) => return v4150 to v4151
  print(v4151) to v4152
  newline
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
fn x_of(v4158) =
  return v4158 to v4159
  case v4159 of
    Vec2(v4160, _) => return v4160

fn with_x(v4161, v4162) =
  return v4161 to v4163
  case v4163 of
    Vec2(v4164, v4165) => return v4162 to v4166
    return Vec2(v4166, v4165)

fn y_of(v4167) =
  return v4167 to v4168
  case v4168 of
    Vec2(_, v4169) => return v4169

fn with_y(v4170, v4171) =
  return v4170 to v4172
  case v4172 of
    Vec2(v4173, v4174) => return v4171 to v4175
    return Vec2(v4173, v4175)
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
fn main() =
  handle return 10 to v4146
    return 20 to v4147
    return 30 to v4148
    return Cons(v4146, Cons(v4147, Cons(v4148, Nil))) to v4149
    return 5 to v4150
    at_list(v4149, v4150) with
    fail() resume v4152 => return 99
    return v4151 => return v4151 to v4153
  print(v4153) to v4154
  newline
```

{{#endtab }}

{{#endtabs }}

A method call `e.m(args)` is uniform-function-call sugar for `m(e, args)`: the receiver simply becomes the first argument. String interpolation is similarly shallow. The string is split into literal pieces and holes, each hole is displayed through its selected `Show` evidence, and the pieces concatenate from left to right. A top-level string is spliced raw rather than quoted.

`try`/`catch`/`throw` is subtractive handler sugar: one nested `never` clause (the non-resumable handler clause of [clause sugar](./spec.md#clause-sugar)) per arm, each discharging one error label.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/trycatch_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn lookup(v4139) =
  return v4139 to v4140
  return "a" to v4141
  StrEq(v4140, v4141) to v4142
  if v4142 then
    return 1
  else
    return v4139 to v4143
    perform throw@NotFound(v4143)

fn main() =
  handle return "z" to v4144
    lookup(v4144) with
    throw@NotFound(v4146) resume v4147 => return 0
    return v4145 => return v4145 to v4148
  print(v4148) to v4149
  newline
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
fn attempt(v4161) =
  return 100 to v4162
  handle return () to v4163
    perform get@balance%2990@3654(v4163) to v4164
    handle return () to v4165
      perform get@balance%2990@3654(v4165) to v4166
      return v4161 to v4167
      v4166 - v4167 to v4168
      perform set@balance%2990@3654(v4168) to v4169
      return () to v4170
      perform get@balance%2990@3654(v4170) to v4171
      return 0 to v4172
      v4171 >= v4172 to v4173
      guard(v4173) to v4174
      return () to v4175
      perform get@balance%2990@3654(v4175) with
      fail() resume v4177 => return v4164 to v4178
      perform set@balance%2990@3654(v4178) to v4179
      return -1
      return v4176 => return v4176 with
    get@balance%2990@3654(v4182) resume v4183 => return thunk (lambda (v4184) -> return v4184 to v4188
    return v4184 to v4186
    return v4183 to v4185
    (force v4185)(v4186) to v4187
    (force v4187)(v4188))
    set@balance%2990@3654(v4189) resume v4190 => return thunk (lambda (v4191) -> return v4189 to v4195
    return () to v4193
    return v4190 to v4192
    (force v4192)(v4193) to v4194
    (force v4194)(v4195))
    return v4180 => return thunk (lambda (v4181) -> return v4180) to v4196
  (force v4196)(v4162)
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
fn zip_of(v4141) =
  handle return v4141 to v4142
    force(v4142) to v4143
    case v4143 of
      Addr(v4144) => return v4144 to v4145
    force(v4145) to v4146
    case v4146 of
      City(v4147) => return v4147 with
    fail() resume v4149 => return -1
    return v4148 => return v4148
```

{{#endtab }}

{{#endtabs }}

A `with f <- handler { .. }` block binds a first-class handler instance over a fresh private effect. `f.op(..)` targets it by name.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/with_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn main() =
  handle perform read@handler3646() to v4136
    print(v4136) to v4137
    newline with
    read@handler3646() resume v4139 => return "conf.toml" to v4140
    return v4139 to v4141
    (force v4141)(v4140)
    return v4138 => return v4138
```

{{#endtab }}

{{#endtabs }}

A trailing block argument is appended as the call's final thunk argument. It needs no distinct Core form.

A bidirectional pattern synonym desugars to a `view` call in match position and a `make` call in expression position.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/pattern_syn_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn view@OnXAxis(v4145) =
  return v4145 to v4146
  case v4146 of
    Vec2(_, v4147) => return v4147 to v4148
  return 0 to v4149
  v4148 == v4149 to v4150
  if v4150 then
    return v4145 to v4151
    case v4151 of
      Vec2(v4152, _) => return v4152 to v4153
    return Some(v4153)
  else
    return None

fn make@OnXAxis(v4154) =
  return v4154 to v4155
  return 0 to v4156
  return Vec2(v4155, v4156)

fn describe(v4157) =
  return v4157 to v4158
  return v4158 to v4159
  view@OnXAxis(v4159) to v4160
  case v4160 of
    None() => return v4158 to v4163
    return -1
    Some(v4162) => return v4162
```

{{#endtab }}

{{#endtabs }}

Two pattern forms are eliminated here as well, and both are expansions rather than translations, so no Core node corresponds to either and nothing downstream of desugar meets one.

An [alternation](./spec.md#pattern-alternation) is split into one arm per alternative, in the order a backtracking match would try them. A nested alternation enumerates the product of its positions with the rightmost varying fastest, so the leftmost alternation stays the outer loop and overlapping alternatives keep their source order. The arm's guard and body are copied to each alternative, and every expanded arm carries the source arm's span, so a diagnostic underlines the alternation the author wrote rather than one alternative of it. The product is bounded at 256 arms. Past that the arm is refused rather than compiled into an unbounded arm list. Expansion precedes the checker, so exhaustiveness and reachability see exactly the arms the alternation denotes.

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

Both disappear before type checking. By the time we get to Core we can't tell whether you wrote the alternation or spelled out the individual arms.

A nested path update rebuilds the single-constructor spine (the chain of nested constructor cells) along the path.

{{#tabs }}

{{#tab name="Surface" }}

```prism
{{#include ../examples/pathupdate_sugar.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn main() =
  return 0 to v4136
  return 0 to v4137
  return Vec2(v4136, v4137) to v4140
  return 1 to v4138
  return 1 to v4139
  return Vec2(v4138, v4139) to v4141
  return Line(v4140, v4141) to v4142
  return v4142 to v4143
  return v4143 to v4150
  case v4150 of
    Line(v4151, v4152) => return v4143 to v4144
    case v4144 of
      Line(v4145, _) => return v4145 to v4146
    case v4146 of
      Vec2(v4147, v4148) => return 9 to v4149
      return Vec2(v4149, v4148) to v4153
    return Line(v4153, v4152) to v4154
  return v4154 to v4155
  case v4155 of
    Line(v4156, _) => return v4156 to v4157
  case v4157 of
    Vec2(v4158, _) => return v4158 to v4159
  print(v4159) to v4160
  newline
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
fn main() =
  return Green to v4135
  $derive.Show.Color(v4135) to v4136
  print(v4136) to v4137
  newline to v4138
  return Red to v4139
  return Red to v4140
  $derive.Eq.Color(v4139, v4140) to v4141
  if v4141 then
    return "true"
  else
    return "false" to v4142
  print(v4142) to v4143
  newline
```

{{#endtab }}

{{#endtabs }}

The postfix `e?` unwraps `Ok` and performs the enclosing failure effect on `Err`, so it shares the ordinary handler path with `??` and optional chaining.

See [local mutation](#local-mutation-in-core) for a look at what happens to `var`.

The [`stable` block](./spec.md#stable-blocks) is also pure desugar: each rung becomes an ordinary record type (the current rung under the bare name, each frozen predecessor under its dotted rung name), each adjacent version pair becomes a plain `upgrade_T_Vn_Vm` / `downgrade_T_Vm_Vn` function pair (generated for an additive change with an inline default, taken verbatim from the block for a hand-written converter), and the block derives the current rung's `Serialize` and `Stable` instances against the `Wire` classes. A rung's `frozen "<digest>"` badge is checked during elaboration against the rung's structural shape digest, so nothing downstream of desugar knows the block existed. Structural derivation itself covers `Eq`, `Ord`, `Show`, `Lens`, `Hash`, `Serialize`, `Stable`, and `Arbitrary`.[^derive-classes]

[^derive-classes]: A derived instance is synthesized surface code elaborated like any hand-written one, `Hash` folds through the runtime `blake3` builtin with the same constructor tokens the [content-addressed core](#content-addressed-core) uses, `Serialize` writes the compact positional body against the canonical byte-building primitives, `Stable` is a marker derivable only when every component is `Stable` (the failure is a compile error naming the offending field), and `Arbitrary` composes the `Quickcheck` generator combinators with recursion fuel so generation of a recursive type terminates.

### Scoped Callback Checks {#scoped-callback-checks}

`Infer.Scoped` checks the [`@ noescape` contract](./spec.md#coeffect-noescape) on a callback. There are two things to keep track of.

1. The checker follows lexical bindings to identify which callback arguments are scoped. A partial application records how many arguments have already been supplied. For example, after `with_tcp_connection(addr)`, the next argument is the callback. Forwarding it requires a matching contract. Losing the information needed to check the callback raises E6062.
2. It then tracks the scoped value through the callback. For each reachable helper argument it records how the result relates to the value (discarded, aliased, captured by a scoped callable, contained in other data, or unknown) and whether the helper may retain it independently of the result. Recursive calls use the previous estimates until the summaries stop changing.

The same walk checks a function's own `@ noescape` or [`@ local`](./spec.md#coeffect-local) parameter and a `let` bound at either fact. It starts from that binding instead of a callback argument and reports the first way out it finds.

Plain data read out of the value (scalars, and tuples and lists of them) is followed separately when its type has no room for the value itself. It may leave a named function or a `let`. A lambda written directly as a scoped callback may not return one that it matched out of the token itself.

Tracking results apart from retention explains why discarding `Some(stream)` can be safe while discarding the handle of a fiber that captures `stream` still raises E6061. The child retains the stream independently of the handle. A saved resumption can carry the same obligation when its handled computation refers to the stream.

## 6. Type and Effect Inference {#type-and-effect-inference}

Type inference is the bidirectional, higher-rank algorithm of [Dunfield & Krishnaswami (2013)](bibliography.md#dunfield-krishnaswami-2013). The surface rules are in [types and kinds](./spec.md#types-and-kinds). Type classes elaborate to dictionary-passing: a constraint becomes a hidden parameter, resolved to a global instance, a passed dictionary, or a projection of a superclass dictionary. Existential solving fails closed: a missing, forward, or already-solved type variable is an internal error rather than a release-mode no-op, row-scope escapes are diagnosed, and standalone expressions finish the same deferred checks as whole programs before their facts are frozen.

Instances are global, but each records its defining module, so coherence is checked by provenance. Resolution is coherent: for each `(class, type-head)` there is exactly one canonical instance, and implicit resolution always selects it. A single instance for a head is canonical automatically. When two or more instances share a head, one must be designated with a top-level `canonical Class(Head) = name` declaration (see [coherence and resolution](./spec.md#coherence-and-resolution)). An undesignated overlap is a hard error reported at definition, naming the candidates and their modules, with a source caret when they point into the program being compiled. An orphan instance (defined apart from both its class and its head type) is reported as a warning. An explicit override is written at the use site as a trailing `using` argument, `f(args, using name)`, which changes nothing else's resolution.

Indexing (`a[i]`, `a[i] := v`) is resolved the same way the `print`/interpolation display and `^` lowerings are, by type-directed dispatch at elaboration: the checker records each sub-expression's type in a span-keyed table, and the elaborator reads the receiver's head type back and emits the matching builtin or accessor through one wired classifier, the single home for the container names and their getter/setter functions:

| Receiver  | Getter       | Setter       |
| --------- | ------------ | ------------ |
| `Array`   | `at_array`   | `array_set`  |
| `HashMap` | `at_hashmap` | `hm_insert`  |
| `String`  | `at_byte`    | read-only    |
| `List`    | `at_list`    | `list_set`   |
| `Tensor`  | `at_tensor`  | `tensor_set` |

A bracket with two or more indices lowers to a list-keyed index for the tensor's strided lookup. A receiver whose type is still an unsolved existential when first synthesized (a `var` indexed before its initializer fixes its state type) defers to one pass at the end of the declaration, after the initializer has constrained it. Concrete indexing is a closed, wired dispatch rather than a class or type-system extension. The desugar targets are `index` and `index_set`.

Local type generalization follows a value restriction at the checker/elaborator seam. A syntactic value (a literal, variable, lambda, tuple, unboxed tuple, or list whose elements are values, ignoring annotations) whose free names are all top-level may generalize its free type variables. Checking marks that binding in the HIR, and elaboration expands the value at each use so each occurrence receives its own instantiation. A computation, or a value closed over an enclosing local, keeps one monotype and becomes an ordinary source mismatch if two uses demand different types. Row variables may still generalize in either case. At declaration generalization, unconstrained row existentials survive only when a caller can reach them through the outer function row or a parameter type. Slack rows nested only in a return or constant default to empty.

Under-applied constructor annotations are saturated before their schemes are exported. The saturation memo spans one complete signature, so identical constructor-and-argument prefixes in its parameters and result receive the same omitted phantom or row arguments. `Map(k, v) -> Map(k, v)` therefore exports one shared brand variable rather than the impossible claim that it converts between two unrelated brands.

Effect-row inference is **principal**: each declaration infers its most general row from its body alone. The row unifier discovers every label occurrence on its own (a **row** is a multiset of handler obligations, see [types and kinds](./spec.md#types-and-kinds)) from direct performs, applied effect-carrying callees, builtin rows, and `mask`. At a call it joins the callee's row into the caller's **ambient row**, and a handler removes one occurrence of the effect it discharges. The row alone determines those obligations: there is no separate set-pass seed and no subset reconciliation against one.

A call's effect row and the code we eventually use to implement the call answer different questions. A row tells the caller which effects it must be ready to handle. [Suspension analysis](#effect-lowering) may still discover that a particular call returns directly.

### 6.1 Kinds and Row-Kinded Type Parameters {#kinds-and-rows}

Type parameters carry a **kind**. Almost every parameter has kind `Type` (`*`), and an unannotated parameter defaults to it, so the kind system is invisible to ordinary code and higher-kinded types stay structural (an applied variable `f(a)` is resolved by `App`/`Con` unification, not by a kind assignment). The one kind that changes inference is `Row`: a parameter annotated `: Row` ranges over effect rows rather than types.

A `Row`-kinded parameter lets a data type _store_ an effectful computation. In

```prism
type Box(a, e : Row) = Box(() -> a ! {e})
```

The field mentions `e` in an effect row. Inference quantifies it as a row variable. `Box(a, e)` carries that row as its second argument. Without the distinction we could accidentally try to unify an effect row with an ordinary type.

At a use site you can supply a row variable or a row literal such as `Box(Int, {IO})`. Supplying an ordinary type in that position gives a kind error at the annotation.

This is the type-system half of effect-polymorphic concurrency: it is what makes an effect-polymorphic scheduler storable and, together with the ambient-row discipline for operations, sound. See [concurrency](#concurrency) for the whole story.

## 7. The Core Calculus {#the-core-calculus}

Elaboration translates the surface language into a call-by-push-value calculus ([Levy, 2004](bibliography.md#levy-2004)). A value sits there. A computation does something. `Thunk` packages a computation as a value and `Force` gets the computation back.

A-normal form gives the intermediate results names. Here is the calculus in outline. The small trees immediately below use schematic names so we can see the bindings without counting subscripts.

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

And a lambda in argument position is a computation frozen into a value with `Thunk`. Its free variables are ordinary `Var` occurrences, which is all a closure capture is:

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

The actual definitions live in `Core`. It's worth learning to read a handful of them before opening a dump.

#### Values

A `Value` can be a literal, a variable, a product, a packed constructor or a thunk. A variable carries its binder identity and type. A `Packed` value names a particular variant and carries its type arguments and fields. If you want to put the result of a call in a field, you have to make the call first.

#### Computations

A `Comp` pairs a node with its result type. Reading down the left column gets you most of the way through a small example.

| Node                           | Read it as                                                                           |
| ------------------------------ | ------------------------------------------------------------------------------------ |
| `Return(v)`                    | Hand back the value `v`.                                                             |
| `Bind(a, x, b)`                | Run `a`, call the result `x` and continue with `b`. The printer writes `a to x`.     |
| `Direct`                       | Call a known function with these type, row and value arguments.                      |
| `Lam`, `Force` and `App`       | Introduce a function, force a suspended computation or apply a function to values.   |
| `IfThenElse` and `Switch`      | Choose a branch. Only the chosen body runs.                                          |
| `Perform`, `Handle` and `Mask` | Request an operation, install clauses or skip a handler for the selected operations. |
| `DeferredFault`                | Stop here if execution reaches a deferred error.                                     |

#### Reference-counting and reuse nodes

You won't find a reference count on the argument of a source function. The [ownership pass](#reference-counting-and-fbip-reuse) works after effect lowering, when the compiler can see which continuations keep that argument alive.

#### Local-mutation nodes

A local variable is a particularly good way to see the distinction. At this point the reads and writes are operations on a private effect. See [the Fibonacci example](#local-mutation-in-core).

#### Post-lowering allocation nodes

A lambda in Core says which parameters it takes and what its body does. Lifting it makes the captured values explicit. Only then do we have the fields of a particular closure to lay out.

#### Operators (`Prim`)

`IntPrim` and `FloatPrim` record an operator and its two operands. The result type distinguishes a comparison from an arithmetic result. Negation has its own node. For floating point it matters that we flip the sign of zero.

#### Patterns (`Case` arms)

The printer writes `case` for a `Switch`. A branch can unpack a variant, split a product, bind the whole value or take the default. A field the branch doesn't need can be left unbound.

#### IO operations (`Io`)

`PrintInt`, `PrintText` and `Newline` are computations. This is why two successive calls to `println` cannot quietly turn into one call because the arguments happened to be equal.

#### Float builtins (`FloatBuiltin`)

A call such as `sqrt(x)` uses a builtin with a checked signature. The runtime supplies the [elementary functions](#elementary-functions-runtime). Ordinary arithmetic goes through `FloatPrim`.

#### Program structure

A `CoreFn` binds its type and row variables and its parameters. Its declared row bounds what the body may do. A module also supplies the data declarations and operations needed to check those bodies. The checker can therefore reject a perfectly well-formed call to a function that doesn't exist.

### 7.1 The Identity Surface {#the-identity-surface}

There are several perfectly good ways to compile `inc(41)`. One of them doesn't even mention `inc`. It would be rather inconvenient if turning on the optimizer changed the identity of every definition which called it.

`Semantic.Identity` works from elaborated definitions before the optimizer starts copying bodies around. See [content-addressed Core](#content-addressed-core) for the difference between naming the source, the surface tree and the meaning of a definition.

## 8. The High-Level Intermediate Representation {#the-checked-hir}

Consider the two occurrences of `x` in `let x = 1 in x + x`. By now we know which binder they refer to, what type they have and which addition to use. Throwing that information away and asking the elaborator to guess it again would be quite an achievement.

### 8.1 The Checked Artifact {#the-checked-artifact}

`Infer.HIR` puts the resolved source alongside the results of inference. A checked body contains the typed terms, their source locations and the evidence needed by the elaborator. The module input brings together local declarations, imported definitions, operations and instance implementations. This is a convenient point to answer questions about a source expression. A few passes later it may have disappeared entirely.

### 8.2 The Lint {#the-hir-lint}

When the compiler pairs up terms and inferred facts, a missing answer is an internal error. It cannot quietly use `Int` and hope for the best. A separate check on [typed Core](#typed-elaboration-boundary) tests what the elaborator actually built. Neither check establishes that the inference algorithm always picks the most general type.

## 9. Elaborator {#elaboration}

The checker can tell you that an expression needs an instance of `Show(a)`. The elaborator has the rather more practical problem of producing something you can call. `Elaborate.Dictionary` supplies evidence from a parameter or an instance. `Elaborate` turns the application into a call with that evidence in scope.

### 9.1 The Typed Elaboration Boundary {#typed-elaboration-boundary}

`Elaborate.Types` translates the inferred types and rows. `Elaborate.Build` names intermediate results so operands are evaluated in order. The linker follows calls into imported definitions and generated helpers. That includes a call tucked away inside a dictionary thunk.

`Core.Wire.verify_module` indexes the declarations and checks the linked bodies against their signatures. There is a useful wrinkle in the REPL. The session may already contain a value you computed ten minutes ago. `check_fragment` accepts the checked signature for that value. Checking the next line needn't run the previous ten minutes again.

### Pattern-Match Compilation {#pattern-match-compilation}

`Elaborate.Pattern.decide` starts with one row per arm and one column per value being matched. If all the patterns in the first column are plain bindings or wildcards, it can consume that column immediately. Otherwise it splits on the value and continues with the rows that still fit.

A wildcard can fit more than one branch. Keep the rows in source order. When a guard fails, carry on with the next eligible row. When it succeeds, run the selected body exactly once.

In this example we can return `false` as soon as we see that `a` is empty. We only have to look at `b` in the other branch.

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
  Nil  => false              -- row 1 wins. Row 2's wildcard is dominated here
  Cons =>                    -- rows 2 and 3 remain: split on column b
    case b of
      Nil  => false          -- row 2, the wildcard row, as the default
      Cons => true           -- row 3
```

{{#endtab }}

{{#endtabs }}

## 10. Effect Lowering {#effect-lowering}

Here is a small annoyance about compiling a function call. You'd like the call to come back with an answer. Sometimes it comes back with a question.

Take `tick` below. It asks for the current state, adds one, stores the answer and returns the old state. Look at the first `perform`. Until somebody answers it, there's no integer to add one to. The last tab shows the first returned packet from `tick` in the lowered dump at `-O0`.

{{#tabs }}

{{#tab name="Source" }}

```prism
{{#include ../examples/eff_state.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn tick() =
  perform get() to v4161
  return v4161 to v4162
  return 1 to v4163
  v4162 + v4163 to v4164
  perform put(v4164) to v4165
  return v4161

fn counter() =
  tick() to v4166
  tick() to v4167
  tick() to v4168
  perform get()

fn run_counter(v4169) =
  handle counter() with
    get() resume v4172 => return thunk (lambda (v4173) -> return v4173 to v4177
    return v4173 to v4175
    return v4172 to v4174
    (force v4174)(v4175) to v4176
    (force v4176)(v4177))
    put(v4178) resume v4179 => return thunk (lambda (v4180) -> return v4178 to v4184
    return () to v4182
    return v4179 to v4181
    (force v4181)(v4182) to v4183
    (force v4183)(v4184))
    return v4170 => return thunk (lambda (v4171) -> return v4170) to v4185
  return v4169 to v4187
  return v4185 to v4186
  (force v4186)(v4187)
```

{{#endtab }}

{{#tab name="Lowered excerpt" }}

```text
{
  "Return": {
    "Ctor": [
      "$lower.suspended",
      1,
      [
        {
          "Int": 0
        },
        {
          "Tuple": [
            "Unit"
          ]
        },
        {
          "Int": 0
        },
        "Unit",
        "Unit"
      ]
    ]
  }
}
```

{{#endtab }}

{{#endtabs }}

The packet carries an operation, its arguments, a count of handlers to skip, and the continuations for resuming and abandoning the computation. The rest of `tick` has to wait. `Lower.Steps` arranges for the rest of the work to follow the answer.

**Which calls can wait?** `Lower.Analysis` starts with facts about individual bodies and follows calls through the graph. A direct call whose body cannot suspend can return a word. A call that may suspend has to allow for a request. A call through an unknown function needs a conservative answer. Pass `--general` to take the stepwise route even where the faster convention would work. That makes for a very handy second implementation to test against.

**Which handlers can go away?** `Lower.Handler` recognizes closed reader and state handlers by the shape of the clauses and the identities of their binders. Calling an operation `get` doesn't entitle it to a special calling convention. In a suitable state handler the current value can travel as an argument. The compiler recomputes call facts after changing the bodies.

**What happens to a resumption?** `Lower.Resume` distinguishes a direct call of the resumption from an occurrence that stores it or passes it elsewhere. It also asks whether the call is in tail position. Counting occurrences in the text won't tell you how often the code runs. A suspended prefix can run again.

**Who calls whom next?** The general case is a loop in `Lower.Drive`. The loop takes a command and a stack of saved frames.

| Command                                 | Work                                                      |
| --------------------------------------- | --------------------------------------------------------- |
| `$lower.bind`                           | Remember what to do with the result and start the action. |
| `$lower.transfer`                       | Start another action in tail position.                    |
| `$lower.apply`                          | Apply a saved continuation to an answer.                  |
| `$lower.install`                        | Put a handler on the stack and enter its body.            |
| `$lower.returned` or `$lower.suspended` | Deliver a value or a request to the next frame.           |

A `next` frame sequences work. A `suffix` frame remembers the rest of a queue. A handler frame consumes a packet. A stop frame gives the answer back to the caller. A long chain of these steps can run without a corresponding chain of calls on the host stack.

Abandoning a continuation can still leave work to do. `Lower.Cleanup` asks whether a suspension can carry a pending finalizer. A proof that it can't is weaker than a proof that the computation never suspends. `Lower.Verify` checks the shapes and uses of commands and frames while they're still visible. By the time they're represented as words, a swapped field looks rather like any other word.

### Local mutation in Core {#local-mutation-in-core}

Why can we pass `fib_iter` to a function that insists on a pure argument? Look for the handlers around the reads and writes of `a` and `b`. Each handler answers the requests for one local. Nobody who calls `fib_iter` has to answer either of them. The [language rule](spec.md#local-mutation) still matters if you move a handler across a declaration.

{{#tabs }}

{{#tab name="Source" }}

```prism
{{#include ../examples/var_fib.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn fib_iter(v4180) =
  return 0 to v4181
  handle return 1 to v4182
    handle return v4180 to v4192
      return thunk (lambda () -> return () to v4183
    perform get@a%2991@3656(v4183) to v4185
    return () to v4184
    perform get@b%2992@3661(v4184) to v4186
    v4185 + v4186 to v4187
    return () to v4188
    perform get@b%2992@3661(v4188) to v4189
    perform set@a%2991@3656(v4189) to v4190
    return v4187 to v4191
    perform set@b%2992@3661(v4191)) to v4193
      repeat(v4192, v4193) to v4194
      return () to v4195
      perform get@a%2991@3656(v4195) with
      get@b%2992@3661(v4198) resume v4199 => return thunk (lambda (v4200) -> return v4200 to v4204
    return v4200 to v4202
    return v4199 to v4201
    (force v4201)(v4202) to v4203
    (force v4203)(v4204))
      set@b%2992@3661(v4205) resume v4206 => return thunk (lambda (v4207) -> return v4205 to v4211
    return () to v4209
    return v4206 to v4208
    (force v4208)(v4209) to v4210
    (force v4210)(v4211))
      return v4196 => return thunk (lambda (v4197) -> return v4196) to v4212
    (force v4212)(v4182) with
    get@a%2991@3656(v4215) resume v4216 => return thunk (lambda (v4217) -> return v4217 to v4221
    return v4217 to v4219
    return v4216 to v4218
    (force v4218)(v4219) to v4220
    (force v4220)(v4221))
    set@a%2991@3656(v4222) resume v4223 => return thunk (lambda (v4224) -> return v4222 to v4228
    return () to v4226
    return v4223 to v4225
    (force v4225)(v4226) to v4227
    (force v4227)(v4228))
    return v4213 => return thunk (lambda (v4214) -> return v4213) to v4229
  (force v4229)(v4181)
```

{{#endtab }}

{{#tab name="Lowered" }}

Here's the start of the lowered body in the same notation. I've left out the frames and the rest of the loop. Follow the initial values `0` and `1`. Each one sits just outside the installation of its own handler.

```text
return 0 to v4017
return $lower.bind(
  thunk (lambda () -> return $lower.install(
    thunk (lambda () ->
      return 1 to v4018
      return $lower.bind(
        thunk (lambda () -> return $lower.install(...)),
        ...)),
    ...)),
  ...)
```

{{#endtab }}

{{#endtabs }}

### 10.1 Arena Allocation {#arena-allocation}

An arena groups allocations with the same lifetime. Before using one, the compiler has to account for a value that might escape in a closure or a saved continuation. Returning from the function that made the value is insufficient evidence that the value is dead. See [the runtime representation](#arena-substrate).

Suppose `scratch` builds a list and returns its sum. In `with_arena(scratch)`, all the list cells can die together. If you also call the list builder outside the arena, that shared function keeps its usual allocator. `Lower.Region` works this out on the call graph before lowering introduces any of its own closures or packets.

A resumable effect can keep a continuation alive past the end of the scope, so its scope uses ordinary storage. A throw can carry a value out without going through the return clause. When the program has an arena that can throw, the compiler keeps the products on the heap and arranges cleanup on either exit.

Try compiling `examples/arena.pr` and running the executable with `PRISM_PROMOTE_STATS=1`. Look for the number of regions entered and exited, cells bumped and promotion walks skipped. The sum is an integer, so the runtime can reclaim the region without inspecting the result.

What if you return a list instead? If every branch returns a list you brought into the arena, `Lower.Escape` can skip walking that list too. If even one branch might return a list built inside the arena, the runtime walks the result and copies the cells that need to survive.

### 10.2 Concurrency {#concurrency}

A cooperative scheduler can hold on to a suspended computation and choose when to resume it. The continuation records what to do next. The scheduler decides whose turn it is. In particular, suspending a task is quite different from dropping it and running the cleanup clauses it owes.

## 11. Reference Counting and FBIP Reuse {#reference-counting-and-fbip-reuse}

Suppose we have just taken a list apart and are about to build another list cell. Can we have the old one back? That depends on who else has a copy.

`Ownership.Names` gives binders distinct identities. `Ownership.Borrow` works out which arguments a call can borrow. `Ownership.Insert` walks the uses of each value, inserting the extra references and drops the calling convention needs. Doing this after lowering matters. A saved continuation may be the very thing keeping our list alive.

`Ownership.Reuse` looks for a cell of the right shape on a path where it can be released. If the cell is shared, we still have to allocate. `Ownership.Balance` checks the transfers independently on each path. A successful balance check tells you who paid for each reference. It doesn't tell you how many times the program will take the cheap path. The `fip`/`fbip` annotations (see [declarations and programs](./spec.md#declarations-and-programs)) are the fully-in-place discipline of [Lorenzen et al. (2023)](bibliography.md#lorenzen-fp2-2023), here static checks layered on these passes. `fbip` proves zero fresh allocation and a call-graph closure over annotated, allocation-free callees. `fip` adds two further properties: linearity (each owned binding is consumed at most once, checked on the source term, with scalars exempt because adjusting the count of an unboxed word costs nothing) and bounded stack. Tail-call and tail-modulo-constructor/addition classification follows virtual bind reassociation, branches, cases, reuse scopes, and nested values with explicit worklists. It is shared with codegen, so an accepted `fip` function always lowers to a loop. Acceptance never outruns what the backend emits.

A reuse token can be empty when its input cell is shared, so the certificate charges the fresh-allocation fallback. Handler installation and performed effects also require a bound on lowering-generated cells. Without one, finite allocation claims are refused. These conservative checks do not disable runtime reuse or effect lowering.

Allocation budgets include fresh boxes for `I64`, `U64`, and `Float` literals, as well as aggregate and closure cells. Literal strings are static cells. Arithmetic on `Int` can allocate when it leaves the tagged-immediate range. Fixed-width and floating-point results can require boxes. Operations without a proven bound, including string and collection builtins, cannot satisfy a finite allocation certificate. Comparisons and immediate values remain allocation-free, and branch scrutinees contribute their own allocation costs.

`@ bounded_stack` exposes that stack judgment independently. The checker uses the same direct-call graph, strongly connected components, and tail-recursion classification as `fip`, but permits allocation and non-linear uses. Every member of a recursive component and every user-defined direct callee must carry `@ bounded_stack` or `fip`. Known constant-stack primitives are admitted, while an indirect call is rejected because its callable type has no stack certificate. A failure names the first uncertified callee or recursive obstruction. Passing claims are erased before Core, so the annotation changes acceptance rather than generated behavior.

`@ linear` exposes the ownership judgment independently over raw Core, before reference counting inserts the `dup` and `drop` operations that realize ownership. Its type-aware walk permits each owned non-immediate parameter, pattern field, local result, and closure capture at most one consuming use on a control path, while tagged immediates are unrestricted. Borrowed parameters fail the claim. Direct calls that receive an owned value must target an `@ linear` or `fip` function. Indirect calls decline conservatively because callable types do not yet carry the certificate. The check shares the `fip` linearity implementation but does not constrain allocation or stack growth, and its passing claim erases before Core.

```prism
{{#include ../examples/fip_list.pr}}
```

This turns a familiar library idiom into a checked one. A mutable structure presented behind a pure interface, a buffer or array updated in place under an API that appears to return a fresh value, is written by hand throughout functional libraries (OCaml's Base and Core are full of such in-place blits), and its correctness rests on the author having reasoned that no other reference can observe the mutation. Prism derives the idiom from ownership rather than trusting it: the reuse pass updates in place exactly when the scrutinee is uniquely owned, and the independent `fbip::balanced` verifier re-establishes that on every control path before anything runs. The hand-written version hopes the aliasing is safe. Here the safety is a property of the term the compiler has already proved.

## 12. Backends {#backends}

There's an easy way to spend a day debugging a compiler. Start with a wrong answer in assembly and work backwards. Before doing that, I usually ask the interpreter what it thinks the answer is.

### 12.1 The Interpreter {#the-interpreter}

`Core.Evaluate` is a CEK machine. The three letters stand for control, environment and continuation. Control says what we're evaluating. The environment tells us what the variables mean. The continuation tells us what to do with the answer.

Take `inc(inc(40))`. While evaluating the inner call the machine owes us one more application of `inc`. Writing that obligation down as a frame gives us a convenient place to stop, inspect the stack and take another step.

`prism exec interpret FILE` runs checked Core. The console can capture output, consume recorded inputs or service live requests. Use `--live` when you want to let the program ask the host for input. A replay checks the requests against the trace. Reaching an operation the evaluator doesn't support is a reason to stop. It never means “let's quietly compile the program and start again”.

### 12.2 The Shared Emitter {#the-shared-emitter}

The native routes share lowering, closure lifting, runtime layouts and ownership checks. After that the interesting decisions diverge. `Backend.Emit` builds LLVM IR. `Machine.Lower` builds a machine program with explicit blocks and operands. `Machine.Verify` checks that program before a selector gets to encode instructions.

### 12.3 Symbol Namespaces {#symbol-namespaces}

Imagine calling your function `alloc`. It would be unfortunate if that replaced the allocator.

`Backend.Mangle` puts source functions under `prismfn_`, lifted lambdas under `prismlam_` and application dispatchers under `prismap_`. Runtime symbols have their own `prism_` prefix. The encoder escapes bytes within the source name too. A dot becomes `Zd` and a literal `Z` becomes `ZZ`. Otherwise `A.f` and a perfectly innocent function called `AZdf` would acquire the same name. You'll only see that bug when both survive to the link.

### 12.4 LLVM {#llvm}

LLVM is the default for `prism build` and `prism run`. The compiler constructs a module with the `llvm` package, prints the IR and invokes Clang. See [the next section](#lowering-core-to-llvm) for an example where you can follow one value all the way to the return instruction.

<a id="mlir"></a>

### 12.5 Direct native code {#direct-native-code}

Try `prism run --backend native Main.pr`. This route writes an object file directly. The host linker still has a job to do. Among other things it has to find the runtime.

| Host         | Instruction selector   | Object format |
| ------------ | ---------------------- | ------------- |
| macOS arm64  | `Machine.Arm64.Select` | Mach-O        |
| Linux arm64  | `Machine.Arm64.Select` | ELF           |
| Linux x86-64 | `Machine.X86.Select`   | ELF           |

`native` and `native-scan` use linear scan. `native-stack` gives values stack slots. The stack version is particularly useful when an optimizer appears to have made a perfectly good integer disappear. If the stack version gets it right, take a look at the intervals, spills and calls before rewriting the type checker.

The experimental Linux RISC-V target produces RV64GC executables with the double-precision ABI. Start with a writable split image, set `image` to its directory and install Zig. From the repository root, run

```sh
python3 compiler/scripts/runtime.py --target riscv64-linux-gnu "$image/runtime"
"$image/bin/prism" build Main.pr --backend native --target riscv64-linux-gnu -o app
```

Zig supplies glibc 2.39 for linking. To link with Clang and LLD instead, pass `--sysroot` with a RISC-V Linux sysroot. To run on a Linux host with QEMU user emulation, use `qemu-riscv64 -L /usr/riscv64-linux-gnu ./app` with a matching target loader and libraries. The target supports cross-compiling programs only.

To follow a call in a debugger, try `prism build --backend native -O0 --save-temps Main.pr -o app`. Open `app` in LLDB on macOS or GDB on Linux. Keep `app.o` beside it on macOS. That's where LLDB looks up the source lines.

Native builds always include unwind tables. With `--save-temps` you also get the first line of each surviving function body. A breakpoint there works across imports. You can't step through individual expressions yet. A tail call reuses the caller's frame, so don't be surprised if the caller is missing from the backtrace.

### 12.6 WebAssembly {#webassembly}

The [playground](https://sdiehl.github.io/prism/play/) runs the compiler in a browser worker. There are two quite different WebAssembly modules involved. One knows how to compile Prism. The other is the program you just wrote. Editing your program replaces the latter. The browser's WebAssembly engine runs it.

The worker needs 64-bit WebAssembly memory. On an engine without it the editors explain why Run is unavailable. The command line also exposes the partial `--backend wasm` target. A browser doesn't acquire a host filesystem just because we managed to compile a call to `read_file`.

### 12.7 Threat model {#threat-model}

Checking a type tells you which operations a well-typed program can request. It doesn't make it safe to run somebody else's program with your credentials. A native executable has the permissions of the process that runs it. Treat a live interpreter session with access to your files with the same care. Keep private traces private. They can contain the very answers you didn't want to publish.

#### How it has been tested {#how-it-has-been-tested}

The [verification checks](#verification) exercise programs across routes, including failures and interrupted execution. The browser checks exercise an edited program, a type error, a runaway program and a successful run immediately afterwards. Passing these tests establishes those observations on the tested hosts. It gives no general guarantee of isolation or a bound on memory consumption.

## 13. Lowering Core to LLVM {#lowering-core-to-llvm}

The shortest interesting trip through the emitter is probably `unwrap`. Here are the source, its Core and the definition picked out of `prism dump llvm -O0`.

{{#tabs }}

{{#tab name="Source" }}

```prism
{{#include ../examples/lower_unwrap.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn unwrap(v4135) =
  return v4135 to v4136
  case v4136 of
    Non() => return 0
    Som(v4138) => return v4138
```

{{#endtab }}

{{#tab name="LLVM" }}

```text
define i64 @prismfn_unwrap(i64 %arg0) {
entry:
  %v0 = inttoptr i64 %arg0 to ptr
  %v1 = getelementptr i8, ptr %v0, i64 8
  %v2 = load i64, ptr %v1
  %v3 = icmp eq i64 %v2, 0
  br i1 %v3, label %bb4.then, label %bb5.else
bb4.then:
  ret i64 1
bb5.else:
  %v6 = inttoptr i64 %arg0 to ptr
  %v7 = getelementptr i8, ptr %v6, i64 8
  %v8 = load i64, ptr %v7
  %v9 = icmp eq i64 %v8, 1
  br i1 %v9, label %bb10.then, label %bb11.else
bb10.then:
  %v12 = inttoptr i64 %arg0 to ptr
  %v13 = getelementptr i8, ptr %v12, i64 24
  %v14 = load i64, ptr %v13
  call void @prism_rc_inc.word(i64 %v14)
  ret i64 %v14
bb11.else:
  call void @prism_match_error()
  ret i64 0
}
```

{{#endtab }}

{{#endtabs }}

Start at `entry`. The load at byte offset 8 reads the constructor tag. For `Non` we return the constant `1`. That's a slightly surprising way to spell zero until you remember the [low tag bit](#value-representation). For `Som` the load at offset 24 reads the first field. We retain that field before handing it back. The final block is there in case we somehow meet a third constructor of a two-constructor type.

**Tail calls.** Follow the last line of the recursive branch below. There is no addition waiting for `sumto` to return. We've already done it and passed the new accumulator along. A back edge can take the place of that call. The only subtlety is that both new arguments must be computed before we overwrite either old one.

{{#tabs }}

{{#tab name="Source" }}

```prism
{{#include ../examples/lower_sumto.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn sumto(v4135, v4136) =
  return v4135 to v4137
  return 0 to v4138
  v4137 == v4138 to v4139
  if v4139 then
    return v4136
  else
    return v4135 to v4140
    return 1 to v4141
    v4140 - v4141 to v4144
    return v4136 to v4142
    return v4135 to v4143
    v4142 + v4143 to v4145
    sumto(v4144, v4145)
```

{{#endtab }}

{{#endtabs }}

**Closures.** In `adder` one argument arrives now and one arrives later. The inner lambda uses both. Lifting gives the body a name and makes the first argument part of the captured environment. At an indirect call the dispatcher uses the closure tag and the application arity to get back to the right body.

{{#tabs }}

{{#tab name="Source" }}

```prism
{{#include ../examples/lower_adder.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn adder(v4135) =
  return thunk (lambda (v4136) -> return v4135 to v4137
    return v4136 to v4138
    v4137 + v4138)
```

{{#endtab }}

{{#endtabs }}

**Reuse.** In `bump` we take a `Cons` apart and build another one with the same number of fields. The Core tab shows the computation before ownership insertion. To ask what happened to the old cell, save the source as `Bump.pr` and run `prism why alloc bump Bump.pr`. If somebody else still has the list, overwriting it would come as quite a surprise to them.

{{#tabs }}

{{#tab name="Source" }}

```prism
{{#include ../examples/lower_reuse.pr}}
```

{{#endtab }}

{{#tab name="Core" }}

```text
fn bump(v4197) =
  return v4197 to v4198
  case v4198 of
    Nil() => return Nil
    Cons(v4201, v4202) => return v4201 to v4203
    return 1 to v4204
    v4203 + v4204 to v4206
    return v4202 to v4205
    bump(v4205) to v4207
    return Cons(v4206, v4207)
```

{{#endtab }}

{{#endtabs }}

### 13.1 SIMD calls and packed buffers {#simd-lowering}

Consider a dot product over two pairs of doubles. Multiplication is lane-wise and the last addition is scalar.

```prism
{{#include ../../examples/fixtures/compiler/vec128_cross.pr}}
```

Look at the operations on the two lanes before worrying about the instruction names. The intermediate products each have their own rounding step. Folding the final addition into one of the multiplications would give a different answer for some inputs.

[Packed buffers](spec.md#packed-buffers) let us read adjacent elements without constructing a list first. Bounds still matter. A load of two elements starting at the last element is one element too many.

## 14. The Runtime {#the-runtime}

The runtime is a collection of C object files. `Runtime.Primitives` gives the frontend the signatures. `Runtime.Builtins` says how to pass arguments and bring the results back. `Runtime.ABI` describes the external calls. You can get a machine-sized integer and a tagged Prism integer into exactly the same register, which is why it's worth writing down which one you meant.

### 14.1 Value Representation {#value-representation}

The general calling convention represents a Prism value as one 64-bit word, tagged by its low bit, so that a single representation serves both scalars and pointers under polymorphism:

```text
{{#include ../examples/value-repr.txt}}
```

This is the calling convention at a word boundary. Inside a function the emitter can use a more convenient representation and convert back at the boundary.

A float does not fit the immediate scheme, so it is **boxed**: wrapped in a one-field cell holding the raw double bits, which are read back out (unboxed) at every float operation. Boxing makes a float field self-describing, so the collector frees it without interpreting its payload.

`Bool` is not a two-constructor data type at runtime: `false` and `true` are the integers `0` and `1`, run through the same tagging step as any `Int` (see [integers](#integers)), so the raw word is `(n << 1) | 1`, i.e. `1` for `false` and `3` for `true`. There is no heap cell, no constructor tag, and no branch to distinguish a `Bool` from any other immediate at the value level. A conditional on it is a native compare-and-branch on the raw word, and `dup`/`drop` skip it as they do any immediate.

### 14.2 Cell Layout {#cell-layout}

A heap cell is a three-word header followed by its fields.[^cell-bytes-guard]

| Offset | Field      | Meaning                                                           |
| ------ | ---------- | ----------------------------------------------------------------- |
| 0      | `refcount` | number of live references to this cell                            |
| 8      | `tag`      | constructor tag, reserved values mark String and bignum cells     |
| 16     | `arity`    | number of fields (or byte length for a String)                    |
| 24     | `fields`   | `arity` words, each a value or pointer (UTF-8 bytes for a String) |

Constructor tags follow declaration order (for `Option(a) = None | Some(a)`, `None` is 0 and `Some` is 1). Two tag values are reserved, marking cells whose payload is raw bytes or limbs rather than child values:

| Tag          | Cell                                      |
| ------------ | ----------------------------------------- |
| `0x53545200` | String (UTF-8 bytes)                      |
| `0x42494700` | bignum (limbs, see [integers](#integers)) |

The collector and the reuse pass (see [reference counting and FBIP reuse](#reference-counting-and-fbip-reuse)) read the tag to avoid recursing into them.

[^cell-bytes-guard]: Every cell allocation routes its size through one overflow-checked chokepoint, `prism_cell_bytes`, which rejects a negative field count and aborts (via `__builtin_add_overflow`/`__builtin_mul_overflow`) if the header-plus-payload word count, or its conversion to bytes, would overflow `size_t`, so a corrupt or oversized arity can never produce an undersized allocation.

### 14.3 Reference Counting {#reference-counting}

LLVM inlines the word checks in `prism_rc_inc.word` and `prism_rc_dec.word`. An immediate or unit needs no reference count. An ordinary cell can be retained or released in place if it stays live. Marked cells and final releases go through the runtime. Setting `PRISM_RC_STATS` routes count operations through the runtime for measurement.

Decrement to zero frees the cell, but freeing is _iterative_, not recursive: the dead cell's now-zero refcount word is reused as a link field in an intrusive worklist of cells pending free, so a structure of any depth is reclaimed in constant auxiliary space without growing the C stack.[^rc-hour] A string or bignum tag short-circuits the child traversal.

[^rc-hour]: Unlike a collector, which comes for your values at an hour of its own choosing, reference counting frees each one at a moment fixed in advance and knowable from the source. Whether it is more restful to know exactly when everything you have allocated will die is not addressed here.

### 14.4 In-Place Reuse {#in-place-reuse}

The reuse pass of [reference counting and FBIP reuse](#reference-counting-and-fbip-reuse) emits two runtime calls. `prism_reuse_token(v)` inspects a cell about to be dropped: if it is uniquely owned (refcount 1), it drops the cell's children and returns the shell as a token, leaving the live-cell count untouched. Otherwise it decrements and returns null. `prism_reuse_alloc(token, n)` overwrites the token's header for the new constructor when the token is non-null, and falls back to a fresh allocation when it is null. A uniquely owned spine is therefore mutated in place, and a shared one transparently copies.

### 14.5 Arena Substrate {#arena-substrate}

The region allocator is on the canonical runtime manifest and rides with the memory core, so it links into every native program. CI also compiles and runs its standalone self-test. It is a block-chained bump allocator with create, aligned allocate, reset, destroy, and usage operations, and it knows nothing about Prism cells, reference counts, or handlers. The runtime keeps a stack of open regions: `arena_enter` pushes one, `arena_exit` pops and reclaims it, and `prism_bump(n)` carves a cell from the innermost open region (falling back to `prism_alloc(n)` when the stack is empty), so the `alloc`/`InitAt` lowering allocates from a region exactly where the [arena-allocation](#arena-allocation) pass reified it.

A region cell carries an arena-owned marker in its reference-count word, kept out of the tag word so match dispatch, which compares tag words directly, never sees it. `prism_rc_inc`, `prism_rc_dec`, the child-scan decrement, and the reuse-token path all treat a marked cell inertly, so `dup`/`drop` are no-ops inside a region, the region stays the cell's sole owner, and no `rc == 1` uniqueness fast path ever mistakes a shared region cell for unique. Each region cell is also threaded onto an intrusive per-region list. At `arena_exit` the runtime deep-promotes every arena-owned cell reachable from the activation's result into ordinary reference-counted cells (so a value may outlive its region for the cost of a copy, never a use-after-free), walks that list to release the reference-counted children the region's cells own, and returns the whole block chain in one pass. The promotion walk forwards as it copies: a copied region cell temporarily records its copy's address in the tag word, so a cell reached along several paths is copied once and the one copy shared. A nested walk restores the original tags before returning because cells from an enclosing region can still be in use. Sharing inside the region therefore survives promotion instead of being expanded into a tree, which is the difference between linear and exponential cost when the escaping value is a diamond. The walk is iterative over an explicit worklist, like the child-scan decrement, so depth costs no C stack.

### 14.6 Integers {#integers}

A small integer is an immediate, `(n << 1) | 1`. An operation whose fixed-width result would overflow promotes to a **bignum**: a cell tagged `0x42494700` storing the value in sign-magnitude form (sign and magnitude kept separate).[^bignum-limbs] Each surface arithmetic operation takes a fast path on two immediates with a checked-overflow primitive and falls back to magnitude routines (add, subtract, multiply, and a shift-subtract long division) that renormalize the result, demoting back to an immediate when it again fits. The surface `Int` is this unbounded integer. The `I64` and `U64` lanes are raw machine words and wrap rather than promote.

[^bignum-limbs]: Its header word is a signed limb count whose sign is the value's sign. The magnitude follows as that many little-endian `u64` limbs (base-2^64 digits) with no leading zero limb. Zero is a count of zero with no limbs.

### 14.7 Strings {#strings}

A string is a cell tagged `0x53545200` whose field words hold its UTF-8 bytes inline, length-prefixed by the arity word and NUL-terminated for C interop. A string the program builds at run time is a counted cell, so the leak counter (see [instrumentation](#instrumentation)) accounts for it like any other allocation. A source literal is not: each distinct spelling is emitted once into the image as a static cell that every mention shares, marked in its count word so retain and release leave it alone and no uniqueness fast path ever mistakes it for unique. A literal inside a loop therefore allocates nothing, and static cells stay outside the live-cell balance by construction. Two indexing families coexist: `char_at`, `substring`, and `str_len` work in Unicode codepoints, walking the UTF-8 encoding (and so are `O(n)`), while `byte_at` and `byte_len` give `O(1)` raw-byte access for a scanner or hash. Source lint `L0109` reports a recursive scanner that calls `char_at` or `substring` at a computed position, since repeatedly walking from the start makes the scan quadratic. Byte indexing is the constant-time replacement when raw UTF-8 is the intended input.

Slicing does not copy. `str_slice` returns a window: a small cell tagged `0x53565700` holding a counted reference to the parent string and a byte offset and length into it, so a slice of three megabytes costs what a slice of three bytes costs and the parent stays alive exactly as long as some window still reads through it. A window is an ordinary counted cell, so the collector, promotion, and reuse paths need no special case for it, and windows never chain: slicing a window re-aims at the same parent rather than stacking a second indirection. Two properties follow from the representation and are enforced where the window is built. A window is taken only when both endpoints sit on a codepoint boundary, which is an O(1) test on the two bytes. A span that would split a character falls back to copying, which repairs the split exactly as a byte-level slice always did. So every window is itself well-formed UTF-8 and the codepoint family works through one unchanged. The bytes are not NUL-terminated, since they sit in the middle of someone else's payload, so the conversion to a C string is the one place that materializes a copy.

### 14.8 Instrumentation {#instrumentation}

Five environment-gated counters report to stderr at exit, leaving program stdout untouched. `PRISM_CHECK_LEAKS` reports the live-cell balance, which a clean run drives to zero. `PRISM_ALLOC_STATS` reports total cell allocations on one line and the bytes those cells cost on a second. Cells alone cannot see a payload that stopped being copied, because a string holds its bytes inline and a copy and a window onto someone else's bytes are both exactly one cell. `PRISM_REUSE_STATS` reports how many cells the reuse pass rewrote in place. `PRISM_EFFOP_STATS` reports how many `EOp` cells were allocated, which the performance gate asserts is zero on the fusion corpus. `PRISM_DRIVE_STATS` reports native effect-driver activity.

### 14.9 Growable Arrays {#growable-arrays}

The growable `Array(a)` (see [the standard prelude](./spec.md#the-standard-prelude)) is an ordinary cell, `{ rc, tag 0, arity cap+1, len, elem0 .. }`, with the length word stored odd-tagged (low bit set, so the collector skips it as an immediate per [value representation](#value-representation)) and unused slots held at zero. Because it is a normal cell, reference counting recurses into its live elements with no special case. Every array operation borrows its array argument. `array_get` returns a counted element. `array_set`, `array_push`, and `array_pop` write in place when the array is uniquely owned (refcount 1) and copy otherwise, so functional array code runs as mutation exactly when ownership permits. `array_push` doubles the capacity when full, making appends amortized O(1). The prelude's `HashMap` is a separate-chaining hash table layered on this array, with an FNV-1a hash written in Prism (so iteration order is a deterministic function of the inserts). It is library code, not a runtime primitive. The byte buffer behind `Bytes` and the string builder follow the same rule.

Ownership is a property of the whole program, not of the loop that does the updating. An accumulator threaded through a queue of pending continuations is not uniquely owned where it is updated, so the in-place path does not fire and each step copies what has accumulated so far: an accumulation that is linear when its enclosing code fuses is quadratic one effect row away, and the two read identically in the source. Representation selection is a cost decision and never changes what a program computes (see [effect lowering](#effect-lowering)), so no oracle that compares outputs can see the difference and only an allocation counter can. The [performance gate](#lint-telemetry-and-parity) therefore pins the allocation slope of the readers that would otherwise regress in silence, measured in cell bytes rather than cells because a copy and an alias cost the same single cell.

### 14.10 Primitive Sort {#primitive-sort}

`sort` is a runtime primitive (`prism_sort_prim`) that borrows a list and returns it sorted, dispatched on a key kind. Arbitrary-precision `Int` keys use a bignum-aware stable bottom-up merge sort, ping-ponging between two buffers. Fixed-width keys use a radix sort over a derived key. When the input spine is uniquely owned, the sorted heads are written back into the existing cells with no allocation. A shared spine is copied with its elements shared. The `Cons` and `Nil` tags are read off the input spine, so no list layout is baked into the runtime.

### 14.11 Input, Output, and Randomness {#input-output-and-randomness}

The runtime provides the impure primitives. World reads live behind raw `prim_*` calls: console input (`prim_read_int`, `prim_read_line`), text and byte file reads plus existence checks (`prim_read_file`, `prim_read_bytes`, `prim_file_exists`), seeded randomness and fresh entropy (`prim_rand`, `prim_entropy`), process data (`prim_getenv`, `prim_args_count`, `prim_arg`), and the real wall and monotonic clocks (`prim_wall_now`, `prim_mono_now`). Surface wrappers perform the matching `Console`, `FileSystem`, `Random`, `Entropy`, `Env`, or `Clock` operation. The default `run_io` handler discharges the first five families into real-world calls. `Time.run_clock_real` does the same for the two physical clock reads while keeping logical `now` and `sleep` virtual.

Console output has an interceptable `Output` seam: `print` and `println` route through it when replay or a replaying incremental driver must suppress an already-observed prefix, and the ordinary `run_io` path fuses those operations back to direct primitives. File writes (`write_file`, `write_bytes`, `append_file`, `remove_file`), `system`, and stderr output remain direct `IO` builtins. Randomness is a SplitMix64 generator: `prim_rand` advances it and `srand` seeds it, so a seeded run is deterministic and reproducible. `prim_entropy` is deliberately fresh and excluded from `replayable`. The parity corpus runs every clean, on-platform program it can compare at a process boundary. Interactive and off-platform filesystem/environment cases are excluded by the exact, test-pinned `CORPUS_SKIPS` inventory rather than by a blanket ban on world-facing code.

### 14.12 Elementary Functions {#elementary-functions-runtime}

Floating-point transcendentals are owned rather than borrowed from the platform, because the [determinism contract](#content-addressed-core) does not survive a math library that rounds the last bit differently on two systems. `sin(large)`, `pow(edge, edge)`, or argument reduction near a multiple of `pi/2` can differ by one ULP between glibc, macOS, BSD libm, and compiler-emitted libcalls. That is enough to break the parity oracle: a content-addressed compiler cannot say "same source, same core, same backend contract" if the final bit is delegated to whichever C library happened to be installed. Prism therefore treats elementary functions like the runtime ABI, not like an ambient host service.

The implementation is a vendored double-precision subset of musl's `libm`. musl is a pragmatic fit here: the code is small, permissively licensed, already split into plain C translation units, and has no dependency on a platform `-lm` once the handful of internal support routines are carried with it. Prism keeps the fork intentionally shallow. The public musl symbols are renamed under `prism_v_*` so they cannot collide with the host libm. A thin wrapper exposes the stable `prism_m_*` wrapper surface that the compiler and interpreter call. Local patches are limited to portability glue such as replacing musl-only headers/macros and supplying the hardware IEEE `sqrt` helper for the vendored routines.

Every elementary function routes through that wrapper surface: the unary `sin`, `cos`, `tan`, their inverses and hyperbolics, `exp`/`exp2`/`expm1`, `log`/`log2`/`log10`/`log1p`, and `cbrt`, and the binary `pow`, `atan2`, `hypot`, and `fmod`. The boxed-float shims described under [value representation](#value-representation) unbox their arguments, call the wrapper, and rebox. The native backend emits calls to the same `prism_m_*` symbols, the vendored sources compile into one embedded archive, and the driver materializes and links that archive into generated programs. The host interpreter reaches the same wrappers by FFI because the compiler binary links the same runtime. The result is bit-identical native/interpreter behavior by construction rather than by a rounding coincidence, which is exactly what the parity oracle over float programs checks.

We compile with `-ffp-contract=off` to preserve the two roundings in `a*b+c`. The [language specification](spec.md#limits-of-determinism) tells you what a program may observe.

## 15. Verification {#verification}

“Did it compile itself?” is an excellent question. “Did it compile itself correctly?” is a somewhat longer one.

**Check the structure.** The Core verifier checks bindings, types, effects and calls. `Lower.Verify` checks the suspension machinery. `Ownership.Balance` checks reference transfers and `Machine.Verify` checks the blocks and operands of the direct backend. If a pass changes addition to subtraction, the result might still pass every one of those checks.

**Compare executions.** The `compiler-differential` package generates a program, runs it through the interpreter, LLVM and the two direct native allocation strategies, and compares the observations. Each route gets its own build options. If one compiler accepts a case and another refuses it, that's already a disagreement. Reduce the program while preserving the failure and save enough information to replay it. Agreement is useful evidence, especially when the routes take different paths. They can still all agree on a bug in the parser.

**Check the checkers.** A mutation test deliberately breaks something. If the test suite stays green, we've learned something about the suite. A metamorphic test changes a program in a way that ought to preserve an observation and checks that it does. A good example is renaming a bound variable without capturing another one. Neither technique covers transformations we didn't think of.

**Compare builds.** [Bootstrap](#bootstrapping-and-self-hosting) compares independently built stages down to executable bytes. A reproducible compiler can faithfully reproduce its mistakes.

### 15.1 The Lean Model {#the-lean-model}

The Lean model defines a fragment of Core, a CEK machine, replay rules and checks on certificates. A proof is about those definitions and its stated hypotheses. In particular, there is no proof here of the entire type checker, native runtime or code generator.

### 15.2 The Model as a Differential Oracle {#the-model-as-a-differential-oracle}

For a term in the common fragment we can evaluate it in the model and compare the result with the implementation. First establish that the term is in the fragment. Refusing to model a builtin is a very different result from returning the wrong integer.

### 15.3 Function Contracts {#function-contracts}

Ordinary checking makes sure a [contract](spec.md#function-contracts) is well formed. `prism verify FILE` asks an external solver to look for a counterexample. If it finds one, inspect the inputs. If it reports `unsat`, the conclusion depends on both the translation and the solver. `--solvers` and `--require-agreement` let you require agreement from more than one solver.

If the solver runs out of time, you can take a contract to Lean. Say `inc` has a precondition and two postconditions. Run `prism extract lean Main.pr inc --contracts --out Goals.lean` and import `Goals` in your proof file. You get `PrismContracts.inc.ensures1` and `PrismContracts.inc.ensures2`. Both take the precondition as a hypothesis and use the extracted definition of `inc`. You still have to prove them.

This works for the linear integer and Boolean fragment shared by the verifier and the extractor. Add `--json` to see the solver query beside each open goal.

### 15.4 Totality {#totality-checking}

A recursive call on a smaller piece of the input can give a structural termination argument. For an integer measure, check that it stays non-negative and decreases at each recursive call under the conditions that reach it. If we can't establish the claim it stays pending. A programmer's explicit assumption stays visible as an assumption.

### 15.5 The Assurance Matrix {#assurance-matrix}

| Question                                | Evidence                                      | What could still go wrong?             |
| --------------------------------------- | --------------------------------------------- | -------------------------------------- |
| Is the output well formed?              | Independent structural check                  | A well-typed wrong answer              |
| Did these runs agree?                   | Output, exit status and recorded observations | A shared bug or an untested input      |
| Would we catch a particular mistake?    | Mutation and metamorphic tests                | A different mistake                    |
| Can the compiler reproduce this build?  | Matching stages with pinned inputs            | A reproducible bug                     |
| What holds for every term in the model? | A Lean theorem with its hypotheses            | A gap between model and implementation |

## 16. Optimization {#optimization}

Suppose we have `map(f, map(g, xs))`. We might like to get rid of the intermediate list. We might also like to know what `f` and `g` are, so we can get rid of the indirect calls. Those are two different optimizations, and there's a perfectly good reason to do one without the other.

### 16.1 Fuse {#pass-fuse}

Try it with two functions that print their arguments. In the original program all the calls to `g` finish before the first call to `f`. A single loop would interleave the prints. So fusion needs evidence that the change of order is safe. The compiler considers fusion as part of callback specialization.

### 16.2 EraseNewtypes {#pass-erase-newtypes}

A wrapper with one field looks like an obvious candidate for erasure. Before you go deleting the constructor, though, consider the code on the other side of a module boundary that expects to take it apart. The current Core pipeline has no separate wrapper erasure pass.

### 16.3 Specialize {#pass-specialize}

A polymorphic definition can have hundreds of callers and only two distinct instantiations. `Optimize.Specialize` collects requests for workers, keyed by the definition and its type and effect row arguments. Calls with the same key can use the same worker. When we make the copy we substitute both kinds of arguments and give the bindings fresh names.

### 16.4 HoSpecialize {#pass-ho-specialize}

Now take `map(square, xs)`. Knowing the element type tells us very little about the cost of the call in the loop. Knowing the callback is `square` lets us make a worker that calls it directly. There's still a perfectly good generic `map` for the caller who got a function from somewhere else.

### 16.5 ExactSize {#pass-exact-size}

Knowing the length of `xs` also tells us the length of the result of `map`. Try the same argument with `filter` and all we get is an upper bound. This distinction matters if you're about to allocate a buffer. There's no standalone `ExactSize` pass in the schedule below.

### 16.6 Simplify (Gentle Simplifier) {#pass-simplify}

The simplifier does the small local rewrites that make the other passes worthwhile. For instance, once we know which constructor we're scrutinizing, we can pick the matching arm. We still owe the caller any work needed to evaluate the fields, even the ones the pattern ignores.

### 16.7 Inline {#pass-inline}

Inlining puts a copy of the callee in the caller's scope. This costs code space, so the inliner looks at the size and uses of the body. The payoff often comes one pass later when the simplifier can finally see the constructor on the other side of a call.

### 16.8 Cse {#pass-cse}

Common subexpression elimination is called `Share` in the implementation. To reuse a result we need a binding that's in scope on every path to the second occurrence. And two calls to `read_line()` are a particularly poor candidate for sharing, however alike they look on paper.

### 16.9 The Optimizer Fact Domain {#optimizer-fact-domain}

`Optimize.Facts.inspect` walks a body and collects the information the rewrites ask for, including use counts, inspected variables, calls, cost and effects. The facts belong to that particular body. If we inline the sole caller of a local function, yesterday's use count is already wrong. `Optimize.describe` pairs the new facts with the rewritten definition and its source span.

### 16.10 Optimization Levels {#optimization-levels}

`Driver.Native` chooses the early passes. Here they are in execution order.

| Level | Core passes                                             | Callback specialization and fusion |
| ----- | ------------------------------------------------------- | ---------------------------------- |
| `-O0` | Verify the linked module                                | Off                                |
| `-O1` | Simplify                                                | On                                 |
| `-O2` | Simplify, Specialize, Inline, Simplify, Simplify, Share | On                                 |

Yes, we run the simplifier twice in a row. A rewrite can expose another redex. The list in `Optimize.pipeline` puts a bound on how many times we go looking.

There's a wrinkle if you're comparing a dump with the machine code. At `-O2` the compiler can still specialize handlers and constructors on the way to lowering. It skips that step on the stepwise route. The saved Core is independent of that choice.

### 16.11 Controlling the Pipeline {#explicit-pass-lists}

To narrow down a suspicious rewrite, start with a short list and add passes back one at a time.

```sh
prism build Main.pr --passes simplify,inline,simplify -o small
```

The names are `simplify`, `specialize`, `inline`, `cse`, `callbacks` and `fusion`. Include `callbacks` when trying out fusion.

### 16.12 Controlling LLVM Codegen {#controlling-llvm-codegen}

`-O` controls Prism. `--backend-opt` controls Clang on the LLVM route. To see what Clang makes of the same Core at two different settings, keep the first knob still.

```sh
prism build Main.pr -O2 --backend-opt 0 -o plain
prism build Main.pr -O2 --backend-opt 2 -o fast
```

### 16.13 Lint, Telemetry, and Parity {#lint-telemetry-and-parity}

Each pass hands its result back to the verifier. A program can be impeccably well typed and still compute the wrong answer, so there's a second check. `--verify-opt` compares bounded observations of the intermediate programs. `--opt-stats` helps tell whether the pass you're investigating actually did anything.

To see why a loop kept its original implementation, ask for missed optimizations.

```sh
prism build Main.pr -O2 -Wmissed-optimization
prism build Main.pr -O2 --optimization-remarks=json
prism why slower Main.pr
```

The build flags replay the selected optimization passes and write warnings or a JSON array to standard error. They run an extra compilation through ownership analysis and are off by default. `why slower Main.pr` runs the same analysis at `-O2` without linking. Add `--json` to read the array on standard output. Each warning points to the enclosing declaration in the entry file. Repeated reasons in one function appear once.

| Code  | What the compiler could not establish                               |
| ----- | ------------------------------------------------------------------- |
| W0401 | Float intermediates can stay unboxed across a loop iteration.       |
| W0402 | A local state loop can carry its state in tail-call arguments.      |
| W0403 | A buffer update can reuse storage without copying a retained value. |
| W0404 | A data callback can use a specialized direct call.                  |
| W0405 | A list producer and consumer can safely run in one traversal.       |

For example, a loop that prints on every iteration can trigger W0402. Moving the print after the loop changes what the program does. Keep the print where it belongs if those intermediate values matter. These warnings describe compiler decisions. Profile the program to measure their cost.

`prism lint` judges source rather than Core. Rule `L0110` rejects a module longer than 1000 lines. A package can choose its own limit in `prism.pr`:

```prism,ignore
fn config() : Project =
  { project("demo", "0.1.0")
  | authors = ["Ada Lovelace"]
  , maintainers = ["Ada Lovelace"]
  , license = MIT
  , max_module_lines = 1500
  }
```

`prism.toml` spells the same setting `max-module-lines` under `[lints]`. A file that has to stay long can opt out with `-- lint: allow-file(L0110)`.

## 17. The Interactive Shell {#the-interactive-shell}

Run `prism` without arguments. Try giving a function a free variable and then calling it a few lines later.

```text
prism> let x = 40
40 : Int
prism> let g = \(n) -> n + x
<function> : (Int) -> Int
prism> g(2)
42 : Int
prism> it + 1
43 : Int
```

The shell keeps a session with the definitions, their types and the values the interpreter has computed. The closure needs the binding for `x`. You can see why saving the text printed at the prompt wouldn't be much use here. `Show` is for displaying a value. The next expression gets the value itself.

By default the CEK machine evaluates the expression, including ordinary console IO. Try `:set +s` to see how long that takes. Compiling an expression with LLVM is an explicit choice, `:set backend llvm`. The interpreter won't quietly fire up a linker halfway through your session.

Use `:type g` to inspect the type, `:core g(2)` to see the elaborated expression and `:browse` to find out what's in scope. `:load File.pr` loads a file and `:reload` picks up your edits. The full list is at `:help`.

## 18. The Formatter {#the-formatter}

If you're curious what the formatter would do, try `prism fmt --stdout Main.pr`. To ask the same question in CI use `prism fmt --check Main.pr`. It reports a difference without rewriting your file.

## 19. Documentation Generation {#documentation-generation}

Put a `-- |` comment above a definition and run `prism docs Main.pr --out site`. The compiler has already done the awkward bit of working out which definition the comment goes with and what its type is. `prism docs --stdlib` takes the installed library as its input.

This book takes a slightly different route. It's written in Markdown and built by mdBook. A preprocessor checks the Prism examples and adds highlighting and type information. That's why you can hover over a name in an example without first compiling the book in your browser.

## 20. Editor Integration {#editor-integration}

Try changing an argument in the [playground](https://sdiehl.github.io/prism/play/) from an integer to a string. The editor can underline the offending expression before you press Run. Highlighting needs tokens, hover information needs types, and running the program needs code. The browser can ask the compiler for each of these separately.

## 21. Content-Addressed Core {#content-addressed-core}

Suppose you change `inc(x) = x + 1` to `inc(y) = y + 1`. You've certainly changed the file. Have you changed the function?

To give a definition an address we number bound variables by position and leave out spans and comments. References to other definitions contribute their addresses. Change the `1` to a `2` and the address changes, and so do the addresses of the functions that call `inc`. We get a Merkle DAG for our trouble.

There's a small hitch. If `even` calls `odd` and `odd` calls `even`, which do we hash first? We take the strongly connected component as a unit. References within the component use local positions and references leaving it have addresses we already know. The definition envelope records which member we wanted. `Store.Object` distinguishes positions in the encoding from the semantic classes used to address the members.

This is a useful notion of identity precisely because it's quite modest. You can write two implementations of factorial that agree on every input and get two different addresses.

### 21.1 The On-Disk Store {#the-on-disk-store}

Run `generation=$(prism store produce objects Main.pr)` and then `prism store read "$generation" main`. Use the directory the first command prints, including the digest at the end. The name lets us look up an address in a namespace. The address lets us check the object we got back. An object claiming to have a particular digest is hardly independent evidence of its contents, so the reader checks the encoding and recomputes the addresses.

After an edit, `prism store refresh objects Main.pr` publishes a new generation. Definitions with the same address can share their old objects.

### 21.2 Bounded Storage and Reclamation {#storage-reclamation}

Run `prism store gc --dry-run` to see what would go. `--days` sets the age threshold. `Store.Collect` checks the inventory before it starts deleting stale entries. A broken inventory is a particularly bad time to guess that an object is unused.

### 21.3 Verification Caching {#verification-caching}

The answer to “did this check succeed?” is much smaller than the checked program. The compiler saves a receipt for a successful check. A failed check doesn't earn one, and a receipt won't give the code generator a typed tree to compile.

### 21.4 Incremental Compilation as a Query {#incremental-compilation}

Run `prism check --stats Main.pr` twice. Now edit the body of an imported function and try again. The importer cares about the interface it saw. If that digest stays put, the check can stop propagating there, even though a build still has to pick up the new body. Try `prism why rebuild Main.pr` to investigate a miss or `prism check --no-cache Main.pr` to start without the receipt.

### The prepared prelude {#the-prepared-prelude}

The prelude is one of the inputs to checking a module. A warm interactive session can keep its environment around. A fresh command doesn't get a snapshot of that environment from a check receipt.

Run `prism check --watch --stats Main.pr` while editing a file. After the first check, `specialized` means the checker reused the prepared library and checked the new body. Undo a recent edit and `answer` means it reused one of the last four successful checks. Changing an import or dependency can force a fresh environment. Errors leave the watcher running. The time excludes waiting for the next save. Use `--no-cache` for fresh checks or `--json` for a fresh diagnostic array on each save.

### 21.5 The Kont Envelope {#the-kont-envelope}

The [counting example](spec.md#suspend-and-resume) stops just as we're about to call `count` for the fourth time. What would you put in the file so we can pick up there tomorrow?

`Tool.Checkpoint` writes a versioned `prism.kont/1` envelope. It commits to the program, the inputs, the cut and the observations up to that point. On resume we check the envelope and reconstruct the machine by replaying the prefix with the pinned inputs. We check that we got back to the expected point before releasing any new output.

There's a trade here. We don't have to explain to tomorrow's process what a pointer into today's heap meant. We do have to pay for the first three calls again. Printing their output again would be a bug.

#### Teleport over TCP {#teleport-over-tcp}

What if we already know which bit of the computation we want to send? In [the TCP example](https://github.com/sdiehl/prism/blob/main/examples/fixtures/net/teleport_tcp.pr) we count to five in one process and finish counting in another. Here's the cut.

```text
fn cut(from : StepId) : Result(Unit, MoveError) ! {Placement, IO | e} =
  teleport(\() -> rest(from))
```

The closure captures `StepId(6)`. The example declares `StepId` as an opaque wrapper around an integer and [derives `Portable`](spec.md#coeffect-portable). The receiver already has the code for `rest`. It can start at six without replaying the first five calls. In particular, we don't send the [checkpoint](#the-kont-envelope) we just made.

Build the example once from the repository root. Use the same executable in both terminals on the same CPU architecture. Start the receiver first.

```sh
prism build examples/fixtures/net/teleport_tcp.pr --backend native -o counter
./counter receive
```

It prints a loopback address. In the other terminal, substitute the port it printed for `49152`.

```sh
./counter send 127.0.0.1:49152
```

The sender prints `step 1` through `step 5` and the receiver prints `step 6` through `step 10`. Compare that with `./counter whole` in one terminal.

So where's the TCP bit? It's in the handler. The same `scene` that counts to five can run under `run_here` or under this definition from the example.

```text
fn to_tcp(
  address : String,
  chunk : Int,
  action : () -> a ! {Placement, Net, IO | e}
) : a ! {Net, IO | e} =
  handle action() with
    place(envelope) resume k => k(deliver(address, chunk, envelope))
    return r => r
```

`deliver` writes a four-byte big-endian length followed by the sealed bytes. The reader accepts frames up to 1 MiB, collects the pieces and closes the connection. Only then does the receiver call `land`. To see why both ends have loops, add `slow` after `receive` and after the address on the sending side. The example now asks for one byte at a time.

Watch the two reports on standard error. `place Ok(())` means the sender finished writing. The receiver can still reject the envelope, for instance with `Teleport.Foreign` if you changed the program and rebuilt only one side. On success you'll see `land ok`. There's no acknowledgement going back over the socket. This example is for trusted peers on loopback. It doesn't authenticate the sender.

### 21.6 Source, Surface, and Core Identity {#three-identities}

Different tools ask slightly different versions of the question we started with.

| Identity            | What can change without changing it?                                    |
| ------------------- | ----------------------------------------------------------------------- |
| Source bytes        | The location of the file                                                |
| Parsed surface form | Spacing between tokens that leaves the parse alone                      |
| Addressed Core      | The spelling of a bound variable, provided it still binds the same uses |

An editor needs the original bytes to put a squiggle in the right place. A store can happily share an object between two such files.

## 22. The Package Manager {#package-manager}

A package name answers the question “what do I ask for?” The lock answers the rather more interesting question “what did I get?” A tag can move. A content address can't.

Start with `prism pkg init` in an empty directory. The manifest describes the package and its dependencies. Use `prism pkg add` to bring in a dependency and `prism pkg why` when you're wondering how on earth a particular package got there.

The compiler has another useful view of the graph. `prism check --licenses` reports the licenses in the dependency closure. `prism pkg check-world` checks the packages together, which can catch problems you won't see by checking each one on its own.

## 23. Lineage {#build-lineage}

A trace tells you what happened on a run. A lineage graph lets you start at a particular output and work backwards. Which input did this result depend on? Which definition of the function did we use? The same address can turn up in a good many builds.

Ask for a graph with `prism run Main.pr --record lineage.trace --lineage run.prl`. `prism lineage show run.prl` gives you the lay of the land. Pick an output from the graph and pass it to `prism lineage why`. Following edges backwards is usually a good deal quicker than reading the entire trace from the top.

Checking a graph and reproducing a result are different jobs. `prism lineage verify` checks the evidence in the artifact. Ask for `--replay` if you want to run the replay check too.

## 24. Metaprogramming {#metaprogramming}

A nice thing about writing a program that writes programs is that sooner or later you get an error in a program you didn't write. Look in `Desugar.Reflect.splice_quotes` for the point where quoted syntax and its splices are put together. The result still has to go through the ordinary checks.

<a id="prism-as-a-library"></a>

## 25. Open Compiler {#open-compiler}

You can start poking around the compiler without building it. Save a small program, look at `:core` in the shell, then compare `prism dump machine` with `prism dump llvm` on the same file. Pick an operation that turned up in both and follow it back to the definition in `Core`.

If you're writing a tool, decide how much of the compiler you actually need. For a browser over definitions there's a [code index](#code-index). For checking a file there's `prism check --json`. Neither requires your program to know how many fields a Core binding has. If you do need to change Core itself, the [phase map](#phases) is a good place to start.

## 26. Bootstrapping and Self-Hosting {#bootstrapping-and-self-hosting}

We've now explained how to compile a Prism program assuming you happen to have a Prism compiler lying about. Where did that one come from?

The original compiler was written in Rust. It got the first compiler written in Prism off the ground. From there we can use an installed predecessor to build its successor. The rather pleasing consequence is that the previous answer to this question fits in a single executable.

Call the installed compiler stage 0. Have it compile the new sources to get stage 1. Run stage 1 on those same sources to get stage 2, and do it once more to get stage 3. It's stages **2 and 3** we compare. Stage 1 was built by a different compiler and has every right to look different.

The build pins the sources, library, runtime, target and optimization settings. The release check compares the executable bytes on each of macOS arm64, Linux arm64 and Linux x86-64. We compare like with like on each host. Nobody expects an ELF executable to equal a Mach-O file.

A fixed point tells us that another trip round the loop leaves the compiler alone. A compiler that consistently gets subtraction backwards could manage that too. That's why we also run the [other checks](#verification).

## 27. Command-Line Interface {#command-line-interface}

Here's a short tour. For the complete list run `prism --help`. The same trick works all the way down to `prism exec suspend --help`.

### 27.1 Commands {#commands}

We'll use the same little program for most of the tour. Save it as `Main.pr`.

```prism
fn inc(n) = n + 1

fn main() = println(inc(41))
```

#### Top-level

```console
$ prism check Main.pr
$ prism run Main.pr
42
$ prism build Main.pr -o hello
$ ./hello
42
```

For a test, put this in `Arithmetic.pr` and run `prism test Arithmetic.pr`.

```prism
import Test (..)

test fn simple() = expect(1 + 1 == 2, "arithmetic")
```

If you're wondering how a program that only adds one got an IO effect, try `prism why effect main IO Main.pr`. Now ask the same question about `inc`.

#### `prism patch`: digest-pinned semantic edits

Put `fn inc(x) = x + 2` in `Replacement.pr`. We can propose an edit without touching `Main.pr`.

```sh
prism patch create Main.pr inc Replacement.pr > change.json
```

Look at the base namespace in the file. If someone changes the program while we're discussing the patch, we can tell which version the proposal was about.

#### `prism exec`: recorded and suspended execution

```console
$ prism exec interpret Main.pr
42
$ prism run --record demo.trace Main.pr
42
$ prism exec replay Main.pr demo.trace
42
```

Run `prism run Main.pr --durable work.log` to resume an interrupted program. Use the same command and journal each time. Prism replays the committed prefix silently, then continues live. It records an intent before each file or console write. If the program dies before recording the result, Prism stops with `E7501` and a journal-local request key. Check the destination before deciding how to recover. Deleting the journal and starting again can repeat a write.

This covers process crashes. It cannot reconstruct a missing receipt from an older journal or undo a write to the outside world. The linked SQLite package offers `transaction_once` for writes that can store the result in the same transaction as the change.

Edited the program since the crash? Prism checks the program and library before resuming. New journals also keep fingerprints so the error can name changed definitions. To try the edit, give it a fresh journal.

```sh
prism run Main.pr --branch-from work.log --durable edited.log
```

The edited program has to ask for the same inputs and make the same writes through the saved prefix. Prism supplies the old answers and skips the writes. A mismatch stops the branch before it creates `edited.log`. Once the prefix agrees, new effects run live. Resume that branch with `--durable edited.log` alone.

For cooperative tasks, `packages/durable` provides `run_timed`, `wait_until`, `delay_ms` and `retry`. A retry starts with attempt zero and only retries an explicit `Err`. Pending timers keep their wall-clock deadlines across restarts. Ties wake in registration order. Prism rebuilds the fibers by replaying the program from the start. It checks the pending deadlines at each wake, so a completed wait costs no extra sleep.

To try a different input, start with a program such as `fn main() = println(read_line())`. Record it once, then use the event number from the timeline. Event numbers start at one and include outputs.

```sh
printf 'yes\n' | prism run Main.pr --record yes.trace
prism exec timeline Main.pr yes.trace
prism exec branch Main.pr yes.trace --at 1 --reply '"no"' -o no.trace
prism exec diff Main.pr yes.trace no.trace
prism exec replay Main.pr no.trace
prism exec test Main.pr no.trace
```

The reply is JSON. Use a string for text, a hex string for bytes, a number for an integer and a boolean for a file existence check. Outputs and writes cannot be edited. Use a fresh output path. Each trace contains the entire prefix and can run without its parent. Keep recordings private because they can contain file contents, environment values and other sensitive inputs.

By default a branch uses only the next recorded answer and checks the operation and its arguments first. A new request stops the branch at that source location. To permit a live read, pass one capability explicitly, for example `--allow FileSystem.read_file`. This permits **any path** requested through that operation. The first new read discards the unused suffix. Up to 64 live reads of that capability are allowed. Writes never run live.

The timeline shows the enclosing definition and Core step. The comparison reports the first changed event, output and writes, the net effect on files, termination and deterministic counts of steps, events and writes. File effects describe changes relative to the initial files, without inspecting the current filesystem. Use replay to see the actual output.

These commands require a sealed native recording and the original program and library. The Core evaluator must reproduce the recording within its one-million-step budget. The compiler also replays a proposed branch natively before saving it. `exec test` repeats both checks offline and fails on disagreement. When Core inspection is unavailable, `exec debug` can still show the native event log.

To send the run to a friend, first check what you'd be sending. `review` lists event numbers and payload sizes without printing the values. Check the entry file too. An ordinary export includes its text.

```sh
prism exec review yes.trace
prism exec export Main.pr yes.trace -o run.prt
prism exec export Main.pr no.trace --parent run.prt -o no.prt
prism exec open no.prt --source
prism exec open no.prt --parent run.prt --debug
```

Your friend only needs `no.prt`. They can play back the observations and step through them with `--debug`. Give them the parent too and Prism checks the fork and shows the two replies. Opening a [portable recording](spec.md#portable-recordings) never runs its source. Keep the native trace if you want to check the program again with `exec test`.

If an input could be private, record with `prism run Main.pr --record demo.trace --private-inputs`. The trace ends before the first argument value, environment lookup, file read, existence check, console input or entropy read. The program still runs and can print or save its own data. Ordinary recording also cuts off at common credential names such as `API_KEY` and `GITHUB_TOKEN`. Durable and lineage runs refuse those lookups.

To share less, use `prism exec export Main.pr demo.trace --redact 3 -o short.prt`. This drops event three and everything after it, since an innocent-looking print might echo the answer. Export always cuts at the first environment lookup. A cut recording leaves out the source and marks where playback stops. Export leaves the original private trace alone.

#### Time travel debugging {#time-travel-debugging}

A customer gets a discount of 20 on an invoice for 100. Somehow they end up paying 120. [Step through the example in your browser](debug/) or put this in `Invoice.pr`.

```prism,no_run
fn charge(price : Int, discount : Int) =
  let total = price + discount
  println(total)

fn main() =
  charge(100, 0)
  charge(100, read_int())
```

Record both sales. We only have to supply the discount once.

```console
$ printf '20\n' | prism run Invoice.pr --record invoice.trace
100
120
$ prism exec debug Invoice.pr invoice.trace
```

At the `(debug)` prompt, stop on the line that prints the total. Visit it twice, then go back to the first sale.

```text
break Invoice.pr:3
continue
locals
continue
locals
reverse-continue
locals
```

Here are the three answers, in order.

```text
locals: total : Int = 100, price : Int = 100, discount : Int = 0
locals: total : Int = 120, price : Int = 100, discount : Int = 20
locals: total : Int = 100, price : Int = 100, discount : Int = 0
```

At the second stop, try `last total`. Prism shows where the total changed from 100 to 120. Try `last local discount` and you'll see the discount change from 0 to 20. Go back to the first sale and neither change has happened yet.

The second call got both arguments right. The mistake is on line 2. Adding the discount happened to work on the first sale because the discount was zero.

Type `quit`. Keep the original file and change the `+` to a `-` in a copy called `Corrected.pr`.

```sh
prism exec compare Invoice.pr invoice.trace Corrected.pr
```

Prism reports a difference at event 4. The first sale printed a number and a newline, then we read the discount. The fourth event is the second total. Here we wanted the output to change, so the comparison fails. When a comparison succeeds it covers just the recorded run.

The debugger starts before the first observation. A source stop shows the bindings in scope **before** the selected computation. Use `list` to see how the observations are numbered.

| Command                                 | Action                                              |
| --------------------------------------- | --------------------------------------------------- |
| `line`, `back-line`                     | Move to the next or previous source line            |
| `call`, `back-call`                     | Move between source calls                           |
| `effect`, `back-effect`                 | Visit a handled operation or host event             |
| `break Main.pr:12`, `break fetch`       | Add a line or definition breakpoint                 |
| `continue`, `reverse-continue`, `clear` | Find the next or previous breakpoint, or clear them |
| `locals`, `stack`, `handlers`, `state`  | Inspect one part of the current scope or all three  |
| `next`, `back`, `goto 3`, `list`        | Navigate the numbered host observations             |
| `last count`                            | Find the last change to a cell named `count`        |
| `last local x`                          | Compare observations of the same lexical binding    |
| `last row counter`                      | Find the last recorded change to a SQLite row       |
| `verify`                                | Revisit every source stop and check the state       |

`last` searches back from the cursor. It skips assignments that left the value unchanged. If several cells share a name, it searches writes to all of them. With no writes it tries a local binding. Use `last local` to compare the same binding across calls, ignoring shadowing. Prism reports opaque or clipped values as unavailable.

For SQLite, read a receipt made with `Sqlite.row_receipt` during the run. `last row` shows the old and new rows at the point the program read the receipt. The debugger never opens the database.

When you open the recording, Prism checks the native run against the Core interpreter. It saves a checkpoint in memory every 16 source stops. Ask for the locals and Prism starts at the nearest preceding checkpoint, reads the answers from the recording and checks the result against the forward run. Going back over a file write never writes the file again.

Keep the original source, imports and library for source debugging. If Prism can't reconstruct the run within a million Core steps or 8,192 source stops, you can still step through the recorded events. A portable recording opened with `exec open --debug` also gives you event navigation only. The debugger never forces a suspended computation to show a value. Keep its output private.

#### What if a retry failed?

The example in `compiler/fixtures/replay/pages` fetches five pages from local files. It reads `b` twice. Let's make only the fifth request time out. In this example the handler translates the string `"timeout"` into the application's `Timeout` reply.

```sh
work=$(mktemp -d)
cp compiler/fixtures/replay/pages/* "$work/"
cd "$work"
for key in a b c d; do printf '%s' "$key" > "$key"; done
prism run Run.pr --record original.trace
prism exec branch Run.pr original.trace --at 5 --reply "$(cat timeout.json)" -o failed.trace
prism exec replay Run.pr failed.trace
prism exec test Run.pr failed.trace
```

`timeout.json` contains `[["FileSystem.read_file",["b"]],"timeout","timeout"]`. The first pair checks the operation and arguments at event five. The two replies answer that read and its retry. Leave off the second reply and Prism stops at the new request on line 12. Supply `"b"` instead and the retry succeeds. The report on disk stays untouched either way.

A script accepts up to 64 answers for the same keyed request. Every answer must have the expected type and the program must consume them in order. You can't combine a script with `--allow`.

For a program long enough to be worth stopping halfway through, try [suspend and resume](spec.md#suspend-and-resume).

#### `prism explore`: turn a recording into a regression test

What if we don't know which page will cause trouble? The program in `compiler/fixtures/replay/Partial.pr` has a deliberate bug. If the last page times out, it saves an incomplete report. Start in the repository root.

```sh
work=$(mktemp -d)
cp compiler/fixtures/replay/Partial.pr "$work/"
cd "$work"
for key in a b c d; do printf '%s' "$key" > "$key"; done
prism run Partial.pr --record good.trace
prism explore Partial.pr good.trace --budget 20 --forbid-writes
```

We told Prism one rule. After a fault, the program mustn't write anything. Prism tries each eligible answer in order, changing one per run. It finds the second read of `b`, at event five, and points to the offending `append_file` on line 11. The report on disk still contains `abcdb`.

```sh
prism exec open failures/1.prt --debug
prism explore Partial.pr failures/*.case --check
```

The second command fails. Delete the line beginning with `let _partial` and run it again. It passes. The test checks that the same request receives the fault and the program respects the rule. The corrected program can print something different.

Use a native trace or a complete `.prt` with the original trusted source. Prism never compiles source from the recording. It refuses redacted parents and recordings with environment replies. Each trial resumes from a Core checkpoint. A new request without an answer is inconclusive. An attempted write already breaks `--forbid-writes`, even if it has no recorded reply. A trap or nonzero exit also fails. The guest never gets live access.

For text reads, the default answer is `"timeout"`. Use it with a handler that understands that reply. Use `--fault empty` for empty text or `--fault busy` for a recorded SQLite success in the package's text protocol. Prism also tries a missing file for a positive existence check, empty bytes for a nonempty byte read and permission denied for a successful file write. Other events are skipped.

The budget covers mutation and reduction trials. Prism keeps the input prefix through the fault and shortens the remaining answers while the same failure reproduces. It checks each finding again from the start. Completed runs must agree with native replay. Traps and blocked writes leave a marked prefix in the `.prt`. The accompanying `.case` runs the property again offline. Keep both private and use a fresh directory with `-o` for another search.

Which answer mattered? Before fixing the program, compare the failing recording with the good one.

```sh
prism explore Partial.pr failures/1.prt --causes good.trace --forbid-writes --seed 7 --budget 20 -o pairs
prism exec open pairs/control.prt
prism exec open pairs/alternative.prt
```

Prism checks that the failure reproduces, then changes one answer at a time. It restores the good answer at the fault and tries alternatives at up to seven nearby requests. Both sides use the same recorded replies for matching requests, including randomness. The seed sets the first of three consecutive clock offsets. The budget limits the number of pairs. Keep both input recordings and `pairs/settings.json` to repeat the experiment.

The ranking shows how often the same failure recurred at the same source location. Each occurrence gets its own row, even for repeated reads of the same file. An unmatched request, an exhausted run or an untried alternative widens the bounds. The lower bound assumes all missing trials reproduce the failure and the upper bound assumes none do. A different failure counts separately. These bounds describe the alternatives Prism tried or planned. They say nothing about how often the bug happens in production.

#### `prism lineage`: explaining artifacts

```sh
prism run Main.pr --record lineage.trace --lineage run.prl
prism lineage show run.prl
prism lineage verify run.prl
```

Keep the graph around if you want to [trace an output](#build-lineage) later.

#### `prism pkg`: the package manager

Inside a [package](#package-manager), try `prism pkg audit` and `prism pkg check-world`. If you're setting one up from scratch, start with `prism pkg init`.

#### `prism store`: the content-addressed store

```sh
generation=$(prism store produce objects Main.pr)
prism store read "$generation" main
```

Look for `inc` in the dependencies. Read `inc` instead and you'll find `main` on the other side of the relation.

### 27.2 Flags {#flags}

To compare register allocation with stack slots, change just the backend.

```sh
prism run --backend native-stack Main.pr
prism run --backend native-scan Main.pr
```

For the two optimization knobs see [optimization levels](#optimization-levels). `prism build --help` lists the target and output options.

### 27.3 Dump Phases {#dump-phases}

Try the following on the same source file.

```sh
prism dump core Main.pr
prism dump core Main.pr --json > core.json
prism dump lowered Main.pr > lowered.json
prism dump machine Main.pr > machine.txt
prism dump llvm Main.pr > main.ll
```

The first command shows the program, including `main`, after simplification. Use `-O0` to see what elaboration produced. In the shell, `:core inc(41)` prints just the expression. For tools, `--json` emits the typed Core token stream at the same optimization level.

To inspect usage information, the three spellings are `usage-summary`, `usage-summary-md` and `usage-summary-json`.

### 27.4 Environment Variables {#environment-variables}

The installed executable carries its library with it. If you're working on the compiler, `PRISM_LIB` selects a library tree and `PRISM_FRONTEND` selects a frontend worker. Check those two before spending an afternoon debugging a change to the wrong copy of the prelude.

### 27.5 REPL Commands {#repl-commands}

Open [the shell](#the-interactive-shell) with `prism`. Try `:info List`, `:type Some(3)` and `:set`. For the full list type `:help`.

### 27.6 Typed-Hole Workflow {#typed-hole-workflow}

Sometimes you know the type of the answer well before you know what to write. Put this in `Widget.pr`.

```prism,compile_fail
type Widget = Widget(Int)

fn pick(base : Widget) : Widget = ?answer

fn main() = ()
```

#### Querying a Hole {#at-hole}

```console
$ prism check Widget.pr --at-hole
?answer at Widget.pr:3:35 : Widget
  base
```

Well, there's a `Widget` sitting right there in the argument list.

#### Filling a Hole {#fill}

`prism check Widget.pr --at-hole --fill` edits the file. In this case the body of `pick` becomes `base`. Have a look at the diff before going any further. Having the right type is a fairly low bar for being the function you meant.

#### Synthesizing a Hole {#synth-hole}

Before filling the hole you can also ask for a bounded search.

```sh
prism synth Widget.pr --at-hole answer --limit 3
```

Notice that the name on the command line leaves off the question mark. `--depth` controls how far the search goes and `--limit` controls how many answers you get back.

#### JSON and Deferred Execution {#hole-json}

Add `--json` to the query if an editor is reading the answer. `prism run --defer-holes Widget.pr` lets you exercise code that doesn't reach the hole. If execution does get there, there's still no value to return.

## 28. Diagnostics {#diagnostics}

Change `inc(41)` to `incc(41)` and run `prism check Main.pr`. The useful bit of the error is the underline under `incc`. In a file of two lines you could probably have found it yourself. In a file of two thousand, a line number and a good underline are worth quite a lot.

The compiler keeps the span with the diagnostic so a terminal can show you the source and an editor can highlight the same range. Use `prism check --json Main.pr` if you're writing the editor. That way you won't have to write a parser for little boxes drawn in Unicode.

### 28.1 Explaining a Code {#explaining-a-code}

The code for an unbound variable is `E2000`. Try `prism explain E2000`, or `:explain E2000` in the shell. The explanation has room for the usual causes and fixes without printing them every time you misspell a variable.

## 30. The Code Index {#code-index}

`prism index Main.pr -o index.json` gives you a document you can read without the compiler. Look up `inc` and follow the edge back to `main`. The index collects definitions, addresses, signatures and references. Use `--no-source` to leave out source text or `--stdlib` to index the installed library.

### 30.1 The Viewer {#code-viewer}

The [code viewer](https://sdiehl.github.io/prism/viewer/) is the first consumer. It searches modules, definitions, declaration members, and source text, then opens definitions as a working set of cards instead of replacing the current view. This follows the working-set approach explored by [Bragdon et al. (2010)](bibliography.md#bragdon-2010).

A card shows the signature, documentation, source, effect row and relations in both directions. The self-hosted lexer supplies highlighting for signatures and bodies. The viewer uses typed expression spans for hovers and declaration references for navigation. It identifies compiler primitives separately.

The viewer loads an index directly, including one supplied with `?src=<url>`, and does not run the compiler or load the WebAssembly build. To browse your own project, serve the index and any `?diff=<url>` overlay from the same origin as the viewer. Use direct links without redirects.

### 30.2 Revisions {#index-revisions}

Save the index as `before.json`, change `n + 1` to `n + 2`, and write a new index to `after.json`. Now run `prism index --diff before.json after.json`. You edited `inc`. Why did the address of `main` change? This is the dependency cone from [content addressing](#content-addressed-core) showing up in a code review.

### 30.3 Review State and Questions {#review-state}

The viewer stores read marks and notes locally against definition addresses. When the code changes, it can distinguish a reformat from an authored edit or a dependency change and ask for attention only when the recorded identity warrants it.

### 30.4 Occurrences {#occurrences}

Read a reference from its position in the source to its target and you have go-to-definition. Group the same references by target and you have find-references. This is why the viewer wants the compiler's idea of what a name means. Searching for the string `map` is going to turn up quite a few maps.

## 31. Warranty {#warranty}

Prism is released under the vanilla [MIT License](https://github.com/sdiehl/prism/blob/main/LICENSE). Which in lawyer speak is essentially, do whatever the fuck you like. Fork it, sell it, embed it in a toaster, put it in a spaceship. Whatever.

What MIT also means, in the traditional all-caps liturgy, is that the software is provided "as is", without warranty of any kind. Do take that clause seriously here. If you have downloaded software written by some random compiler nerd in London and you are expecting it to be production-ready, bug-free, or in any sense safe to put under real money, you must be truly, magnificently mad.

This is an experiment. The entire premise is to see how far one person can push modern language design as a hobby. Principal effect inference, content-addressed everything, a compiler that compiles itself and a computation that can finish counting in another process. The fun stuffz. It is one dude with a family, some late evenings, and an unreasonable amount of love for functional programming. It compiles. It even runs. Whether it should be anywhere near your infrastructure is a question the license already answered, in capital letters, and I am inclined to agree with it.

If it breaks, you get to keep both pieces, and you are welcome to return it for a full refund of the purchase price. If it works, that is frankly as much a surprise to me as it is to you. Enjoy responsibly.
