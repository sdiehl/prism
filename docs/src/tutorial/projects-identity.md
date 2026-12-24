# Projects and Content Identity

A tutorial should end with more than isolated snippets. This chapter assembles a small package, splits it into modules, runs its tests, and then inspects the content identities Prism assigns to its definitions.

## Create the project

Run the interactive initializer and choose `rainbow` as the package and directory name. Use `0.1.0` for the version, your own author and maintainer details, and the license you intend to publish under:

```shell
prism pkg init
cd rainbow
```

The project begins with a manifest and one source file:

```text
rainbow/
├── prism.pr
└── src/
    └── main.pr
```

The manifest is itself a Prism file. Its `config()` returns the `Project` the compiler builds, with `src/main.pr` as the default entry:

```prism,no_run
import Project (..)

fn config() : Project =
  { project("rainbow", "0.1.0")
  | authors = ["Your Name <you@example.com>"]
  , maintainers = ["you@example.com"]
  , license = "MIT"
  }
```

## Put pure domain logic in a module

Create `src/Colour.pr`:

```prism,no_run
pub type Band
  = Violet
  | Blue
  | Green
  | Warm
  deriving (Eq, Show)

pub fn band(wavelength : Int) : Band =
  if wavelength < 450 then
    Violet
  elif wavelength < 495 then
    Blue
  elif wavelength < 570 then
    Green
  else
    Warm

pub fn name(value : Band) : String =
  match value of
    Violet => "violet"
    Blue => "blue"
    Green => "green"
    Warm => "yellow, orange, or red"

test fn green_is_classified() =
  if band(530) == Green then
    ()
  else
    fail()

test fn warm_name_is_readable() =
  if name(Warm) == "yellow, orange, or red" then
    ()
  else
    fail()
```

A file is a module. `pub` exports a declaration. Declarations without `pub` are private to that file. The tests can still use private declarations in their own module.

Now replace `src/main.pr`:

```prism,ignore
import Colour (band, name)

fn main() =
  let wavelength = 530
  let result = band(wavelength)
  println("{wavelength}nm is {name(result)}")
```

The imported names come from `src/Colour.pr`. An unqualified `import Colour` would keep them behind `Colour.band`. `import Colour (band, name)` also brings those two exports into bare scope.

The complete project is checked in with Prism's documentation examples, so the multi-file version is tested even though this individual import block cannot run on its own.

## Check, test, and run

From the project directory:

```shell
prism fmt src
prism check
prism test
prism run .
```

The final command prints:

```output
530nm is green
```

`prism test` discovers `test fn` declarations throughout project-owned modules. A test passes by returning `Unit`. Calling `fail()` or leaving a fault unhandled fails it. Each test receives a fresh interpreter world, so effects and state cannot leak from one test to another.

Tests are deliberately production-neutral. Normal builds remove test declarations before module interfaces, executable Core identities, and native artifacts are computed. Improving a test does not change the program being shipped.

## Shrink and replay a failing property

Save this deliberately false property as `shrinking.pr` in a directory outside the project. It says that reversing any list leaves the list unchanged.

```prism,ignore
import Test (..)
import Quickcheck (..)

fn palindrome(xs : List(Int)) = reverse(xs) == xs

test fn reverse_identity() =
  property("reverse_identity", gen_list(gen_int), shrink_list(shrink_int), palindrome)
```

Run `prism test shrinking.pr`. The generator produces a list, the predicate checks it, and the shrinker tries smaller lists in a fixed order. The failure includes these lines.

```output
Original: [2, -5, -2, 0]
Shrunk: [-1, 0]
Iteration: 3 (size 4)
Shrinks: 2 (11 candidates checked)
Seed: 2463534242 (case seed 579164552674403098)
Path: 1.4
```

The reduced list makes the mistake easy to see. Reversing it gives `[0, -1]`. A one-element list always passes. Reproduce this failure without running the first three cases.

```shell
prism test shrinking.pr shrinking::reverse_identity --exact --seed 2463534242 --case 3 --shrink-path 1.4
```

The seed selects the stream. Case 3 selects its fourth input. The path records two accepted children, first index 1 and then index 4. Replay repeats the search and checks that path. Change the predicate to `reverse(reverse(xs)) == xs` and run the replay command again. Prism reports that the case now passes. Run `prism test shrinking.pr` without the replay flags to check all 100 inputs against the corrected property.

## Read a diagnostic as a workflow

Change `Green` to the misspelling `Gren` in the first test and run `prism test`. A useful diagnostic answers three questions:

1. Where is the problem?
2. What fact did the compiler expect?
3. Is there a mechanical repair it can suggest?

Prism diagnostics include a stable `E`-code. Run `prism explain CODE` with the printed code for a longer explanation and a minimal fixed example. Then restore `Green` and rerun the test.

For an unfinished expression, a named typed hole such as `?result` asks a slightly different question: what type and effects must fit here?

```prism,ignore
fn double(n : Int) : Int = ?result
```

On a local file, `prism check FILE --at-hole` reports the expected type, permitted effects, and matching values in scope. Holes make incomplete code a structured compiler query rather than a comment the compiler cannot see.

## Source text is not semantic identity

Most tools identify a function by a filename and name, or cache it using a hash of its source bytes. That makes comments, formatting, and local variable names look like behavioral changes.

Prism hashes the elaborated, pre-optimization Core instead:

```shell
prism dump core-hash .
```

Try this small experiment:

1. Save the reported hashes.
2. Rename `wavelength` to `nm` inside `band`, or change only a comment.
3. Format the file and dump the hashes again.
4. Change the boundary `450` to `451` and dump them a third time.

Bound variables are normalized by position, while comments, source spans, and formatting are erased. The first edit therefore leaves `band`'s Core identity unchanged. The numerical edit changes what the definition computes, so its hash moves.

You do not normally need to compare those hash dumps by hand. Put the starting version in Git, make the same edits, and ask Prism for the semantic diff:

```shell
git init
git add prism.pr src
git commit -m "Start rainbow"

# Edit src/Colour.pr, then:
prism diff
```

Bare `prism diff` compares Git `HEAD` with the whole working tree, including staged changes. It reports definitions whose Core identity changed, shows a compact source patch, and names the dependent definitions affected by the change. A comment-only or formatting-only edit has no semantic changes to report. To compare two explicit revisions instead, pass two files, project directories, or manifests: `prism diff OLD NEW`.

The hash commits to more than the expression tree. It also includes elaboration facts an importer relies on, including the generalized type, principal effect row, allocation mode, and borrow mask. Changing a public contract therefore changes identity even if a similar-looking body remains.

Those facts are inspectable too. The command for auditing the project-owned functions in the checked program is:

```shell
prism dump usage-summary .
```

For the rainbow project it includes:

```text
# prism-usage-summary-v1  tier=pure
# name        noalloc  discipline  borrow  row
Colour.band  no       -           -       {}
Colour.name  no       -           -       {}
main         no       -           -       {IO}
```

The final column is each function's checked effect row: `band` and `name` are pure, while `main` performs `IO`. The other columns expose the allocation certificate, `fip`/`fbip` discipline, and parameter borrow mask that also feed semantic identity. Use `usage-summary-md` for a Markdown table or `usage-summary-json` for tooling.

## Definitions form a Merkle graph

When one top-level definition refers to another, Prism places the dependency's hash into the caller's identity. A changed `band` therefore affects definitions that depend on its behavior, while an unrelated definition can retain its identity.

This turns the program into a Merkle graph:

```text
band hash ──▶ caller hash ──▶ module/package root
name hash ──▶ caller hash
```

Names remain a human-facing index over that graph. A top-level rename can leave the definition's anonymous Core object unchanged while moving the named namespace entry. Packages and the standard library are pinned by roots over their definitions and declared shapes:

```shell
prism dump stdlib-hash .
```

This supports precise rebuilds, reproducible package pins, lineage, and replay: unchanged content already has a stable name, and a change propagates through its dependency closure.

One limit matters. A Core hash is not a proof that all differently written programs with the same mathematical result will be recognized as equivalent. Equal identities name the same canonical compiler form under Prism's hashing scheme. Unequal identities do not prove that two programs could never behave the same.

## Check and evaluate configuration

Save this as `service.pr` in your project. A configuration entry is an ordinary function with no arguments. You can keep a separate `main` in the same file.

```prism
import Wire (..)
import Json (..)

type Service = Service {
  port: Int,
  replicas: Int
} deriving (Serialize, Stable, ToJson)

fn config() = Service { port = 8080, replicas = 3 }

fn staging() = Service { port = 8080, replicas = 1 }
```

```shell
prism config check service.pr
prism config eval service.pr > service.wire
prism config eval service.pr:staging --format json --json 2> staging.status.json
```

The last command prints `{"port":8080,"replicas":1}`. The selector defaults to `config`. A project directory selects the entry file in its manifest. A file inside a project uses the enclosing project's prelude, source roots and locked dependencies.

`check` verifies the selected function without running it. Its inferred effect row must be closed and empty. A local handler can discharge an effect before the function returns. The result must be concrete data with compiler-derived `Serialize` and `Stable` instances. A current `stable` rung qualifies. JSON output also requires `ToJson`. The totality badge reports available evidence and is optional.

`eval` writes the complete stable Wire frame to stdout by default. Use `--format json` for the JSON value. Use `--json` separately for a machine-readable status record. On success, `check` writes status to stdout and `eval` writes it to stderr. Errors go to stderr. A successful evaluation emits a `ConfigEval` record under the `prism-config-status-v1` schema. It links two identities.

- `recipe` commits to the selected definition's Core hash, the resolved namespace and pinned roots. Editing a helper can change this identity even if the result stays the same.
- `value` is the BLAKE3 digest of the complete Wire frame, including its shape. Changing the output format or increasing a sufficient budget leaves both identities unchanged.

`--max-steps` defaults to 1,000,000 interpreter transitions. If the entry exhausts the budget, `ConfigBudgetExceeded` reports the consumed steps and available call stack. No value or checkpoint is emitted. The driver runs the encoder separately on the completed value and reports `codec_steps`. Its limit is the larger of the default and the requested budget. Step limits do not bound memory or elapsed time.

### Combine settings from several sources

Use [Config](../stdlib/config.md) when several sources contribute to a record. Give each field a path and each contribution a label. This example prints `Ok(8080)`.

```prism
import Config (..)

fn port() =
  let inputs = merge_field(fallback("base", 80), setting("site", 8080))
  let rule =
    require_field("network", "positive", "use a positive port", \(n) -> n > 0)
  required_field("service.port", merge_field(inputs, rule))

fn main() = println(show(port()))
```

An explicit setting wins over all defaults. If two sites supply the same value, `field_evidence` shows both labels. If they disagree, `required_field` reports a conflict with the Wire body digest and origins of each value. Defaults can disagree without causing an error when an explicit setting exists. A list counts as one value, so changing its order matters.

Use `optional_field` to allow a missing value. Combine the results for distinct paths with `config_zip` to collect every problem in field order, then use `map_result` to build the record. Only the finished record needs to be stable. Keep the rule ID and its predicate consistent across layers. Rules run on the selected value, and every failed rule reports both its own origins and the candidate origins.

For fields with a domain-specific merge, `resolve_field` passes the resolver all distinct active values in Wire order. A set of enabled features, for example, can take their union. Test a custom merge with `merge_laws` and generated triples. The laws check identity, commutativity, associativity and idempotence.

## What you can now build

The project is intentionally small, but it contains the complete beginner workflow:

- immutable pure functions model the domain.
- an algebraic data type names every output category.
- pattern matching covers those categories.
- module visibility separates an API from its implementation.
- tests exercise the pure core.
- `main` owns the observable output boundary.
- content identities reveal which semantic artifacts changed.

Extend it by accepting several readings, processing them as a fused stream, and returning `Option(Band)` for wavelengths outside the visible range. Add a custom effect that supplies readings, then write one handler with fixed test data and another with a real input capability. That exercise revisits every major idea without changing the pure classification logic.

Next, [The Prism Way](./prism-way.md) condenses those ideas into habits worth carrying into larger programs.

**Further reading:** [modules](../spec.md#modules), [projects](../spec.md#projects), [test declarations](../spec.md#test-declarations), [typed holes](../compiler.md#typed-hole-workflow), and [content-addressed Core](../compiler.md#content-addressed-core).

The future of code review will be less about staring at ever larger diffs and more about asking which guarantees moved. As LLMs make code cheap to produce, review becomes the scarce and critical act, and textual plausibility is no longer enough. Advanced static types can expose a change's effects and resource contracts, while a Merkle closure can trace those facts through every caller whose behavior depends on them. Prism brings these views together. `prism diff` identifies the semantic change and its affected cone, while the usage summary reveals the checked effect rows and resource promises inside that cone. The result is a review process built around static evidence about what code can do and where its consequences travel, which makes machine-generated changes far easier to audit than a raw patch ever could.
