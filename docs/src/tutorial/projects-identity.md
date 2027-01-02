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
  , license = MIT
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

Bare `prism diff` compares the enclosing project at Git `HEAD` with the working tree, including staged changes. It shows a compact patch for the definitions you changed and lists the callers they affect. Formatting alone leaves the Core hashes unchanged. To compare two files, project directories or manifests, run `prism diff OLD NEW`.

You can also keep both versions around without committing anything to Git. Take a snapshot and save the directory printed on the `generation` line.

```shell
snapshot() {
    prism store snapshot target/history src/main.pr | awk '$1 == "generation" { print $2 }'
}
before=$(snapshot)
prism store show "$before" Colour.band
prism store dependencies "$before" Colour.band
prism store dependents "$before" Colour.band

# Change the boundary in src/Colour.pr and take another snapshot.
after=$(snapshot)
prism diff "$before" "$after"
```

The two queries follow direct edges. The diff follows the change through callers all the way back to `main`. Try editing just a comment and taking another snapshot. The source projection changes, but the project root stays put.

These commands read the stored graph even if you have since edited the files again. Pass `--json` to `store show` to see the normalized Core body and its ordered references. The body hash covers the local computation. The linked address also includes the identities of its dependencies.

In `prism diff --json`, look for `changed` on a definition you edited and `cone` on a caller whose own body and references stayed the same. Both live and stored comparisons use the typed Core address. The older `prism index --diff` command compares saved viewer indexes in their own hash scheme.

A snapshot uses the nearest directory containing `prism.pr` or `prism.toml` as the project root. If both exist there, `prism.pr` wins. This keeps a path like `src/Colour.pr` intact even when the project sits several directories below the Git root.

`prism store checkout "$before" restored` writes the reached modules, the selected manifest and any `prism.lock`. Supply the pinned dependencies separately. Put external files such as C sources and PNGs in place first. Prism checks their bytes against the snapshot, verifies the seal and reads every referenced object before writing. It refuses existing output files and symlinks.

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

### Edit a snapshot

Suppose you want to try another boundary without changing your checkout. With the project back at its committed version, run `before=$(snapshot)` again. Copy the function from `prism store show "$before" Colour.band` into `band.pr` outside `src`. Start with `fn band` and leave off `pub`. The original file keeps its visibility, comments and surrounding layout. Change 495 to 490 in your copy.

```shell
prism patch propose "$before" Colour.band band.pr > edits.jsonl
candidate=$(prism patch stage "$before" edits.jsonl | awk '$1 == "generation" { print $2 }')
prism diff "$before" "$candidate"
prism patch git-diff "$before" "$candidate"
```

Each proposal names a definition, its linked address and the exact snapshot you started from. Append another proposal from the same snapshot with `>> edits.jsonl` to change a function and its callers together. Prism checks the combined program in a private directory. Run these commands from the project root so it can find the external files and pinned dependencies.

Happy with both diffs? Publish the reviewed generation and, if you want a Git commit, give it a fresh local branch.

```shell
prism patch publish "$before" edits.jsonl "$candidate"
prism patch git-commit "$before" "$candidate" --branch try-band -m "Adjust the blue boundary"
```

The first publication records the transition in the store's `HEAD`. Later edits must start from the current generation. Prism checks the whole batch again and compares your working files with the reviewed versions. Even a new comment in an untouched module can stop publication. Keep your edits, take a fresh snapshot and review the diff again.

You can keep editing the graph while your checkout stays put. Prism remembers the checkout it saw when you published. If two writers race, only one can advance the same head. If a writer stops halfway through, read `HEAD` before retrying. The second ID tells you which generation won. On the first publication, a missing `HEAD` means nothing landed.

Git export checks the committed base and refuses conflicting changes to tracked project files. It leaves your current branch, working files and staging area alone. Nothing gets pushed.

Look at `git log -1 try-band`. The commit message ends with the two generation IDs, the new semantic root and the source projection digest. Before creating the branch, Prism reads the blobs from the parent and the new commit, checks both programs again and compares both pairs of roots.

You can repeat that check later, even after the store has moved on. Run it from the same project directory with both generations available.

```shell
prism patch git-verify "$before" "$candidate" try-band
```

The command prints the verified commit ID. Try it with the parent commit instead. A commit without the matching record fails, and copying the record onto a different program fails too.

### Rename a binding

Try a rename on a fresh snapshot. Run `prism patch bindings "$before"` to see each definition's ID, current name and linked Core address where it has one. Save this as `plan.json`.

```json
[
  { "op": "rename", "target": "def Colour.band", "name": "colour_band" }
]
```

```shell
prism patch refactor "$before" plan.json > edits.jsonl
candidate=$(prism patch stage "$before" edits.jsonl | awk '$1 == "generation" { print $2 }')
prism patch git-diff "$before" "$candidate"
prism patch bindings "$candidate"
```

Look up `def Colour.colour_band`. The ID follows the definition and the Core address stays put. The Git diff shows the new spelling at the definition and its uses. A rename that would capture a local name fails. For a batch of function renames and moves, Prism checks every linked function address before it writes the candidate.

You can use the ID anywhere you see `target`. All targets refer to the starting snapshot, so you can rename a function and then move it using the same ID. Edits run in order. Put a replacement that removes a dependency before the delete that needs it gone.

| Operation | Fields                                                     |
| --------- | ---------------------------------------------------------- |
| `add`     | Existing `module` and one complete declaration in `source` |
| `replace` | `target` and a complete `source` including visibility      |
| `delete`  | `target`                                                   |
| `rename`  | `target` and a local `name`                                |
| `move`    | `target` and an existing destination `module`              |

Use `""` for the entry module. The keys start with `def`, `data`, `ctor`, `alias`, `class`, `instance` or `test`. To add a constructor, include the parent name in `type` and write just the alternative in `source`, for example `"Blue(Int)"`. Constructors move with their type. The resulting imports and dependencies must still form a valid project.

```shell
prism patch publish "$before" edits.jsonl "$candidate"
prism patch rollback "$candidate" "$before"
```

Publication changes the store head once for the whole batch. Rollback checks the current head and its immediate predecessor. Both leave the checkout alone. Keep the generation to retain the IDs. A fresh snapshot of exported source has no record of earlier renames.

### Edit the graph and update the working tree {#edit-the-graph-and-update-the-working-tree}

Start from an unpublished snapshot or the latest accepted generation. Run these commands from the package root in Git. You can snapshot a library or a test module without adding a `main` function.

Use the rename plan above on a fresh snapshot. Inspect the binding first. The result includes its ID, declaration and, when available, the direct calls into and out of its Core definition.

```shell
prism patch inspect "$before" Colour.band
prism patch preview "$before" plan.json > review.json
jq -r .diff review.json
```

Preview checks the edited program and formats new declarations without touching the working tree. Read the diff before accepting it. You can use the same plan to update a function and its tests together. Use `test my_test` to look up a test in the entry module. Tests support add, replace and delete. To move or rename one, delete it and add it under the new key.

```shell
candidate=$(jq -r .candidate review.json)
prism patch land "$before" plan.json "$candidate"
git diff
prism test
```

Land rechecks the plan against the reviewed generation, publishes it and updates the tracked files. It leaves the Git index alone. Use `$candidate` as the base for the next change so the binding IDs survive.

Publication and writing files are separate steps. If another edit intervenes after publication, reconcile it before retrying `prism patch project "$before" "$candidate"`. Projection accepts the original or already projected contents. It refuses conflicting edits and staged source changes.

An addition needs an existing module. For a new package, start with the manifest and module imports in a scratch directory. Publish the declarations with the separate staging commands above, then use `prism store checkout` to materialize the accepted tree in an empty directory.

### Edit the compiler in a draft

For a change that crosses modules, open a draft from the compiler directory. Use a fresh directory outside the checkout on the same filesystem as the store. This example uses a Prism installation with the optional draft command.

```shell
cd compiler
mkdir -p "$HOME/.cache/prism"
before=$(prism store snapshot "$HOME/.cache/prism/compiler-store" src/Main.pr |
    awk '$1 == "generation" { print $2 }')
prism draft "$HOME/.cache/prism/my-edit" "$before"
```

Send one JSON value per line. Inspect returns the base definition, its stable ID and its direct Core edges. Each array adds a batch to the draft. A type error leaves the batch in place so you can fix its callers in another module.

```json
{"op":"inspect","target":"Core.precedes"}
[{"op":"rename","target":"def Core.precedes","name":"ordered_before"}]
{"op":"check"}
{"op":"diff"}
{"op":"undo"}
{"op":"abort"}
```

To remove a name from an explicit import list, include a row such as `{"op":"unimport","module":"Demo","from":"Core","name":"inc"}`. Use an empty module name for the entry file. At least one name must remain in the list. The editor refuses ambiguous imports and re-exports.

Each edit reports a provisional type check and lint findings for the changed files. Ask for a test or build separately, for example `{"op":"test","args":["tests/positive/CoreLaws.pr","--fail-if-no-tests"]}` if the draft contains that test. Output names for builds must be new files in the draft. Close the stream to keep the journal. Repeat the draft command with the same arguments to resume it. Undo drops the most recent batch. Abort discards the whole draft and leaves the checkout and store head unchanged.

Send `{"op":"diff"}` to see a unified diff against the base, even when the draft has type errors. Paths are relative to the project. An unchanged draft returns an empty diff. Linked files remain symlinks to private copies. You can read them from the draft, but you must edit a linked module in its owning project.

Send `{"op":"commit"}` to check the complete plan and sync the generation and tracked files. This leaves the Git index and history alone. A stale base refuses publication and retains the journal. Open a new session to reconcile changes by hand. There is no automatic merge.

The writer lock serializes commits to one store. Ordinary file readers can see the projection in progress. After an interruption, open any draft for the same store and checkout before editing those files. Prism checks the store journal under the writer lock. If the head advanced, it keeps the published files. Otherwise it restores the old files and keeps the original draft for repair. Recovery refuses to overwrite unrelated changes.

### Build an edit before publishing it

If you're trying several changes to the same program, build the starting point once. Then give Prism the edits you'd normally pass to `patch stage`.

```shell
prism patch prime "$before" "$PWD/baseline"
prism patch build "$before" edits.jsonl "$PWD/candidate"
./candidate
cat candidate.rebuild.json
```

Both commands leave the store's `HEAD` alone. The second prints the generation you can review and publish. Try changing the body of a helper. Find it in `source_changes`, then follow the `via` fields in `invalidated` from a caller back to the helper. Each row gives you the old and new linked addresses. A caller can keep its checked Core even when its linked address changes. Look under `checked` to see which declarations did.

Prism builds native code at `-O1`. It keeps checked imports, function groups and a native object under `~/.cache/prism/graph`, separately for each store. Set `PRISM_GRAPH_CACHE` to put them elsewhere. A changed signature, instance or data layout can rule out reuse across the project. Prism still verifies the whole machine program and links a fresh executable.

If you're just fixing a comment, use `patch stage`. When the layout tokens and parsed declarations agree, Prism can write a new source projection against the verified graph without running inference.

### Bring in a Git diff

If you prefer editing files, start from a snapshot of the committed project and make your changes as usual. From the project directory, save a diff of the modules you edited.

```shell
git diff HEAD -- src/Colour.pr > colour.patch
prism patch git-import "$before" colour.patch > edits.jsonl
candidate=$(prism patch stage "$before" edits.jsonl | awk '$1 == "generation" { print $2 }')
prism diff "$before" "$candidate"
prism patch git-diff "$before" "$candidate"
```

Git checks the patch in a private repository populated from the snapshot. Keep the `index` lines in the diff. They let Prism check the entire original file, even the parts outside a hunk. Import preserves comments and layout and seals the files together. Staging checks the resulting program.

Use the same `patch publish` and `patch git-commit` commands as above. Each touched file can still contain the base version or the exact edited version. If you made a third edit, resolve the conflict and regenerate the diff. Leave the project files unstaged for Git export. Unrelated staged files stay put.

This works for edits to existing modules in the snapshot. File additions, deletions, renames, mode changes and changes to external assets need a new snapshot.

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
