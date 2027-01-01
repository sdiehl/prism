# compiler-analysis

Trace an allocation site back to its source, callers, tests and rebuild decision. `Compiler.Analysis.inspect_site` joins two compiler reports from the same revision and returns `Result(Finding, String)`. It performs no I/O.

```prism
import Compiler.Analysis (inspect_site)

fn explain(alloc, changes, site, files) =
  match inspect_site(alloc, changes, site, files) of
    Ok(hit) => println("{hit.definition.name}: {hit.reason}")
    Err(msg) => eprintln(msg)
```

`files` pairs each filename in the report's `dependencies.units` with its source text.

## Usage

[Site.pr](src/Site.pr) is a command-line client.

```sh
prism build src/Site.pr -o site
```

To try it, copy the [example project](examples) somewhere disposable and run `prism check Main.pr`. Change `42` to `43` in `Leaf.pr`, then ask the compiler for both reports.

```sh
prism why-rebuild Main.pr --json > rebuild.json
prism why-alloc Leaf.shrink Main.pr -O0 --json > alloc.json
prism why-alloc Leaf.shrink Main.pr -O0
```

The last command lists the site paths. Pass one to `site` with the source files.

```sh
site alloc.json rebuild.json root/rest/rest/arm0/rest/body/reuse Main.pr ./Middle.pr ./Leaf.pr
```

The result places the allocation in `Leaf.shrink`, reached by the test `affected`. The rebuild stops at `Leaf` because its interface did not change. Pass `--profile FILE` to `why-alloc` to include measured fresh cells. A null count means the site has no observation.

Regenerate both reports after any edit. The digests detect inconsistent inputs but do not authenticate the producer. Dynamic calls and tests in other entry points can be missing, so never use the result to skip tests.

## Check

```sh
prism test . --fail-if-no-tests
```

[rehearse.py](rehearse.py) applies a two-file edit in a private store, checks rollback and compares a recorded run with its replay. See `--help`.

## Query a pinned revision

`Compiler.Revision.definition(pin, name, caller, packet)` checks the project root, Core index, normalized body and source tiles. Supply both hashes in `Pin { root = root, projection = projection }`. The result includes the declaration, recursive group, direct users and a shortest dependency path from caller to name. The scheme retains quantified variables, the effect row and required dictionaries. Verification queries and pending reasons are obligations, not proof results.

The [capture client](../../compiler/benches/check_decision.py) reads the versioned store records and takes scheme and obligation packets from a fresh checkout. These frontend answers rely on the recording producer. Keep a trusted digest of the whole recording separately. The store root alone does not authenticate them.
