# compiler-analysis

Inspect an allocation site and a rebuild decision from the same project revision. The public `Compiler.Analysis.inspect_site` function takes two JSON reports, a site path and a list of (filename, source text) pairs. It returns a typed `Result(Finding, String)`. The library performs no I/O.

Build the example client from this package with a development compiler. Run the following in a disposable copy of the example so the original stays intact.

```sh
work=$(mktemp -d)
prism build src/Site.pr -o "$work/site"
cp examples/*.pr "$work/"
cd "$work"
prism check Main.pr
sed 's/42/43/' Leaf.pr > changed
mv changed Leaf.pr
prism why-rebuild Main.pr --json > rebuild.json
prism why-alloc Leaf.shrink Main.pr -O0 --json > alloc.json
site=$(jq -r '.sites[0].site' alloc.json)
./site alloc.json rebuild.json "$site" Main.pr ./Middle.pr ./Leaf.pr
```

The edit changes `Leaf` while preserving its interface. The import path leads through `Middle` to `Main`. The check stops at `Leaf`. The allocation belongs to `Leaf.shrink`, reached by `affected` through two helper functions. Pass `--profile FILE` to `why-alloc` for measured fresh cells. A null count means the site has no observation.

Use filenames as recorded in `dependencies.units`. Regenerate both reports after any source edit. The client checks producer and evidence digests, module contents, the import path and UTF-8 byte ranges. These checks detect inconsistent inputs but do not authenticate the producer.

Callers and tests follow static linked Core calls in this compilation. Dynamic calls and tests in unrelated entry points can be absent. The result is a navigation aid, never authorization to skip tests. Generated sites without a source origin and reports predating the snapshot projection are refused.

## Rehearse a coordinated edit

Use the same installed compiler and script on both sides. The reviewer only needs the installation, Python 3, a working local C toolchain and the saved JSON. Run from this package.

```sh
python3 rehearse.py /path/to/bin/prism --record review.json
python3 rehearse.py /path/to/bin/prism --replay review.json
```

The client moves one addition from a caller into its helper. Each replacement must typecheck against the previous namespace, preserve the interface, effects and grade, and invalidate the expected callers. The final program must still print 10. A second trial passes a string to the integer helper and must fail before either edit becomes visible.

Each trial uses a private store. The two native commits are sequential. Only the complete source is published by a single rename inside the disposable workspace. The client exercises a stale namespace, a hand edit, interruption before rename and rollback. Git remains authoritative. Replay regenerates both proposals and compares the complete report with the saved one, including compiler digest, namespaces, caller cones, source diff and verdicts. The runner executes only its fixed example.
