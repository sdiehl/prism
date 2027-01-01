"""Prove that the installed tools can author and publish without a project store."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from graph_roundtrip import CHANGED, SOURCE, historical, require, run, snapshot
from store_pins import EDITED, HANDLERS, IMPORTED, PRIVATE, HELPERS


def exercise(root, rust, native, reader):
    source = root / "Graph.pr"
    source.write_text(SOURCE)
    (root / "new.pr").write_text(CHANGED.splitlines()[0] + "\n")

    def store(*args, **kw):
        return run(root, native, "store", *args, source, **kw)

    def refresh():
        path = Path(store("refresh", root / "cache").decode().strip())
        require(path.is_dir() and path.parent == root / "cache", "missing generation")
        require((path / "VERSION").is_file(), "missing store version")
        if reader:
            published = snapshot(path)
            run(root, reader, path)
            require(snapshot(path) == published, "reader changed the generation")
        return path

    # The corrected library has the same signatures but different bodies.
    # It must never produce a patch pinned to the historical namespace.
    current = refresh()
    current_patch = run(root, native, "patch", "create-native", source, "leaf", "new.pr")
    require(json.loads(current_patch)["base_namespace"]["digest"] == current.name, "promoted base pin")
    native = historical(native, root)
    # These run before the first call to the oracle.
    created = run(root, native, "patch", "create-native", source, "leaf", "new.pr")
    first = refresh()
    require(current.name != first.name, "library change reused namespace")
    require(current_patch != created, "library change reused patch")
    require(not (root / "store").exists(), "used ambient store")
    before = snapshot(first)
    require(refresh() == first and before == snapshot(first), "unstable refresh")
    expected = run(root, rust, "patch", "create", source, "leaf", "new.pr")
    require(created == expected, "patch bytes")
    require(json.loads(created)["base_namespace"]["digest"] == first.name, "base pin")
    run(root, rust, source, "-o", "graph")
    for shard in first.glob("objects/*/*"):
        require(shard.read_bytes() == (root / "store" / shard.relative_to(first)).read_bytes(),
                f"wire mismatch {shard}")
    for kind, term in (("callers", "leaf"), ("dependents", "leaf"), ("deps", "main"),
                       ("uses-type", "Int"), ("uses-type", "Unit"), ("uses-type", "NoSuchType")):
        require(store("query", kind, term) == run(root, rust, "store", "query", kind, term, source),
                (kind, term))
    store("query", "deps", "absent", fail=True)
    source.write_text(EDITED)
    second = refresh()
    require(second != first and snapshot(first) == before, "overwrote prior generation")
    fetch = json.loads(run(root, rust, "patch", "fetch", source, "main"))
    require(fetch["namespace"]["digest"] == second.name, "edited namespace")
    require(store("namespace").strip().decode() == second.name, "standalone namespace")
    store("query", "deps", "split_up", fail=True)
    names = (second / "index/names").read_text().splitlines()[1:]
    for line in names:
        name, address = line.split("\t")
        obj = json.loads(run(root, native, "store", second, name, "--json"))
        require(obj["address"] == address and not obj["missing"], name)
    broken = next(second.glob("objects/*/*"))
    broken.write_bytes(b"corrupt")
    store("refresh", root / "cache", fail=True)
    require(broken.read_bytes() == b"corrupt", "overwrote existing shard")
    stable = snapshot(root / "cache")
    for bad in ("fn unsupported(x : t, y : t) : Bool given Eq(t) = x == y",
                "fn erase(n : Int) = match n of { x => x }",
                "fn hole(n : Int) = let (a, _) = (n, n) in a"):
        source.write_text(bad + "\n" + SOURCE)
        store("refresh", root / "cache", fail=True)
        run(root, native, "patch", "create-native", source, "leaf", "new.pr", fail=True)
    require(snapshot(root / "cache") == stable, "refusal published files")
    require(not list((root / "cache").glob(".tmp.*")), "abandoned stage")
    # Imported bodies, private helpers, generic functions and datatype shapes
    # must all contribute to the same semantic root as the reference.
    module = root / "Extra.pr"
    module.write_text(HELPERS)
    source.write_text(IMPORTED)
    third = refresh()
    reference = json.loads(run(root, rust, "patch", "fetch", source, "main"))
    require(third.name == reference["namespace"]["digest"], "imported namespace")
    module.write_text(module.read_text().replace("+ 1", "+ 2"))
    require(store("namespace").decode().strip() != third.name, "missed private dependency")
    module.write_text(PRIVATE)
    source.write_text(HANDLERS)
    generation = refresh()
    reference = json.loads(run(root, rust, "patch", "fetch", source, "main"))
    require(generation.name == reference["namespace"]["digest"], "handler namespace")
    run(root, rust, source, "-o", "graph")
    for shard in generation.glob("objects/*/*"):
        require(shard.read_bytes() == (root / "store" / shard.relative_to(generation)).read_bytes(),
                f"handler or private type payload mismatch {shard}")
    print(f"Verified native authoring, four queries and {len(names)} edited bindings")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("installed", type=Path)
    parser.add_argument("--reader", type=Path, help="compiled reopen.rs")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp), args.reference.resolve(), args.installed.resolve(),
                 args.reader.resolve() if args.reader else None)
