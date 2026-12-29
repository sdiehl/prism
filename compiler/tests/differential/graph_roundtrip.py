"""Cross-read a complete reference store, exchanging patches in both directions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from dataclasses import dataclass
from tempfile import TemporaryDirectory

SOURCE = """fn leaf(x : Int) = x + 7

fn caller(x : Int) = leaf(x)

fn main() = println(caller(3))
"""
CHANGED = SOURCE.replace("+ 7", "+ 9")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def snapshot(root):
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in root.rglob("*") if p.is_file()}


def refs(root, kind):
    if not (root / "index/refs").exists():
        return []
    return [line.split("\t")[1] for line in (root / "index/refs").read_text().splitlines()
            if line.startswith(f"patch-{kind}-")]


def read_stage(store, key):
    obj = json.loads((store / "objects" / key[:2] / key[2:]).read_bytes())
    require(obj["digest"] == key, "wrong stage address")
    return obj


@dataclass(frozen=True)
class Historical:
    driver: Path
    library: Path


def historical(driver, work):
    # Patch exchange requires identical implicit definitions on both sides.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
    import seed
    library = work / "historical"
    seed.sources("lib", library)
    return Historical(driver, library)


def run(root, tool, *args, fail=False):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env.update(HOME=str(root), PRISM_STORE="1", PRISM_STORE_PATH=str(root / "store"),
               PRISM_COMPILER_CACHE="0")
    if isinstance(tool, Historical):
        env["PRISM_LIB"] = str(tool.library)
        tool = tool.driver
    p = subprocess.run([tool, *args], env=env, cwd=root, capture_output=True, timeout=90)
    ok = (0 < p.returncode < 128 and (p.stderr or p.stdout)) if fail else p.returncode == 0
    require(ok, f"{tool} {args}: {p.returncode} {p.stderr[:500]}")
    return p.stdout


def exchange(root, reference, installed, native_writer, reader):
    store = root / "store"
    source = root / "Graph.pr"
    if not native_writer:
        # Begin the reverse exchange with only the installed compiler's objects.
        generation = Path(run(root, installed, "store", "refresh", root / "cache", source)
                          .decode().strip())
        shutil.copytree(generation, store)
        if reader:
            frozen = snapshot(store)
            run(root, reader, store)
            require(snapshot(store) == frozen, "reader changed native input")
    neighbour = root / "PatchScratchGraph.pr"
    neighbour.write_bytes(b"user data\n")

    def rust(verb, *args, **kw):
        return run(root, reference, "patch", verb, "Graph.pr", *args, **kw)

    def prism(verb, *args, **kw):
        return run(root, installed, "patch", verb, "store", source, *args, **kw)

    def inspect():
        fetch = json.loads(rust("fetch", "leaf"))
        impact = json.loads(rust("impact", "leaf"))
        callers = run(root, reference, "store", "query", "callers", "leaf", "Graph.pr")
        require(callers.splitlines()[1:] == [b"  caller"], "caller mismatch")
        before = snapshot(store)
        got = json.loads(prism("fetch", "leaf"))
        cone = json.loads(prism("impact", "leaf"))
        for key in ("term", "target", "name", "rendered"):
            require(fetch[key] == got[key], f"fetch mismatch: {key}")
        for key in ("name", "target", "importers"):
            require(impact[key] == cone[key], f"impact mismatch: {key}")
        require([i["name"] for i in cone["importers"]] == ["caller", "main"], "wrong cone")
        for key in ("leaf", fetch["core_hash"]):
            obj = json.loads(run(root, installed, "store", "store", key, "--json"))
            require(obj["address"] == fetch["core_hash"] and obj["contracts"]
                    and obj["dependants"] == [cone["importers"][0]["digest"]], "wrong store entry")
        require(snapshot(store) == before, "query mutated store")
        return fetch, cone["importers"]

    fetch, cone = inspect()
    (root / "fetch.json").write_text(json.dumps(fetch))
    proposal = json.loads(rust("create", "leaf", "new.pr"))
    require(json.loads(prism("create", "leaf", "new.pr")) == proposal,
            "store-backed creation must use semantic pins")
    if not native_writer:
        for key in ("core_hash", "format"):
            (root / "bad.json").write_text(json.dumps(dict(fetch, **{key: "invalid"})))
            prism("create-from", "bad.json", "new.pr", fail=True)
        source.write_text(CHANGED)
        prism("create-from", "fetch.json", "new.pr", fail=True)
        source.write_text(SOURCE)
        foreign = dict(fetch, namespace=dict(fetch["namespace"], digest="0" * 64))
        (root / "foreign.json").write_text(json.dumps(foreign))
        wrong = prism("create-from", "foreign.json", "new.pr")
        (root / "wrong.json").write_bytes(wrong)
        rust("apply", "wrong.json", fail=True)
        require(not refs(store, "stage"), "reference accepted foreign namespace")
        made = json.loads(prism("create-from", "fetch.json", "new.pr"))
        require(made == proposal, "proposal differs from reference")
        independent = run(root, installed, "patch", "create-native", source, "leaf", "new.pr")
        proposal = json.loads(independent)
        require(proposal == made, "independent proposal differs from reference")
    (root / "proposal.json").write_text(json.dumps(proposal))
    write = prism if native_writer else rust
    for discard in (True, False):
        report = json.loads(write("apply", "proposal.json"))
        require(source.read_text() == SOURCE, "apply wrote source")
        stage, = refs(store, "stage")
        saved = read_stage(store, stage)
        require(saved["patch"] == proposal and saved["report"] == report
                and report["patch"] == proposal["digest"] and report["importer_cone"] == cone,
                "broken report or stage linkage")
        if native_writer:
            require(report["tier"] == {"claim": "interface-preserved-core-changed", "level": 2},
                    "missing checked delta")
        if discard:
            source.write_text(SOURCE + "\n")
            write("commit", fail=True)
            require(source.read_text() == SOURCE + "\n" and refs(store, "stage") == [stage],
                    "stale commit changed source or stage")
            source.write_text(SOURCE)
            write("discard")
            require(source.read_text() == SOURCE and read_stage(store, stage) == saved,
                    "discard mutated source or lost object")
        else:
            commit = json.loads(write("commit"))
            require(commit["report"] == report and source.read_text() == CHANGED, "wrong commit")
            if native_writer:
                require(refs(store, "head") == [stage], "missing committed head")
        require(not refs(store, "stage"), "stage still active")
    run(root, reference, "Graph.pr", "-o", "graph")
    require(run(root, root / "graph") == b"12\n", "wrong program result")
    result = run(root, reference, "run", "Graph.pr", "--record", "graph.replay",
                 "--lineage", "graph.prl")
    require(result == b"12\n", "recording disagrees with rebuilt program")
    run(root, reference, "lineage", "verify", "graph.prl", "--replay", "--certify", "graph.cert")
    run(root, reference, "lineage", "check-cert", "graph.cert", "graph.prl")
    run(root, installed, "lineage", "check-cert", "graph.cert", "graph.prl")
    diff = ("diff", "graph.prl", "graph.prl", "--json")
    require(json.loads(run(root, reference, *diff)) == json.loads(run(root, installed, *diff)),
            "lineage alignment differs")
    original = (root / "graph.prl").read_bytes()
    (root / "graph.prl").write_bytes(original + b" ")
    run(root, installed, "lineage", "check-cert", "graph.cert", "graph.prl", fail=True)
    (root / "graph.prl").write_bytes(original)
    run(root, installed, "lineage", "verify", "graph.prl", "--certify", "native.cert")
    run(root, reference, "lineage", "check-cert", "native.cert", "graph.prl")
    after, _ = inspect()
    require(after["core_hash"] != fetch["core_hash"], "stale graph")
    require(after["namespace"] == report["result_namespace"], "wrong result namespace")
    if native_writer:
        generation = store / "generations" / report["result_namespace"]["digest"]
        if reader:
            before = snapshot(generation)
            run(root, reader, generation)
            require(before == snapshot(generation), "reference mutated native generation")
        obj = json.loads(run(root, installed, "store", generation, "leaf", "--json"))
        require(obj["address"] == report["core_hash_after"], "unrefreshed generation")
    require(neighbour.read_bytes() == b"user data\n", "patch touched neighbouring file")
    require(not list(root.glob(".patch.*")), "patch left a candidate directory")
    return dict(before=fetch["core_hash"], after=after["core_hash"], patch=proposal["digest"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("installed", type=Path)
    parser.add_argument("--reader", type=Path)
    args = parser.parse_args()
    reader = args.reader.resolve(strict=True) if args.reader else None
    ref, installed = args.reference.resolve(strict=True), args.installed.resolve(strict=True)
    with TemporaryDirectory() as tmp:
        base = Path(tmp).resolve()
        installed = historical(installed, base)
        origin = base / "origin"
        origin.mkdir()
        (origin / "Graph.pr").write_text(SOURCE)
        (origin / "new.pr").write_text(CHANGED.splitlines()[0] + "\n")
        run(origin, ref, "Graph.pr", "-o", "graph")
        require(run(origin, origin / "graph") == b"10\n", "wrong baseline")
        before = snapshot(origin)
        reverse = base / "reference"
        reverse.mkdir()
        for name in ("Graph.pr", "new.pr"):
            shutil.copy2(origin / name, reverse)
        rows = [exchange(shutil.copytree(origin, base / "installed"), ref, installed, True, reader),
                exchange(reverse, ref, installed, False, reader)]
        require(snapshot(origin) == before and rows[0] == rows[1], "round trip mismatch")
        print(json.dumps(rows[0], sort_keys=True))


if __name__ == "__main__":
    main()
