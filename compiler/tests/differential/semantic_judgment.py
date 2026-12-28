"""Cross-commit native and reference stages and reject stale semantic evidence."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from graph_roundtrip import refs, require, run, snapshot

MODULE = """pub type Boxed(a) = Boxed(a) | NothingBoxed

fn private_step(x : Int) = x + 1

pub fn wrap_it(x) = Boxed(x)

pub fn step(x : Int) = private_step(x)
"""
SOURCE = """import Types (..)

fn grab(v : Boxed(Int)) = match v of { Boxed(n) => n, NothingBoxed => 0 }

fn leaf(x : Int) = step(x)

fn main() = println(grab(wrap_it(leaf(2))))
"""


def exercise(root, rust, prism):
    file, dep = root / "Main.pr", root / "Types.pr"
    store = root / "store"
    file.write_text(SOURCE)
    dep.write_text(MODULE)
    (store / "index").mkdir(parents=True)
    (store / "index/lock").touch()  # Permanent advisory lock inode, shared with Rust.
    (store / "VERSION").write_text("prism-core-hash-v2\nprism-store-v1\n")

    def native(verb, *args, **kw):
        return run(root, prism, "patch", verb, store, file, *args, **kw)

    def reference(verb, *args):
        return run(root, rust, "patch", verb, file, *args)

    def make(replacement):
        (root / "new.pr").write_text(replacement + "\n")
        patch = run(root, prism, "patch", "create-native", file, "leaf", "new.pr")
        (root / "patch.json").write_bytes(patch)
        return patch

    def refused(verb, *args):
        before = snapshot(root)
        native(verb, *args, fail=True)
        require(snapshot(root) == before, "refusal modified project or store")

    def shard(h):
        return store / "objects" / h[:2] / h[2:]

    def stage():
        h, = refs(store, "stage")
        return shard(h)

    # Exercise a complete native cycle before the oracle has populated any objects.
    original = file.read_bytes()
    make('fn leaf(x : Int) = "wrong"')
    refused("apply", "patch.json")
    make("fn leaf(x : Int) = step(x) + 4")
    delta = json.loads(native("apply", "patch.json"))
    require(file.read_bytes() == original, "apply replaced live source")
    saved_stage = stage().read_bytes()
    legacy = dict(json.loads(saved_stage), format="prism-patch-store-stage-v1")
    stage().write_text(json.dumps(legacy))
    refused("commit")
    stage().write_bytes(saved_stage)
    file.write_bytes(original + b"\n")
    refused("commit")
    file.write_bytes(original)
    result = json.loads(native("commit"))
    require(result["report"] == delta and not refs(store, "stage"), "native commit")
    require("step(x) + 4" in file.read_text(), "native source replacement")
    generation = store / "generations" / delta["result_namespace"]["digest"]
    frozen = snapshot(generation)
    require(frozen, "missing native generation")
    file.write_bytes(original)

    for tier, value in enumerate(("fn leaf(x : Int) = step(x)",
                                  "fn leaf(y : Int) = step(y)",
                                  "fn leaf(x : Int) = step(x) + 7")):
        patch = make(value)
        require(json.loads(patch) == json.loads(reference("create", "leaf", "new.pr")),
                "mismatching proposal")
        got = json.loads(native("apply", "patch.json"))
        require(got["tier"]["level"] == tier, got)
        staged = stage().read_bytes()
        if tier < 2:
            native("discard")
            expected = json.loads(reference("apply", "patch.json"))
            require(expected == got and stage().read_bytes() == staged, "stage bytes")
            reference("discard")
    # Only the imported, private function has changed. The entry bytes still match.
    dep.write_text(MODULE.replace("+ 1", "+ 2"))
    refused("commit")
    refused("apply", "patch.json")
    dep.write_text(MODULE)
    obj = stage()
    tampered = json.loads(staged)
    tampered["report"]["grade_after"] = "bad"
    obj.write_text(json.dumps(tampered))
    refused("commit")
    obj.write_bytes(staged)
    commit = json.loads(reference("commit"))
    require(commit["report"] == got, "reference did not accept native judgment")
    require("step(x) + 7" in file.read_text(), "wrong committed source")
    make("fn leaf(x : Int) = step(x) + 9")
    expected = json.loads(reference("apply", "patch.json"))
    receipt = json.loads(native("commit"))
    require(receipt["report"] == expected, "native did not reproduce reference judgment")
    require(not refs(store, "stage"), "stale stage ref")
    after = store / "generations" / expected["result_namespace"]["digest"]
    entry = json.loads(run(root, prism, "store", after, "leaf", "--json"))
    require(entry["address"] == expected["core_hash_after"], "wrong committed generation")
    # Same execution and same Core types, changed module visibility.
    make("pub fn leaf(x : Int) = step(x) + 9")
    refused("apply", "patch.json")
    make("fn leaf(x : Int) = let u = println(x) in x")
    refused("apply", "patch.json")
    require(snapshot(generation) == frozen, "prior native generation changed")
    require(not list(root.glob(".patch.*")), "orphan scratch input")
    print("Three evidence tiers, cross-commit, stale imports, stage tampering and interface refusals passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("installed", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp).resolve(), args.reference.resolve(), args.installed.resolve())
