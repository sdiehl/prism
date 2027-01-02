"""Compare installed check results and whole-program Core across edits."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def exercise(image, directory):
    exe = image / "bin/prism"
    cache = directory / "checks"
    env = dict(os.environ, PRISM_CHECK_CACHE=str(cache), PRISM_HOME="")
    env.pop("PRISM_FRONTEND", None)

    def run(*args):
        return subprocess.run([exe, *args, "Main.pr"], cwd=directory, env=env,
                              capture_output=True, timeout=120)

    def snapshot():
        return {p.name: (p.read_bytes(), p.stat().st_mtime_ns) for p in cache.glob("*")}

    def check(*, reason=None, path=None, stop=None, checked=None, fails=False):
        before = snapshot()
        if not fails:
            result = run("why", "rebuild", "--json")
            assert result.returncode == 0, result
            data = json.loads(result.stdout)
            assert data["schema"] == "prism.why-rebuild/1"
            assert data["evidence"]["schema"] == "prism.evidence/1"
            assert data["dependencies"]["schema"] == "prism.dependencies/1"
            assert snapshot() == before
            units = data["dependencies"]["units"]
            assert units and all(u["action"] in ("check", "reuse-check") for u in units.values())
            selected = {name for name, u in units.items() if u["action"] == "check"}
            assert (data["previous"] == data["current"]) == (not selected), data
            assert data["stopped_at"] == stop, data
            if path is not None:
                assert data["path"] == path, data
            if reason is not None:
                assert selected == set(units), units
                assert {u["reason"] for u in units.values()} == {reason}, units
            else:
                assert selected == set(checked or ()), units
        warm = run("check")
        cold = run("check", "--no-cache")
        assert (warm.returncode, warm.stdout, warm.stderr) == (cold.returncode, cold.stdout, cold.stderr), (warm, cold)
        assert bool(cold.returncode) == fails, cold
        if fails or not selected:
            assert snapshot() == before
        else:
            assert snapshot() != before
        return None if fails else units

    def core():
        result = run("dump", "core", "--json")
        assert result.returncode == 0 and result.stdout, result
        return result.stdout

    leaf = directory / "Leaf.pr"
    middle = directory / "Middle.pr"
    main = directory / "Main.pr"
    main.write_text("import Middle (value)\nfn main() = value() + 1\n")
    middle.write_text("import Leaf (answer)\npub fn value() = answer()\n")
    original = "fn private_value() = 42\npub fn answer() = private_value()\n"
    leaf.write_text(original)
    check(reason="cold")
    original_units = check(path=[])
    assert all(u["action"] == "reuse-check" for u in original_units.values())
    first = core()
    edited = original.replace("42", "43")
    leaf.write_text(edited)
    units = check(checked={"Leaf"}, path=["Leaf", "Middle", "Main"], stop="Leaf")
    assert units["Leaf"]["action"] == "check"
    assert units["Middle"]["action"] == units["Main"]["action"] == "reuse-check"
    before, = original_units["Middle"]["imports"]
    after, = units["Middle"]["imports"]
    assert before["interface"] and before["interface"] == after["interface"]
    assert before["body"] != after["body"] == units["Leaf"]["source"]
    block = edited.replace("= 43", "=\n  let x = 43\n  x")
    leaf.write_text(block)
    check(checked={"Leaf"}, stop="Leaf")
    leaf.write_text(edited)
    check(checked={"Leaf"}, stop="Leaf")
    second = core()
    assert first != second
    check(path=[])
    for bad in ["true + 1", "true", "undefined_name"]:
        leaf.write_text(original.replace("42", bad))
        check(fails=True)
    leaf.unlink()
    check(fails=True)
    leaf.write_text(edited)
    check(path=[])
    assert core() == second
    leaf.write_text(original.replace("answer()", "answer() : Int"))
    check(reason="environment changed", path=["Leaf", "Middle", "Main"])
    leaf.write_text(original)
    check(reason="environment changed")
    assert core() == first
    main.write_text("import Middle (value)\nfn main() = value()\n")
    check(checked={"Leaf", "Middle", "Main"}, stop="Main")
    leaf.write_text(original.replace("42", "true"))
    units = check(reason="interface changed Leaf", path=["Leaf", "Middle", "Main"])
    assert all(u["action"] == "check" for u in units.values())
    assert units["Leaf"]["interface"] != original_units["Leaf"]["interface"]
    check(path=[])
    # The consumer still returns Int after Leaf changes type. The entry
    # is outside the second slice and can reuse its successful decision.
    middle.write_text("import Leaf (answer)\npub fn value() = let x = answer() in 7\n")
    check(reason="interface changed Middle")
    leaf.write_text(original)
    units = check(checked={"Leaf", "Middle"}, path=["Leaf", "Middle", "Main"], stop="Middle")
    assert units["Leaf"]["action"] == units["Middle"]["action"] == "check"
    assert units["Main"]["action"] == "reuse-check"
    check(path=[])
    leaf.write_text(edited)
    check(checked={"Leaf"}, stop="Leaf")
    leaf.write_text(original.replace("42", "false"))
    check(checked={"Leaf", "Middle"}, stop="Middle")
    check(path=[])
    receipt, = cache.iterdir()
    receipt.write_bytes(b"\xff")
    check(reason="cold")
    receipt.write_text("damaged")
    check(reason="cold")
    main.write_text("import Data.Graph (graph_from_edges)\nfn main() = graph_from_edges([(1, 2)])\n")
    check(reason="environment changed")
    check(path=[])
    (directory / "Data").mkdir()
    shadow = directory / "Data/Graph.pr"
    shadow.write_text("pub fn graph_from_edges() = false\n")
    check(fails=True)
    shadow.unlink()
    check(path=[])
    main.write_text("fn main() = let map = 3 in map\n")
    cold = run("check", "--no-cache")
    assert cold.returncode == 0 and b"`map` shadows global" in cold.stderr, cold
    for _ in range(2):
        cached = run("check")
        assert cached.returncode == 0 and cached.stderr == cold.stderr, cached
    quiet = run("check", "--no-warn-shadowing")
    assert quiet.returncode == 0 and not quiet.stderr, quiet
    diagnostic, = json.loads(run("check", "--json").stdout)
    assert diagnostic["severity"] == "warning" and diagnostic["code"] == "W0001"
    assert json.loads(run("check", "--json", "--no-warn-shadowing").stdout) == []
    main.write_text("fn main() = let fresh_name = 3 in fresh_name\n")
    clean = run("check")
    assert clean.returncode == 0 and not clean.stderr, clean


def manifests(image, directory):
    """Check manifest inputs independently of the module receipt."""
    from standalone import MANIFEST

    project = directory / "package"
    (project / "src").mkdir(parents=True)
    source = project / "src/Main.pr"
    source.write_text("fn main() = 42\n")
    manifest = project / "prism.pr"
    helper = project / "Metadata.pr"
    valid = 'pub fn label() = "app"\n'
    helper.write_text(valid)
    text = "import Metadata (label)\n" + (MANIFEST % "").replace('"app"', 'label()')
    manifest.write_text(text)
    cache = directory / "manifest checks"
    env = dict(os.environ, PRISM_CHECK_CACHE=str(cache), PRISM_HOME="")
    env.pop("PRISM_FRONTEND", None)

    def run(*args):
        return subprocess.run([image / "bin/prism", "check", *args, "src/Main.pr"],
                              cwd=project, env=env, capture_output=True, timeout=120)

    def snapshot():
        return {p.name: (p.read_bytes(), p.stat().st_mtime_ns) for p in cache.iterdir()}

    first = run("--stats")
    assert first.returncode == 0 and b"full cold" in first.stderr, first
    original = snapshot()
    assert len(original) == 2
    assert b"check hit" in run("--stats").stderr
    assert snapshot() == original
    for path, bad in [(helper, "pub fn label() = 123\n"), (manifest, "fn broken(\n"),
                      (project / "Project.pr", "fn broken(\n")]:
        was = path.read_bytes() if path.exists() else None
        path.write_text(bad)
        warm, cold = run(), run("--no-cache")
        assert warm.returncode == cold.returncode != 0 and warm.stderr == cold.stderr, (warm, cold)
        assert snapshot() == original
        if was is None:
            path.unlink()
        else:
            path.write_bytes(was)
    assert b"check hit" in run("--stats").stderr
    source.write_text("fn main() = 43\n")
    assert run().returncode == 0
    unchanged = [name for name, old in original.items() if snapshot()[name] == old]
    assert len(unchanged) == 1, unchanged
    receipt = cache / unchanged[0]
    receipt.write_bytes(b"\xff")
    assert run().returncode == 0 and receipt.read_bytes() == original[receipt.name][0]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp))
        manifests(Path(sys.argv[1]).resolve(), Path(tmp))
    print("incremental checks agree with clean checks")
