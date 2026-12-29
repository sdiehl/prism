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

    def check(reason=None, *, fails=False):
        warm = run("check", "--stats")
        cold = run("check", "--no-cache")
        assert (warm.returncode, warm.stdout) == (cold.returncode, cold.stdout), (warm, cold)
        assert bool(cold.returncode) == fails, cold
        if fails:
            assert warm.stderr == cold.stderr, (warm, cold)
        else:
            assert reason.encode() in warm.stderr, warm.stderr

    def why(decision, path, stop=None):
        before = {p.name: p.read_bytes() for p in cache.glob("*")}
        result = run("why-rebuild", "--json")
        assert result.returncode == 0, result
        data = json.loads(result.stdout)
        assert data["schema"] == "prism.why-rebuild/1"
        assert data["evidence"]["schema"] == "prism.evidence/1"
        assert data["decision"] == decision and data["path"] == path, data
        assert data["stopped_at"] == stop, data
        assert (data["previous"] == data["current"]) == (decision == "hit")
        assert before == {p.name: p.read_bytes() for p in cache.glob("*")}
        deps = data["dependencies"]
        assert deps["schema"] == "prism.dependencies/1"
        return deps["units"]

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
    check("full cold")
    original_units = why("hit", [])
    assert all(u["action"] == "reuse-check" for u in original_units.values())
    first = core()
    check("hit")
    edited = original.replace("42", "43")
    leaf.write_text(edited)
    units = why("unchanged interfaces Leaf", ["Leaf", "Middle", "Main"], "Leaf")
    assert units["Leaf"]["action"] == "check"
    assert units["Middle"]["action"] == units["Main"]["action"] == "reuse-check"
    before, = original_units["Middle"]["imports"]
    after, = units["Middle"]["imports"]
    assert before["interface"] and before["interface"] == after["interface"]
    assert before["body"] != after["body"] == units["Leaf"]["source"]
    check("unchanged interfaces Leaf")
    block = edited.replace("= 43", "=\n  let x = 43\n  x")
    leaf.write_text(block)
    check("unchanged interfaces Leaf")
    leaf.write_text(edited)
    check("unchanged interfaces Leaf")
    second = core()
    assert first != second
    check("hit")
    for bad in ["true + 1", "true", "undefined_name"]:
        leaf.write_text(original.replace("42", bad))
        check(fails=True)
    leaf.unlink()
    check(fails=True)
    leaf.write_text(edited)
    check("hit")
    assert core() == second
    leaf.write_text(original.replace("answer()", "answer() : Int"))
    why("full environment changed", ["Leaf", "Middle", "Main"])
    check("environment changed")
    leaf.write_text(original)
    check("environment changed")
    assert core() == first
    main.write_text("import Middle (value)\nfn main() = value()\n")
    check("unchanged interfaces Main")
    leaf.write_text(original.replace("42", "true"))
    units = why("full interface changed Leaf", ["Leaf", "Middle", "Main"])
    assert all(u["action"] == "check" for u in units.values())
    assert units["Leaf"]["interface"] != original_units["Leaf"]["interface"]
    check("full interface changed Leaf")
    check("hit")
    # The consumer still returns Int after Leaf changes type. The entry
    # is outside the second slice and can reuse its successful decision.
    middle.write_text("import Leaf (answer)\npub fn value() = let x = answer() in 7\n")
    check("full interface changed Middle")
    leaf.write_text(original)
    units = why("interface changed Leaf, stopped at Middle", ["Leaf", "Middle", "Main"], "Middle")
    assert units["Leaf"]["action"] == units["Middle"]["action"] == "check"
    assert units["Main"]["action"] == "reuse-check"
    check("interface changed Leaf, stopped at Middle")
    check("hit")
    leaf.write_text(edited)
    check("unchanged interfaces Leaf")
    leaf.write_text(original.replace("42", "false"))
    check("interface changed Leaf, stopped at Middle")
    check("hit")
    receipt, = cache.iterdir()
    receipt.write_bytes(b"\xff")
    check("full cold")
    receipt.write_text("damaged")
    check("full cold")
    main.write_text("import Data.Graph (graph_from_edges)\nfn main() = graph_from_edges([(1, 2)])\n")
    check("environment changed")
    check("hit")
    (directory / "Data").mkdir()
    shadow = directory / "Data/Graph.pr"
    shadow.write_text("pub fn graph_from_edges() = false\n")
    check(fails=True)
    shadow.unlink()
    check("hit")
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
