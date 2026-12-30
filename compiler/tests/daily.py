"""Exercise package, configuration and lineage commands with an offline image."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from store import restore, shard

SOURCE = """import Wire (..)
import Json (..)

type Service = Service { port: Int } deriving (Serialize, Stable, ToJson)
fn config() = Service { port = 8080 }
fn forever() : Service = forever()
fn noisy() =
  println("never")
  config()
"""


def exercise(exe, root):
    store = root / "store"
    files = restore(store)
    names = dict(row.split("\t") for row in files["index/names"].splitlines()[1:])
    env = dict(HOME=str(root), PATH=os.environ["PATH"], PRISM_STORE_PATH=str(store))

    def run(*argv, stdin="", fails=False, cwd=root):
        p = subprocess.run([exe, *argv], input=stdin.encode(), capture_output=True,
                           cwd=cwd, env=env, timeout=90)
        ok = 0 < p.returncode < 126 if fails else p.returncode == 0
        if not ok:
            raise AssertionError((argv, p.returncode, p.stdout[:200], p.stderr[:500]))
        return p

    (root / "Service.pr").write_text(SOURCE)
    def config(verb, *args, suffix="", fails=False):
        result = run("config", verb, "Service.pr" + suffix, "--json", *args, fails=fails)
        if fails:
            assert not result.stdout
        return result.stdout, json.loads(result.stdout if verb == "check" and not fails else result.stderr)

    _, checked = config("check")
    assert checked["status"] == "checked" and "value" not in checked
    frame, wire = config("eval")
    # 8080 zigzags to the two bytes a0 7e. A text round trip replaces a0.
    assert frame.endswith(checked["output_shape"].encode() + b"\xa0\x7e"), frame
    data, projected = config("eval", "--format", "json")
    assert json.loads(data) == {"port": 8080}
    assert checked["recipe"] == wire["recipe"] == projected["recipe"]
    assert wire["value"] == projected["value"]
    _, diverges = config("check", suffix=":forever")
    _, exhausted = config("eval", "--max-steps", "20", suffix=":forever", fails=True)
    assert exhausted["status"] == "error" and exhausted["selector"] == "Service.pr:forever"
    assert exhausted["code"] == "ConfigBudgetExceeded" and exhausted["steps_consumed"] == 20
    assert exhausted["recipe"] == diverges["recipe"] != checked["recipe"]
    config("check", suffix=":noisy", fails=True)
    config("eval", suffix=":missing", fails=True)
    (root / "Limits.pr").write_text("import Wire (..)\nstable Limits {\n  V1 = { retries: Int }\n}\nfn config() = Limits { retries = 3 }\n")
    bad = run("config", "eval", "Limits.pr", "--format", "json", "--json", fails=True)
    assert not bad.stdout and json.loads(bad.stderr)["code"] == "ConfigEncodingError"
    assert run("config", "eval", "Limits.pr").stdout

    stdin = 'demo\nnew directory\n0.1.0\nA {name}\nB\nApache-2.0 WITH LLVM-exception\n'
    run("pkg", "init", stdin=stdin)
    project = root / "new directory"
    entry = project / "src/main.pr"
    assert entry.is_file()
    checked = run("check", "--no-compiler-cache", "--compiler-stats", "src/main.pr", cwd=project)
    assert b"check uncached" in checked.stderr, checked.stderr
    entry.write_text("do not replace")
    run("pkg", "init", stdin=stdin, fails=True)
    assert entry.read_text() == "do not replace"
    run("pkg", "init", stdin=stdin.replace("new directory", "bad").replace("Apache", "unknown"), fails=True)
    assert not (root / "bad").exists()
    h = names["caller"]
    (project / "prism.lock").write_text(f"prism-lock\tv2\ndemo\tprism-core-hash-v2\t{h}\thash {h}\n")
    for target in ("leaf", names["leaf"]):
        result = run("pkg", "why", target, cwd=project / "src")
        assert b"root caller" in result.stdout and b"-> leaf" in result.stdout
    run("pkg", "why", "odd", cwd=project, fails=True)
    (store / shard("objects", names["leaf"])).unlink()
    run("pkg", "why", "demo", cwd=project, fails=True)

    (root / "Main.pr").write_text("pub fn answer() = 42\nfn main() = println(answer())\n")
    run("docs", "Main.pr", "-o", "api")
    graph = (root / "api/docs.prl").read_bytes()
    assert json.loads(run("lineage", "show", "--json", "api/docs").stdout) == json.loads(graph)
    text = run("lineage", "show", "api/docs.prl").stdout
    assert b"docs-generator:" in text and b"artifacts:" in text
    world = {"format": "prism-lineage-graph-v1", "variant": "world", "edges": [],
             "nodes": [{"id": str(i), "kind": "world-state",
                        "payload": {"branch": 0, "tick": i, "dims": "2x2"}} for i in [2, 1]]}
    (root / "world.prl").write_text(json.dumps(world))
    assert b"main: ticks 1..2" in run("lineage", "show", "world.prl").stdout
    (root / "bad.prl").write_text("{}")
    run("lineage", "show", "bad.prl", fails=True)
    assert run("-V").stdout == run("--version").stdout
    run("build", "Main.pr", "-O", "--out", "program")
    assert subprocess.check_output([root / "program"], cwd=root) == b"42\n"
    print("Configuration, package, lineage and compiler flags passed")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve() / "bin/prism", Path(tmp).resolve())
