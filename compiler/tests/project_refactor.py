"""Exercise namespace edits without consulting or mutating the source tree."""
import json
from pathlib import Path
import subprocess


def bindings(run, project, generation):
    rows = json.loads(run("patch", "bindings", generation, cwd=project))
    assert len({row["id"] for row in rows}) == len(rows)
    return {row["key"]: (row["id"], row["address"]) for row in rows}


def generation(report):
    return Path(dict(line.split("\t") for line in report.splitlines())["generation"])


def structural(run, snapshot, work, manifest, lock, leaf, main):
    project = work / "sample"
    src = project / "src"
    src.mkdir(parents=True)
    (project / "prism.pr").write_text(manifest)
    (project / "prism.lock").write_text(lock)
    (src / "Leaf.pr").write_text(leaf + '\nfn obsolete() = 0\n')
    (src / "Other.pr").write_text("pub fn zero() = 0\n")
    shadow = 'fn local(inc : Int) = inc + 1\n\n-- inc stays here\nfn text() = "inc"\n'
    shadow += "fn call(next : Int) = inc(next)\n"
    (src / "Main.pr").write_text("import Other (zero)\n" + main + "\n" + shadow)
    store = work / "store"
    base = Path(snapshot(run, store, project, "src/Main.pr")["generation"])
    original = bindings(run, project, base)
    uid, addr = original["def Leaf.inc"]
    assert addr
    raw = work / "plan.json"
    batch = work / "batch.jsonl"

    def patch(*args, refused=None):
        return run("patch", *args, cwd=project, refused=refused)

    def stage(parent, edits, refused=None):
        raw.write_text(json.dumps(edits))
        batch.write_text(patch("refactor", parent, raw))
        report = patch("stage", parent, batch, refused=refused)
        if report:
            return generation(report)

    # Keep a stable import path across transactions. One body changes while
    # the sibling definition and the caller's type stay the same.
    seed = work / "seed"
    binary = work / "incremental"
    assert generation(patch("prime", base, seed)) == base
    edit = dict(op="replace", target="def Leaf.hidden", source="fn hidden(x : Int) = x * 3")
    raw.write_text(json.dumps([edit]))
    batch.write_text(patch("refactor", base, raw))
    result = patch("build", base, batch, binary)
    assert generation(result) != base
    assert subprocess.check_output([binary], text=True) == "63\ntrue\ncircle\n"
    report = json.loads((work / "incremental.rebuild.json").read_text())
    assert report["source_changes"] == [{"definition": "def Leaf.hidden", "reason": "implementation"}]
    invalid = {row["definition"]: row for row in report["invalidated"]}
    assert invalid["def Leaf.twice"]["via"] == "def Leaf.hidden"
    assert "def Leaf.inc" not in invalid
    modules = report["checked"]["last_worker"]["modules"]
    decisions = {k: v for module in modules for k, v in module["decisions"].items()}
    assert decisions["Leaf.inc"].endswith("hit"), decisions
    assert not decisions["Leaf.hidden"].endswith("hit"), decisions
    assert not (store / "HEAD").exists()

    colors = stage(base, [dict(op="add", module="Leaf",
                               source="pub type Color = Red | Green deriving (Eq)")])
    blue = stage(colors, [dict(op="add", module="Leaf", type="Color", source="Blue(Int)")])
    updated = stage(blue, [dict(op="replace", target="ctor Leaf.Blue", source="Blue(String)"),
                           dict(op="delete", target="ctor Leaf.Green")])
    palette = bindings(run, project, updated)
    assert "ctor Leaf.Green" not in palette
    assert palette["ctor Leaf.Blue"][0] == bindings(run, project, blue)["ctor Leaf.Blue"][0]
    moved = stage(updated, [dict(op="move", target="data Leaf.Color", module="Other")])
    assert bindings(run, project, moved)["ctor Other.Blue"] == palette["ctor Leaf.Blue"]
    client = stage(base, [dict(op="add", module="Leaf", source="pub fn plus_two(x) = inc(inc(x))")])
    transferred = stage(client, [dict(op="move", target="def Leaf.plus_two", module="Other")])
    assert (bindings(run, project, transferred)["def Other.plus_two"] ==
            bindings(run, project, client)["def Leaf.plus_two"])
    stage(base, [dict(op="delete", target=uid)], "dependent reference")
    stage(base, [dict(op="rename", target=uid, name="increment"),
                 dict(op="delete", target="def Leaf.twice")], "dependent reference")
    stage(base, [dict(op="rename", target=uid, name="next")], "capture")
    stage(base, [dict(op="add", module="Leaf", source="fn inc() = 1")], "duplicate")
    assert not (store / "HEAD").exists()
    changed = stage(base, [dict(op="rename", target=uid, name="increment"),
                           dict(op="move", target="def Leaf.inc", module="Other")])
    assert bindings(run, project, changed)["def Other.increment"] == (uid, addr)
    summary = run("diff", base, changed, cwd=project).splitlines()[0]
    assert "0 changed, 0 added, 0 removed, 1 moved," in summary, summary
    assert generation(patch("publish", base, batch, changed)) == changed
    head = store / "HEAD"
    assert head.read_text() == f"{base.name} {changed.name}\n"
    patch("stage", changed, batch, refused="stale-generation")
    final = stage(changed, [
        dict(op="add", module="Leaf", source="fn offset() = 2"),
        dict(op="replace", target="def Leaf.hidden", source="fn hidden(x : Int) = x * offset()"),
        dict(op="delete", target="def Leaf.obsolete"),
        dict(op="rename", target="data Shape", name="Figure"),
        dict(op="rename", target="ctor Circle", name="Round"),
        dict(op="rename", target="class Named", name="Labelled"),
        dict(op="rename", target="instance namedShape", name="namedFigure"),
    ])
    after = bindings(run, project, final)
    assert "def Leaf.obsolete" not in after and "def Leaf.offset" in after
    for old, new in [("data Shape", "data Figure"), ("ctor Circle", "ctor Round"),
                     ("class Named", "class Labelled"), ("instance namedShape", "instance namedFigure"),
                     ("def Leaf.hidden", "def Leaf.hidden")]:
        assert after[new][0] == original[old][0]
    assert after["def Leaf.hidden"][1] != original["def Leaf.hidden"][1]
    restored = work / "restored"
    restored.mkdir()
    run("store", "checkout", final, restored, cwd=work)
    text = (restored / "src/Main.pr").read_text()
    assert shadow.replace("inc(next)", "increment(next)") in text and "twice(increment(20))" in text, text
    binary = work / "program"
    run("build", "src/Main.pr", "-o", binary, cwd=restored)
    assert subprocess.check_output([binary], text=True) == "42\ntrue\ncircle\n"
    # The checkout still matches the original generation. A later hand
    # edit must not be mistaken for that deliberately unprojected base.
    source = src / "Main.pr"
    old = source.read_bytes()
    source.write_bytes(old + b"-- hand edit\n")
    patch("publish", changed, batch, final, refused="working source conflict")
    assert head.read_text() == f"{base.name} {changed.name}\n"
    source.write_bytes(old)
    patch("publish", changed, batch, final)
    patch("rollback", final, base, refused="predecessor")
    patch("rollback", final, changed)
    assert head.read_text() == f"{final.name} {changed.name}\n"
    assert (src / "Leaf.pr").read_text() == leaf + '\nfn obsolete() = 0\n'


def instance_change(run, snapshot, work):
    """Removing a derived instance invalidates an unchanged importing caller."""
    src = work / "src"
    src.mkdir(parents=True)
    (src / "Leaf.pr").write_text("pub type Ticket = Ticket(Int) deriving (Show)\n\n"
                                 "pub fn ticket(x : Int) = Ticket(x)\n")
    (src / "Main.pr").write_text("import Leaf (ticket, Ticket)\n\n"
                                 "fn main() = println(show(ticket(7)))\n")
    store = work / "history"
    base = Path(snapshot(run, store, src, "Main.pr")["generation"])
    raw, edits = work / "plan", work / "edits"
    program = work / "program"

    def patch(verb, *args, refused=None):
        return run("patch", verb, base, *args, cwd=src, refused=refused)

    remove = dict(op="replace", target="data Leaf.Ticket", source="pub type Ticket = Ticket(Int)")
    caller = dict(op="replace", target="def main",
                  source="fn main() = println(match ticket(7) of { Ticket(n) => n })")
    assert generation(patch("prime", work / "seed")) == base
    raw.write_text(json.dumps([remove]))
    edits.write_text(patch("refactor", raw))
    before = set(store.iterdir())
    patch("build", edits, program, refused="E3012")
    assert set(store.iterdir()) == before and not program.exists()
    raw.write_text(json.dumps([remove, caller]))
    edits.write_text(patch("refactor", raw))
    candidate = generation(patch("build", edits, program))
    assert subprocess.check_output([program], text=True) == "7\n"
    assert not (store / "HEAD").exists()
    assert generation(patch("publish", edits, candidate)) == candidate
    assert generation(run("patch", "rollback", candidate, base, cwd=src)) == base
