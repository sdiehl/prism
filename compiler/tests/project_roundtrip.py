"""Publish a project root, write its source tree back out and read it again.

The compiler's own tree must return byte for byte and produce the same roots.
A small project supplies the controls: a comment or a renamed local moves only
the source projection, and a changed meaning moves the semantic root. A file
that is not a module is named by digest and must already be in the destination.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from project_edits import transactions
from project_refactor import instance_change, structural
from project_pack import ENTRIES, PROBES, check_library, pack, record, restore, unpack

COMPILER = Path(__file__).resolve().parents[1]

MANIFEST = """import Project (..)

fn config() : Project =
  { project("sample", "0.1.0")
  | authors = ["Sample Author"]
  , maintainers = ["sample@example.invalid"]
  , license = MIT
  , description = Some("A project with one external file.")
  , entry = "src/Main.pr"
  }
"""

TOML = """[package]
name = "sample"
version = "0.1.0"
authors = ["Sample Author"]
maintainers = ["sample@example.invalid"]
license = "MIT"
description = "A project with one external file."

[bin]
entry = "src/Main.pr"
"""

MANIFESTS = {"prism.pr": MANIFEST, "prism.toml": TOML}
LOCK = "".join((COMPILER / "prism.lock").read_text().splitlines(True)[:2])

HOST = "int host(void) { return 0; }\n"

LEAF = """-- | A dependency.
pub fn inc(x : Int) = x + 1

fn hidden(x : Int) = x * 2

pub fn twice(x : Int) = hidden(x)
"""

MAIN = """import Leaf (inc, twice)

type Shape = Circle(Int) | Square(Int) deriving (Eq)

class Named(a)
  label : (a) -> String

class Sized(a)
  size : (a) -> Int

instance namedShape : Named(Shape)
  fn label(s) =
    match s of
      Circle(_) => "circle"
      Square(_) => "square"

fn even(n : Int) : Bool = if n == 0 then true else odd(n - 1)

fn odd(n : Int) : Bool = if n == 0 then false else even(n - 1)

fn main() =
  println(twice(inc(20)))
  println(even(10))
  println(label(Circle(1)))
"""


def driver(image, library=None, *, graph_cache=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("PRISM_", "GIT_"))}

    if graph_cache is not None:
        env["PRISM_GRAPH_CACHE"] = str(graph_cache)
    if library is not None:
        env["PRISM_LIB"] = str(library.resolve(strict=True))

    def run(*args, cwd, refused=None):
        result = subprocess.run([image / "bin/prism", *args], cwd=cwd, env=env,
                                text=True, capture_output=True, timeout=900)
        if refused is not None:
            assert result.returncode > 0 and refused in result.stderr, (args, result)
            return None
        assert result.returncode == 0, (args, result.stderr)
        return result.stdout

    return run


def snapshot(run, store, project, entry):
    rows = [line.split("\t") for line in
            run("store", "snapshot", store, entry, cwd=project).splitlines()]
    report = {row[0]: row[1] for row in rows[:9]}
    report["faults"] = ["\t".join(row) for row in rows[9:]]
    return report


def graph_queries(run, work, base, edited, comment, manifest):
    """A private leaf changes one body and moves two callers' linked addresses."""
    old = Path(base["generation"])
    new = Path(edited["generation"])

    def query(verb, name, root=old):
        return json.loads(run("store", verb, root, name, "--json", cwd=work))

    def diff(other):
        return json.loads(run("diff", old, other, "--json", cwd=work))

    assert "fn twice(x : Int) = hidden(x)" in run("store", "show", old, "Leaf.twice", cwd=work)
    twice = query("show", "Leaf.twice")
    assert twice["namespace"] == base["root"]
    assert twice["object"] and twice["dependencies"] == query("dependencies", "Leaf.twice")
    hidden, = twice["dependencies"]
    assert hidden.startswith("def Leaf") and hidden.endswith("hidden"), hidden
    assert query("dependents", hidden) == ["def Leaf.twice"]
    assert query("dependencies", "even") == ["def odd"]
    assert "def even" in query("dependents", "odd")
    after = query("show", "Leaf.twice", new)
    assert twice["body"] == after["body"] and twice["address"] != after["address"]
    run("store", "show", old, "missing", cwd=work, refused="unknown Core subject")

    changed = diff(new)
    entries = {d["id"]: d["status"] for d in changed["entries"]}
    assert entries == {hidden[4:]: "changed", "Leaf.twice": "cone", "main": "cone"}, entries
    live = json.loads(run("diff", f"base/{manifest}", f"body/{manifest}", "--json", cwd=work))
    assert {d["id"]: d["status"] for d in live["entries"]} == entries, live
    for side in ("old", "new"):
        for key in ("contract", "projection"):
            assert live["envelope"][side][key] == changed["envelope"][side][key], key
    summary = run("diff", old, new, cwd=work)
    assert "1 changed" in summary and "2 affected" in summary, summary
    cosmetic = diff(comment["generation"])
    assert cosmetic["entries"] == []
    sides = cosmetic["envelope"]
    assert sides["old"]["contract"] == sides["new"]["contract"]
    assert sides["old"]["projection"] != sides["new"]["projection"]

    # One broken shard must fail its own query without making other bodies unreadable.
    damaged = work / "damaged-core"
    shutil.copytree(old, damaged)
    body = twice["body"]
    (damaged / "objects" / body[:2] / body[2:]).write_text("corrupt")
    assert query("show", "even", damaged) == query("show", "even")
    run("store", "show", damaged, "Leaf.twice", cwd=work, refused="corrupt Core object")
    out = work / "bad-body"
    (out / "src").mkdir(parents=True)
    (out / "src/host.c").write_text(HOST)
    run("store", "checkout", damaged, out, cwd=work, refused="corrupt")
    assert list(out.rglob("*.pr")) == []
    (damaged / "index/names").write_text("corrupt")
    run("diff", old, damaged, cwd=work, refused="inconsistent project seal")


def private_operations(run, work):
    """Fresh counters, local spelling and string payloads have distinct roles."""
    source = (COMPILER / "tests/fixtures/graph/Private.pr").read_text()

    def graph(text):
        (work / "Main.pr").write_text(text)
        return snapshot(run, work / "history", work, "Main.pr")

    base = graph(source)
    old = base["generation"]
    edited = graph(source.replace("x + 1", "(x + 1) * 2"))
    report = json.loads(run("diff", old, edited["generation"], "--json", cwd=work))
    statuses = {row["id"]: row["status"] for row in report["entries"]}
    assert statuses == {"earlier": "changed", "main": "cone"}, statuses
    renamed = graph(source.replace("first", "left").replace("get@left", "get@first"))
    assert renamed["root"] == base["root"] and renamed["projection"] != base["projection"]
    for original, changed in (("get@first", "get@left"), ("+ g.ask()", "+ f.ask()"),
                              ("first + second", "first + first")):
        assert graph(source.replace(original, changed))["root"] != base["root"], changed


def agent_fixture(work, modules):
    """Two tracked modules and a test file in a fresh project."""
    repo = work / "checkout"
    src = repo / "src"
    src.mkdir(parents=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}

    def git(*args):
        return subprocess.check_output(
            ["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
             "-c", "core.hooksPath=/dev/null", "-c", "commit.gpgsign=false", *args],
            cwd=repo, env=env, text=True)

    git("init", "-q")
    (repo / "prism.pr").write_text(MANIFEST)
    (repo / "prism.lock").write_text(LOCK)
    for name, text in modules.items():
        (src / name).write_text(text)
    tests = src / "Tests.pr"
    tests.write_text("test fn truth() = guard(true)\n")
    git("add", ".")
    git("commit", "-qm", "base")
    return repo, git


def agent_edits(run, work):
    """Review a plan by binding ID, then project it without touching the Git index."""
    repo, git = agent_fixture(work, {"Main.pr": MAIN, "Leaf.pr": LEAF})
    src = repo / "src"
    main, leaf = src / "Main.pr", src / "Leaf.pr"
    tests = src / "Tests.pr"
    head = git("rev-parse", "HEAD")
    store = work / "store"
    base = Path(snapshot(run, store, repo, "src/Main.pr")["generation"])

    def patch(*args, refused=None):
        return run("patch", *args, cwd=repo, refused=refused)

    def inspect(root, name):
        return json.loads(patch("inspect", root, name))

    before = inspect(base, "Leaf.hidden")
    uid = before["id"]
    assert before["generation"] == base.name and before["file"] == "src/Leaf.pr"
    assert before["source"] == "fn hidden(x : Int) = x * 2", before
    assert "def Leaf.twice" in before["core"]["dependents"], before
    assert inspect(base, "def Leaf.inc")["source"].startswith("pub fn inc")
    assert inspect(base, "ctor Circle")["source"] == "Circle(Int)"
    patch("inspect", base, "Leaf.missing", refused="expected one definition")
    plan = work / "plan.json"
    edits = [dict(op="replace", target=uid, source="fn hidden(x : Int) = x * 3"),
             dict(op="rename", target="def Leaf.inc", name="increment")]
    plan.write_text(json.dumps(edits))
    preview = json.loads(patch("preview", base, plan))
    candidate = Path(preview["candidate"])
    assert preview["base"] == str(base)
    assert "x * 3" in preview["diff"] and "increment(20)" in preview["diff"]
    assert not git("status", "--porcelain") and not (store / "HEAD").exists()
    plan.write_text(json.dumps(edits[:1]))
    patch("land", base, plan, candidate, refused="rechecked generation differs")
    assert not git("status", "--porcelain") and not (store / "HEAD").exists()
    plan.write_text(json.dumps(edits))
    leaf.write_text(LEAF + "-- concurrent edit\n")
    assert inspect(base, uid) == before
    patch("land", base, plan, candidate, refused="working source")
    assert not (store / "HEAD").exists() and main.read_text() == MAIN
    leaf.write_text(LEAF)
    patch("land", base, plan, candidate)
    assert git("rev-parse", "HEAD") == head and not git("diff", "--cached")
    assert (store / "HEAD").read_text() == f"{base.name} {candidate.name}\n"
    assert leaf.read_text() == LEAF.replace("fn inc(", "fn increment(").replace("* 2", "* 3")
    assert main.read_text() == MAIN.replace("inc", "increment")
    after = inspect(candidate, uid)
    assert after["address"] != before["address"] and after["source"] == edits[0]["source"]
    assert run("run", "src/Main.pr", cwd=repo) == "63\ntrue\ncircle\n"
    patch("project", base, candidate)

    # Graph editing also covers test-only modules without executable entry points.
    library = Path(snapshot(run, work / "spec", repo, "src/Tests.pr")["generation"])
    test_id = inspect(library, "test truth")["id"]
    plan.write_text(json.dumps([
        dict(op="replace", target=test_id, source="test fn truth()=guard(1==1)"),
        dict(op="add", module="", source="test fn extra()=guard(true)"),
    ]))
    checked = json.loads(patch("preview", library, plan))["candidate"]
    patch("land", library, plan, checked)
    assert inspect(checked, test_id)["source"] == "test fn truth() = guard(1 == 1)"
    assert inspect(checked, "test extra")["source"] == "test fn extra() = guard(true)"
    assert not git("diff", "--cached")
    run("build", "src/Tests.pr", cwd=repo, refused="main()")


def controls(run, work, manifest):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    subprocess.run(["git", "init", "-q"], cwd=work, env=env, check=True)

    def variant(label, leaf=LEAF, main=MAIN, host=HOST):
        project = work / label
        (project / "src").mkdir(parents=True)
        (project / manifest).write_text(MANIFESTS[manifest])
        (project / "prism.lock").write_text(LOCK)
        (project / "src/Leaf.pr").write_text(leaf)
        (project / "src/Main.pr").write_text(main)
        (project / "src/host.c").write_text(host)
        return project, snapshot(run, work / "store", project, "src/Main.pr")

    project, base = variant("base")
    assert base["open"] == "0" and base["untiled"] == "0", base
    assert base["modules"] == "2" and base["declarations"] == "10", base
    assert base["carried"] == "2" and base["external"] == "1", base
    assert set(record(base["generation"], "deps", "carried")) == {manifest, "prism.lock"}
    assert set(record(base["generation"], "deps", "file")) == {"src/Main.pr", "src/Leaf.pr"}
    assert record(base["generation"], "names", "external") == ["src/host.c"]
    if manifest == "prism.pr":
        # Recorded before sharing discovery. A sibling TOML file must not alter either hash.
        (project / "prism.lock").unlink()
        (project / "prism.toml").write_text("ignored")
        prior = snapshot(run, work / "store", project, "src/Main.pr")
        assert prior["root"] == "11089f6ff5c73e78c48e0420d9bf45da461a26af79813de445cf5e1dcdae127f"
        assert prior["projection"] == "04f98dadc294c50dfc98c1a4a87ec3e898d72315b9e046cdd4123c77e130c304"
        (project / "prism.toml").unlink()
        (project / "prism.lock").write_text(LOCK)
    again = snapshot(run, work / "store", project, "src/Main.pr")
    assert again == base

    def moved(report, root, projection):
        assert (report["root"] != base["root"]) == root, report
        assert (report["projection"] != base["projection"]) == projection, report

    _, comment = variant("comment", leaf=LEAF.replace("fn hidden", "-- Doubles.\n\nfn hidden"))
    moved(comment, root=False, projection=True)
    moved(variant("local", leaf=LEAF.replace("hidden(x : Int) = x * 2", "hidden(y : Int) = y * 2"))[1],
          root=False, projection=True)
    _, edited = variant("body", leaf=LEAF.replace("x * 2", "x * 3"))
    moved(edited, root=True, projection=True)
    graph_queries(run, work, base, edited, comment, manifest)
    _, renamed = variant("renamed", leaf=LEAF.replace("hidden", "double"))
    summary = run("diff", base["generation"], renamed["generation"], cwd=work)
    assert "1 moved" in summary, summary
    run("diff", base["generation"], "body", cwd=work, refused="two snapshot generation directories")
    moved(variant("export", leaf=LEAF.replace("fn hidden", "pub fn hidden"))[1],
          root=True, projection=True)
    moved(variant("import", main=MAIN.replace("import Leaf (inc, twice)", "import Leaf (twice, inc)"))[1],
          root=False, projection=True)
    moved(variant("class", main=MAIN.replace("size : (a) -> Int", "size : (a) -> String"))[1],
          root=True, projection=True)
    # An external file is named by the root and absent from the projection.
    moved(variant("host", host=HOST.replace("0", "1"))[1], root=True, projection=False)

    generation = Path(base["generation"])
    files = (manifest, "prism.lock", "src/Leaf.pr", "src/Main.pr", "src/host.c")

    def destination(label, host=HOST):
        out = work / label
        (out / "src").mkdir(parents=True)
        if host is not None:
            (out / "src/host.c").write_text(host)
        return out

    out = destination("out")
    assert run("store", "checkout", generation, out, cwd=work).strip() == "4 files"
    assert all((out / name).read_bytes() == (project / name).read_bytes() for name in files)
    program = work / "restored-program"
    run("build", ".", "--backend", "native", "-o", program, cwd=out)
    assert subprocess.check_output([program], text=True, timeout=20).splitlines()[0] == "42"
    assert snapshot(run, work / "store", out, "src/Main.pr") == base
    if manifest == "prism.toml":
        blocked = destination("shadow")
        (blocked / "prism.pr").write_text(MANIFEST)
        run("store", "checkout", generation, blocked, cwd=work, refused="manifest conflicts")
        assert not (blocked / manifest).exists() and not (blocked / "src/Main.pr").exists()
    logo = b"\x89PNG\r\n\x1a\n\x00\xff"
    (project / "src/logo.png").write_bytes(logo)
    binary = snapshot(run, work / "store", project, "src/Main.pr")
    assert binary["external"] == "2"
    assert set(record(binary["generation"], "names", "external")) == {"src/host.c", "src/logo.png"}
    moved(binary, root=True, projection=False)
    assets = destination("assets")
    (assets / "src/logo.png").write_bytes(logo[:-1])
    run("store", "checkout", binary["generation"], assets, cwd=work, refused="logo.png differs")
    assert not list(assets.rglob("*.pr"))
    (assets / "src/logo.png").write_bytes(logo)
    run("store", "checkout", binary["generation"], assets, cwd=work)
    assert (assets / "src/logo.png").read_bytes() == logo

    outside = destination("outside")
    sentinel = outside / "src/Main.pr"
    sentinel.write_text("untouched")
    for kind in ("existing", "link", "directory", "root"):
        dest = destination(kind)
        if kind == "existing":
            (dest / "src/Main.pr").write_text("untouched")
        elif kind == "link":
            (dest / "src/Main.pr").symlink_to(sentinel)
        elif kind == "directory":
            shutil.rmtree(dest / "src")
            (dest / "src").symlink_to(outside / "src")
        else:
            dest = dest / "alias"
            dest.symlink_to(outside)
        run("store", "checkout", generation, dest, cwd=work, refused="")
        assert not (dest / manifest).exists() and not (dest / "src/Leaf.pr").exists()
        assert (dest / "src/Main.pr").read_text() == sentinel.read_text() == "untouched"

    # Nothing is written until every external file is present and unchanged.
    absent = destination("absent", host=None)
    run("store", "checkout", generation, absent, cwd=work, refused="missing external file src/host.c")
    altered = destination("altered", host=HOST + "\n")
    run("store", "checkout", generation, altered, cwd=work, refused="external file src/host.c differs")
    assert not (absent / manifest).exists() and not (altered / manifest).exists()
    # A stored segment is checked against its address before any file is trusted.
    damaged = work / "damaged"
    shutil.copytree(generation, damaged)
    sources = [p for p in (damaged / "objects").rglob("*") if p.is_file() and b"hidden" in p.read_bytes()]
    victim = min(sources, key=lambda p: p.stat().st_size)
    victim.write_bytes(victim.read_bytes() + b"\n")
    run("store", "checkout", damaged, destination("refused"), cwd=work, refused="corrupt source object")
    assert not list((work / "refused").rglob("*.pr"))
    escape = work / "escape"
    shutil.copytree(generation, escape)
    listing = escape / "index/deps"
    original = listing.read_text()
    for name in ("src/Evil.pr", "../Leaf.pr"):
        listing.write_text(original.replace("src/Leaf.pr", name))
        dest = destination(Path(name).stem)
        run("store", "checkout", escape, dest, cwd=work, refused="inconsistent project seal")
        assert not list(dest.rglob("*.pr")) and not (work / "Leaf.pr").exists()


def roundtrip(run, work, project, entry, first, packed):
    generation = packed / entry
    copy = work / "copy"
    written = record(generation, "deps", "file") + record(generation, "deps", "carried")
    count = restore(run, packed, entry, copy)
    assert count == f"{len(written)} files", (count, first)
    assert len(written) == int(first["modules"]) + int(first["carried"]), first
    differing = [name for name in written
                 if (copy / name).read_bytes() != (project / name).read_bytes()]
    assert not differing, differing
    second = snapshot(run, work / "second", copy, f"src/{entry}")
    for key in first:
        if key not in ("generation", "faults"):
            assert second[key] == first[key], (key, first, second)
    assert Path(second["generation"]).name == Path(first["generation"]).name
    return set(written)


def compiler_graph(run, work, project, image, archive, library):
    # The two support roots are scaffolding, never written into the checkout.
    support = work / "support"
    shutil.copytree(project / "src", support / "src")
    for name in ("prism.pr", "prism.lock"):
        shutil.copyfile(project / name, support / name)
    shutil.copytree(project / "vendor", support / "vendor")
    reports = {}
    for entry in ENTRIES:
        base = work / entry
        base.mkdir()
        if entry in PROBES:
            path = support / "src" / entry
            with path.open("x") as stream:
                for module in PROBES[entry]:
                    print(f"import {module}", file=stream)
                print("\nfn main() = ()", file=stream)
        source = support if entry in PROBES else project
        report = snapshot(run, base / "first", source, f"src/{entry}")
        assert report["open"] == "0" and report["untiled"] == "0", report["faults"]
        reports[entry] = report
        print(f"{entry}: root {report['root']} projection {report['projection']} "
              f"modules {report['modules']} declarations {report['declarations']} "
              f"carried {report['carried']} external {report['external']}", flush=True)
    pack(archive, {key: Path(r["generation"]) for key, r in reports.items()}, project, library)
    packed = work / "packed"
    unpack(archive, packed)
    recovered = driver(image, packed / "inputs/lib")
    reached = set()
    for entry, report in reports.items():
        source = support if entry in PROBES else project
        reached.update(roundtrip(recovered, work / entry, source, entry, report, packed))
    check_coverage(project, reached)


def check_coverage(project, reached):
    present = {str(p.relative_to(project)) for p in (project / "src").rglob("*.pr")}
    covered = {name for name in reached if name.startswith("src/")} - {"src/" + p for p in PROBES}
    if present != covered:
        raise ValueError(f"compiler graph coverage mismatch: {sorted(present ^ covered)}")
    print(f"round trip: all {len(present)} compiler modules covered")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("--project", type=Path, default=COMPILER,
                        help="compiler project directory to round trip")
    parser.add_argument("--controls-only", action="store_true")
    parser.add_argument("--pack", type=Path, help="write the published generations to this archive")
    parser.add_argument("--library", type=Path, help="qualified library for a single-file image")
    options = parser.parse_args()
    image = options.image.resolve(strict=True)
    library = options.library or image / "lib"
    if not options.controls_only:
        if not library.is_dir():
            parser.error("use --library with the qualified library for a single-file image")
        check_library(library)
    run = driver(image, options.library)
    project = options.project.resolve(strict=True)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name, manifest in MANIFESTS.items():
            directory = work / name.split(".")[-1]
            directory.mkdir()
            controls(run, directory, name)
            transactions(run, snapshot, directory / "transactions", name, manifest, LOCK)
        agent_edits(run, work / "agent")
        structural(run, snapshot, work / "structural", MANIFEST, LOCK, LEAF, MAIN)
        instance_change(run, snapshot, work / "instance")
        (work / "private").mkdir()
        private_operations(run, work / "private")
        if options.controls_only:
            return
        compiler_graph(run, work, project, image, options.pack or work / "project.tar", library)


if __name__ == "__main__":
    main()
