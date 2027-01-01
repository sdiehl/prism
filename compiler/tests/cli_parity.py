"""Exercise new CLI leaves against an installed compiler in an empty home."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import xml.etree.ElementTree as ET

from watch_client import replace_file, watch


def watch_edits(cli, work, env):
    source = work / "Watch.pr"
    module = work / "Factor.pr"
    module.write_text("pub fn factor() = 1\n")
    initial = "import Factor (factor)\nfn main() = println(factor() + 1)\n"
    source.write_text(initial)
    with watch(cli, source, env, "--stats") as step:
        assert "check watch cold " in step()
        replace_file(source, initial.replace("+ 1", '+ "oops"'))
        assert "E1022" in step()
        replace_file(source, initial.replace("+ 1", "+ 2"))
        assert "check watch specialized " in step()
        replace_file(source, initial)
        assert "check watch answer " in step()
        replace_file(module, 'pub fn factor() = "wrong"\n')
        assert "E3012" in step()
        replace_file(module, "pub fn factor() = 2\n")
        assert "check watch dependency " in step()
        shadow = "fn main() = let map = 3 in map\n"
        replace_file(source, shadow)
        assert "W0001" in step()
        replace_file(source, shadow + "\n")
        assert "W0001" in step()
        replace_file(source, shadow)
        replay = step()
        assert "check watch answer" in replay and "W0001" in replay, replay
    with watch(cli, source, env, "--no-warn-shadowing") as step:
        assert "W0001" not in step()
    replace_file(source, initial)
    with watch(cli, source, env, "--no-cache", "--stats") as step:
        assert "check uncached" in step()
    worker = work / "watch-worker"
    worker.write_text("#!/bin/sh\necho 'override called' >&2\nexit 1\n")
    worker.chmod(0o755)
    with watch(cli, source, dict(env, PRISM_FRONTEND=str(worker))) as step:
        assert "override called" in step()
    with watch(cli, source, env, "--json") as step:
        assert "[]" in step()
        replace_file(source, "fn main() = unknown_watch_name\n")
        assert "unknown_watch_name" in step()
        replace_file(source, initial)
        assert "[]" in step()


def direct_compilation(run, work):
    folder = work / "source files"
    folder.mkdir()
    source = folder / "Hello.pr"
    source.write_text("fn main() = println(42)\n")
    for argv, output in (
        ((source,), "Hello"),
        ((source, "-o", "short name"), "short name"),
        (("--out", "long", source), "long"),
        (("--out=equals", source), "equals"),
    ):
        run(*argv)
        executable = work / output
        assert subprocess.check_output([executable], cwd=work, timeout=10) == b"42\n"
        executable.unlink()
    source.unlink()
    folder.rmdir()


def repl_commands(run, work, env):
    for path in ((), ("run",), ("repl",), ("pkg", "publish")):
        assert run("help", *path) == run(*path, "--help"), path
    run("help", "run", "--", success=False)
    run("help", "not-a-command", success=False)

    # A bare :edit creates a file segment without copying prompt definitions.
    # Subsequent :edit and :reload must target that same file.
    editor = work / "test editor"
    editor.write_text("""#!/bin/sh
set -eu
if test -s "$1"; then
    echo 'fn edited() = saved(41)' > "$1"
else
    echo 'fn edited() = saved(40)' > "$1"
fi
""")
    editor.chmod(0o755)
    env.update(VISUAL=str(editor), EDITOR="/usr/bin/false")
    try:
        output = run("repl", stdin="fn saved(n) = n + 1\n:ed\nedited()\n:edit\n:r\nedited()\n:q\n")
        assert output.splitlines()[1:] == ["ok", "ok", "41 : Int", "ok", "ok", "42 : Int"], output
    finally:
        del env["VISUAL"], env["EDITOR"]

    # The wrapper for an expression must not close an imported callback's row.
    signature = run("repl", stdin=":t map\n:i map\n:q\n").splitlines()
    assert len(signature) == 3 and signature[2] == "Data.List." + signature[1], signature
    assert signature[1].count("! {| e0}") == 2, signature


def command_options(run, work, env):
    cases = work / "Selection.pr"
    cases.write_text("""import Test (..)
import Quickcheck (..)

-- test: tags(fast, property)
test fn positive() = property("positive", gen_const(5), shrink_int, \\(x) -> x > 0)
-- test: tags(slow)
test fn inspect() = println(arg(1))
-- test: skip(offline)
test fn offline() = exit(3)
""")
    assert run("test", cases, "--list", "--tag", "absent", "--tag=fast").strip() == "Selection::positive"
    replay = ["test", cases, "--tag", "property", "--case", "0", "--seed", "123"]
    assert "1 tests passed" in run(*replay)
    run(*replay, "--shrink-path", "root", success=False)
    run(*replay, "--shrink-path", "1.02", success=False)
    run("test", cases, "--case", "1", success=False)
    run("test", cases, "--case", "1", "--seed", "0", success=False)
    run("test", cases, "--tag", "slow", "--max-steps", "1", success=False)
    assert "-1" in run("test", cases, "--tag", "slow", "--show-output", "--seed", str(2**64-1))
    run("test", cases, "--seed", str(2**64), success=False)
    run("test", cases, "offline")
    lib = work / "library"
    (lib / "Inner").mkdir(parents=True)
    (lib / "Inner/Value.pr").write_text("pub fn value() = 42\n")
    (lib / "Top.pr").write_text("import Inner.Value (value)\npub fn answer() = value()\n")
    report = run("bootstrap", "check", "--native", "--library-root", lib, lib / "Top.pr", lib / "Inner/Value.pr", "--json")
    assert [json.loads(row)["file"] for row in report.splitlines()] == [str(lib / "Top.pr"), str(lib / "Inner/Value.pr")]
    run("bootstrap", "check", cases, "--library-root", lib, success=False)
    run("lint", "--native", "--advisory", cases)
    run("lint", "--native", "--interpret", cases, success=False)
    flags = ["--json", "--advisory", cases]
    native = run("lint", "--native", *flags)
    assert json.loads(native)["findings"]
    assert run("lint", "--interpret", *flags) == native
    # Exercise the installed default rules, including the denial exit status.
    unused = work / "Unused.pr"
    unused.write_text("fn orphan(input) = let discarded = 1 in ()\nfn main() = ()\n")
    findings = run("lint", "--json", unused, success=False)
    assert sorted(f["code"] for f in json.loads(findings)["findings"]) == ["L0111", "L0112", "L0113"]
    assert run("lint", "--native", "--json", unused, success=False) == findings
    assert run("lint", "--interpret", "--json", unused, success=False) == findings
    holes = work / "Partial.pr"
    holes.write_text('fn main() = if args_count() == 0 then println("?answer") else ?answer\n')
    run("run", holes, success=False)
    assert run("run", holes, "--defer-holes") == "?answer\n"
    run("run", holes, "--defer-holes", "--", "reach", success=False)

    inner = work / "Inner"
    inner.mkdir()
    leaf = inner / "Lib.pr"
    leaf.write_text("pub fn choose(n : Int) : Unit ! {IO} = if n == 0 then println(5) else ?a\n")
    (work / "Bridge.pr").write_text("import Inner.Lib (choose)\npub fn go(n : Int) = choose(n)\n")
    (inner / "Unused.pr").write_text("fn invalid(")
    entry = work / "Entry.pr"
    entry.write_text("import Bridge (go)\nfn main() = go(args_count())\n")
    saved = {p: p.read_bytes() for p in work.rglob("*.pr")}
    args = ("run", entry, "--defer-holes")
    assert run(*args, "--scheduler", "cooperative", diagnostic="Lib.pr byte") == "5\n"
    run(*args, "--", "reach", success=False, diagnostic="fatal: deferred hole ?a")
    general = (*args, "--general", "--backend", "native", "--opt", "2")
    assert run(*general) == "5\n"
    run(*general, "--", "reach", success=False, diagnostic="fatal: deferred hole ?a")
    run(*args, "--scheduler", "preemptive", success=False, diagnostic="only cooperative")
    for command in ("check", "run"):
        run(command, entry, success=False, diagnostic="E1021")
    assert all(path.read_bytes() == data for path, data in saved.items())
    (inner / "Unused.pr").unlink()


def exercise(image, work):
    cli = image / "bin/prism"
    env = dict(HOME=str(work), PATH=os.environ["PATH"], PRISM_STORE_PATH=str(work / "store"),
               PRISM_SIGN_MODE="unsigned", NO_COLOR="1")

    def run(*args, success=True, stdin="", diagnostic=None):
        p = subprocess.run([cli, *args], input=stdin, cwd=work, env=env, capture_output=True,
                           text=True, timeout=90)
        assert (p.returncode == 0 if success else p.returncode in (1, 2)), (args, p)
        if diagnostic:
            assert diagnostic in p.stderr, p
        return p.stdout

    direct_compilation(run, work)
    repl_commands(run, work, env)
    watch_edits(cli, work, env)
    command_options(run, work, env)
    main = work / "Main.pr"
    raw = "pub fn twice(a : Int) : Int = a * 2\nfn main() = println(twice(21))\n"
    main.write_text(raw)
    assert run("repl", "--no-banner") == run("--version").strip() + " | :help for commands\n"
    deferred = ":set +h\nfn choose(x : Int) : Int = if x == 0 then 5 else ?missing\nchoose(0)\n:quit\n"
    assert "5 : Int" in run("repl", "--no-banner", stdin=deferred)
    # Refusing to disable holes must leave the previous session usable.
    refused = deferred.replace("choose(0)", ":set -h\n:set\nchoose(0)")
    output = run("repl", "--no-banner", stdin=refused)
    assert "5 : Int" in output and any("+h " in line and "[on]" in line
                                      for line in output.splitlines()), output
    examples = work / "examples"
    examples.mkdir()
    (examples / "Input.pr").write_text("fn main() = println(read_line())\n")
    (examples / "Input.in").write_text("fixture content\n")
    assert "fixture content" in run("run", "--examples")
    assert "fixture content" not in run("run", "--examples", "examples", "--stdin", "empty")
    run("run", "--stdin", "empty", "Main.pr", success=False)
    hits = json.loads(run("search", "(Int) -> Int", "--in", "Main.pr", "--json", "--limit", "3"))
    assert [r["name"] for r in hits] == ["twice", "abs", "exit"], hits
    run("search", "?(broken", "--in", "Main.pr", success=False)
    run("search", "Int", "--limit", "0", "--in", "Main.pr", success=False)
    hole = work / "Hole.pr"
    ambiguous = "fn add(x : Int, y : Int) : Int = ?answer\n"
    hole.write_text(ambiguous)
    report, = json.loads(run("synth", "--at-hole", "?answer", "Hole.pr", "--limit", "3", "--json"))
    assert [r["expression"] for r in report["candidates"]] == ["x", "y", "0"]
    assert (report["line"], report["col"]) == (1, 34)
    run("synth", "--at-hole", "missing", "Hole.pr", success=False)
    run("check", "--fill", "Hole.pr")
    assert hole.read_text() == ambiguous
    hole.write_text("fn only(x : Int) : Int = ?answer\n")
    run("check", "--fill", "Hole.pr")
    assert hole.read_text() == "fn only(x : Int) : Int = x\n"
    run("check", "Hole.pr")
    assert "recompiled <root>" in run("lineage", "why-recompiled", "Main.pr")
    assert "reused <root>" in run("lineage", "why-recompiled", "Main.pr")
    main.write_text(raw.replace("21", "22"))
    assert "recompiled <root>" in run("lineage", "why-recompiled", "Main.pr")
    main.write_text(raw)
    (work / "Tests.pr").write_text('test fn works() = println("hello")\ntest fn okay() = ()\n')
    rows = [json.loads(s) for s in run("test", "Tests.pr", "--list", "--format", "json").splitlines()]
    assert [r["id"] for r in rows[1:-1]] == ["Tests::okay", "Tests::works"]
    assert rows[-1]["skipped"] == 2
    run("test", "Tests.pr", "--no-run")
    run("test", "Tests.pr", "unknown", "--fail-if-no-tests", success=False)
    out = run("test", "Tests.pr", "Tests::works", "--exact", "--show-output", "--junit", "tests.xml")
    assert "hello" in out and "okay" not in out
    assert ET.parse(work / "tests.xml").getroot().attrib["tests"] == "1"

    (work / "prism.pr").write_text('''import Project (..)
fn config() : Project = { project("sample", "0.1.0") | authors = ["Prism"], maintainers = ["Prism"], license = MIT, entry = "Main.pr" }
''')
    assert "(none)" in run("check", "--licenses")
    run("pkg", "accept-usage", ".")
    golden = work / "usage-summary.md"
    assert golden.read_text() == run("dump", "usage-summary-md", "Main.pr")
    world = ["pkg", "check-world", "--strict", "--json", "."]
    first = run(*world, "--strict-usage")
    (work / "prior.json").write_text(first)
    pkg, = json.loads(first)["packages"].values()
    assert pkg["gates"]["usage"] == "passed" and pkg["public_api"][0]["name"] == "twice"
    golden.write_text("stale\n")
    run(*world)
    run(*world, "--strict-usage", success=False)
    main.write_text(raw.replace("* 2", "* 3"))
    updated, = json.loads(run(*world, "--baseline", "prior.json"))["packages"].values()
    assert updated["public_api_changes"]["moved"][0]["name"] == "twice"
    main.write_text(raw)
    patch = ["patch", "create", "Main.pr", "twice", "replacement.pr"]
    (work / "replacement.pr").write_text(raw.splitlines()[0].replace("* 2", "* 3") + "\n")
    proposal = run(*patch)
    (work / "patch.json").write_text(proposal)
    spec = {"format": "prism-patch-behavior-corpus-v1", "cases": [{"name": "default"}]}
    corpus = work / "cases.json"
    corpus.write_text(json.dumps(spec))
    compare = ["patch", "behavior", "Main.pr", "patch.json", "cases.json"]
    report = json.loads(run(*compare))
    assert report["patch"] == json.loads(proposal)["digest"]
    assert report["relation"] == "behavior-changing"
    assert report["first_divergence"] == {
        "case": "default", "index": 0, "before": {"Stdout": [52, 50]}, "after": {"Stdout": [54, 51]}}
    trace = b'prism-observation-trace-v1\0[{"Stdout":[52,50]},{"Stdout":[10]},{"Return":"()"}]'
    assert report["cases"][0]["before_trace"] == hashlib.sha256(trace).hexdigest(), report
    spec["cases"] *= 2
    corpus.write_text(json.dumps(spec))
    run(*compare, success=False)
    fetch = json.loads(run("patch", "fetch", "Main.pr", "twice"))
    request = dict(protocol="prism-patch-protocol-v1", id=1, verb="fetch", target="twice")
    requests = ["invalid", json.dumps(dict(request, verb="unknown")), json.dumps(request)]
    responses = run("patch", "serve", "Main.pr", stdin="\n".join(requests) + "\n")
    bad, unknown, reply = map(json.loads, responses.splitlines())
    assert not bad["ok"] and not unknown["ok"]
    assert reply["ok"] and reply["id"] == 1 and reply["payload"] == fetch
    apply = ["patch", "apply", "Main.pr", "patch.json"]
    run(*apply)
    run("patch", "discard", "Main.pr")
    assert main.read_text() == raw
    run(*apply)
    assert main.read_text() == raw
    run("patch", "commit", "Main.pr")
    assert "* 3" in main.read_text()
    run(*apply, success=False)
    main.write_text(raw)

    run("pkg", "publish", "Main.pr", "--tag", "v1")
    run("pkg", "audit", success=False)
    assert "Main@v1" in run("pkg", "audit", "--allow-unsigned")
    index = work / "store/pkg/index"
    digest = index.read_text().strip().split("\t")[-1]
    blob = work / "store/objects" / digest[:2] / digest[2:]
    lock = work / "prism.lock"
    lock.write_text(f"prism-lock\tv2\nsample\tprism-core-hash-v2\t{digest}\thash {digest}\n")
    assert "locked sample" in run("pkg", "audit", "--allow-unsigned")
    lock.write_text("broken lock\n")
    run("pkg", "audit", "--allow-unsigned", success=False)
    lock.unlink()
    original = blob.read_bytes()
    blob.write_bytes(b"corrupt")
    run("pkg", "audit", "--allow-unsigned", success=False)
    run("pkg", "publish", "Main.pr", "--tag", "repair")
    assert blob.read_bytes() == original
    assert "Main@v1" in run("pkg", "audit", "--allow-unsigned")
    if shutil.which("ssh-keygen"):
        key = work / "signer"
        subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key], check=True)
        allowed = work / "allowed"
        allowed.write_text("dev@example.invalid " + key.with_suffix(".pub").read_text())
        env.update(PRISM_SIGN_MODE="ssh", PRISM_SIGN_KEY=str(key), PRISM_SIGN_ALLOWED_SIGNERS=str(allowed),
                   PRISM_SIGN_IDENTITY="dev@example.invalid", PRISM_STORE_PATH=str(work / "signed"))
        run("pkg", "publish", "Main.pr", "--tag", "release")
        run("pkg", "audit")
        index = work / "signed/pkg/index"
        index.write_text(index.read_text().replace("release", "different"))
        run("pkg", "audit", "--allow-unsigned", success=False)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp))
    print("CLI parity checks passed")
