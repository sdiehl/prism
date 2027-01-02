"""Installed debugger, cut reconstruction and legacy input checks."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from replay_campaign import campaign


def exercise(image, work):
    env = dict(os.environ, HOME=str(work), PRISM_HOME=str(image))
    for name in ("PRISM_FRONTEND", "PRISM_LIB"):
        env.pop(name, None)

    def run(*args, stdin="", code=0):
        p = subprocess.run([image / "bin/prism", *args], cwd=work, input=stdin,
                           env=env, capture_output=True, text=True, timeout=60)
        assert (p.returncode == code if code is not None else p.returncode != 0), p
        return p

    file = work / "Main.pr"
    source = """fn say(x : String) = println(x)
fn main() =
  say("first")
  say(read_line())
  say("last")
"""
    file.write_text(source)
    result = run("exec", "steps", file, "--json", stdin="漢\n")
    marks = json.loads(result.stdout)
    assert [r["preview"] for r in marks["rows"]] == ["first", "\n", "漢", "漢", "\n", "last", "\n"]
    before = marks["rows"][3]["step"] - 1
    for i, stop in enumerate((("--at", "0"), ("--at-call", "say:2"),
                              ("--at-op", "Console.print:2"), ("--at", str(before)))):
        path = work / f"{i}.kont"
        start = run("exec", "suspend", file, *stop, "-o", path, stdin="漢\n")
        assert not path.stat().st_mode & 0o077
        if i == 2:
            assert f"--at {before}" in start.stderr
        rest = run("exec", "resume", file, path, stdin="漢\n" if not i else "wrong\n")
        assert start.stdout + rest.stdout == "first\n漢\nlast\n", (start, rest)
    assert (work / "2.kont").read_bytes() == path.read_bytes()
    original = path.read_bytes()
    run("exec", "suspend", file, "--at", "0", "-o", path, code=None)
    assert path.read_bytes() == original
    path.write_bytes(original[:-1])
    assert not run("exec", "resume", file, path, code=None).stdout
    path.write_bytes(original)
    file.write_text(source.replace("last", "changed"))
    assert not run("exec", "resume", file, path, code=None).stdout
    for args in ([], ["--at", "-2"], ["--at-call", "say:0"], ["--at-op", "Console.unknown"], ["--at", "2", "--at-op", "Console.print"]):
        run("exec", "suspend", file, *args, "-o", "invalid", code=None)
        assert not (work / "invalid").exists()
    file.write_text('fn main() = println(42)\n')
    assert run("exec", "suspend", file, "--at", "1000", "-o", "past").stdout == "42\n"
    assert not (work / "past").exists()

    file.write_text("""fn main() =
  let s = read_file("data")
  append_file("sentinel", "!")
  println(s)
  eprint("done")
  exit(7)
""")
    (work / "data").write_text("pinned")
    (work / "sentinel").write_text("")
    run("exec", "suspend", file, "--at-op", "Console.print", "-o", "io")
    (work / "data").unlink()
    rest = run("exec", "resume", file, "io", code=7)
    assert (rest.stdout, rest.stderr) == ("pinned\n", "done")
    assert (work / "sentinel").read_text() == "!"

    (work / "data").write_text("original")
    run("run", "--record", "trace", file, code=7)
    (work / "data").unlink()
    commands = "n\nnext\ngoto 4\nback\nprint\nlist\ng 100\nq\n"
    debug = run("exec", "debug", file, "trace", stdin=commands)
    assert not debug.stderr and "loaded 6 observations" in debug.stdout, debug
    assert re.findall(r"\[(\d+)/6\]", debug.stdout) == ["0", "1", "2", "4", "3", "6"]
    assert "output so far:\noriginal\n" in debug.stdout
    assert (work / "sentinel").read_text() == "!!"
    trace = work / "trace"
    trace.write_bytes(trace.read_bytes()[:-1])
    assert not run("exec", "debug", file, trace, stdin="list\n", code=None).stdout

    multi = Path(__file__).resolve().parent / "differential/traces/ResumeOrder.pr"
    run("exec", "suspend", multi, "--at-op", "FileSystem.append_file:4", "-o", "multi")
    events = work / "events"
    assert events.read_text() == "enter\nleft\nbranch 2\n"
    assert run("exec", "resume", multi, "multi").stdout == "3\n"
    assert events.read_text() == "enter\nleft\nbranch 2\nright\nbranch 1\ncleanup\n"

    file.write_text('fn main() =\n  print("\\n")\n  println(read_int())\n')
    marks = json.loads(run("exec", "steps", file, "--json", stdin="42\n").stdout)
    assert [r["op"] for r in marks["rows"]] == [
        "Console.print", "Console.read_int", "Console.print", "Console.newline"]

    old = Path(__file__).resolve().parents[1] / "fixtures/replay/observe.pr"
    trace = old.with_suffix(".replay")
    result = run("exec", "replay", old, trace)
    assert result.stdout == "héllo wörld\n0\ntrue\nα:β\nline two\n\n1990071630548588925\n", result
    assert result.stderr == "warn: a:b\n"
    file.write_text(old.read_text().replace("input.txt", "other.txt"))
    assert not run("exec", "replay", file, trace, code=None).stdout

    branches(run, work)
    source_debugger(run, work)
    edited_source(run, work)
    guests = work / "campaign"
    guests.mkdir()
    campaign(run, guests)


def branches(run, work):
    module = work / "Prompt.pr"
    module.write_text("pub fn ask() = read_line()\n")
    file = work / "Agent.pr"
    file.write_text("""import Prompt (ask)
fn main() =
  let first = ask()
  let second = ask()
  let n = read_int()
  println(first)
  println(second)
  if n == 1 then println("yes") else println("no")
""")
    parent = work / "original.trace"
    child = work / "changed.trace"
    run("run", file, "--record", parent, stdin="same\nsame\n1\n")
    original = parent.read_bytes()
    events = run("exec", "timeline", file, parent).stdout
    assert events.count("Prompt.pr:1:") == 2 and "Agent.pr:5:" in events, events
    assert "step " in events and "same" not in events
    edit = ("exec", "branch", file, parent, "--at")
    for index, answer in ((0, 2), (2, 7), (3, "42"), (3, 2**80), (4, "output"), (2, "same")):
        run(*edit, str(index), "--reply", json.dumps(answer), "-o", child, code=None)
        assert not child.exists()
    fork = (*edit, "2", "--reply", '"β"')
    run(*fork, "-o", parent, code=None)
    result = run(*fork, "-o", child)
    assert "first difference at event 2" in result.stdout, result
    assert "output: difference 3" in result.stdout and "Agent.pr:7:" in result.stdout, result
    assert "reply changed" in result.stdout and "output changed" in result.stdout
    assert "file effects: identical" in result.stdout and "Core steps" in result.stdout
    assert parent.read_bytes() == original and not child.stat().st_mode & 0o077
    assert run("exec", "diff", file, parent, child).stdout == result.stdout
    assert "Prompt.pr:1:" in run("exec", "debug", file, child, stdin="list\nq\n").stdout
    parent.unlink()
    assert run("exec", "replay", file, child).stdout == "same\nβ\nyes\n"
    run("exec", "test", file, child)
    # Move the call without changing the enclosing declaration span pinned by v1.
    file.write_text(file.read_text().replace("  let n = read_int()", "\n  let n =read_int()"))
    assert "Agent.pr:6:" in run("exec", "timeline", file, child).stdout
    run("exec", "test", file, child)
    broken = work / "broken.trace"
    broken.write_bytes(child.read_bytes()[:-1])
    broken.chmod(0o600)
    run("exec", "test", file, broken, code=None)
    file.write_text(file.read_text().replace("yes", "unexpected"))
    run("exec", "test", file, child, code=None)
    file.write_text("""fn main() =
  let name = read_line()
  let text = read_file(name)
  append_file("effects", "!")
  println(text)
""")
    (work / "a").write_text("old")
    (work / "b").write_text("new")
    run("run", file, "--record", parent, stdin="a\n")
    (work / "a").unlink()
    dest = work / "alternative.trace"
    fork = (*edit, "1", "--reply", '"b"', "-o", dest)
    for flags in ((), ("--allow", "Env.getenv"), ("--allow", "FileSystem.append_file")):
        err = run(*fork, *flags, code=None).stderr
        if not flags:
            assert "FileSystem.read_file" in err and "Agent.pr:3:" in err, err
        assert not dest.exists()
    # Grant one read capability. A new suffix cannot borrow the old write.
    run(*fork, "--allow", "FileSystem.read_file", code=None)
    assert not dest.exists() and (work / "effects").read_text() == "!"
    run(*edit, "2", "--reply", '"override"', "-o", dest)
    assert run("exec", "replay", file, dest).stdout == "override\n"
    assert (work / "effects").read_text() == "!"

    file.write_text("""fn main() =
  let n = read_int()
  if n == 1 then append_file("effects", "!") else Ok(())
  exit(n)
""")
    writes = work / "writes.trace"
    skip = work / "skip.trace"
    run("run", file, "--record", writes, stdin="1\n", code=1)
    comparison = run("exec", "branch", file, writes, "--at", "1", "--reply", "0", "-o", skip)
    assert "file effects: different" in comparison.stdout and "writes: difference 1" in comparison.stdout
    assert "exit 1 at" in comparison.stdout and "exit 0 at" in comparison.stdout
    assert (work / "effects").read_text() == "!!"
    run("exec", "test", file, skip)
    file.write_text("fn main() = println(read_file(read_line()))\n")
    live = work / "live.trace"
    run("run", file, "--record", live, stdin="b\n")
    (work / "a").write_text("granted")
    child = work / "granted.trace"
    run("exec", "branch", file, live, "--at", "1", "--reply", '"a"',
        "--allow", "FileSystem.read_file", "-o", child)
    (work / "a").unlink()
    assert run("exec", "replay", file, child).stdout == "granted\n"
    run("exec", "test", file, child)


def source_debugger(run, work):
    file = work / "Travel.pr"
    file.write_text("""effect Ask
  ask() : Int

fn compute(x : Int) =
  let y = x + 1
  let z = ask()
  let y = y + z
  println(y)

fn main() =
  let n = read_int()
  handle compute(n) with
    ask() resume k => k(5)
    return r => r
""")
    trace = work / "travel.trace"
    assert run("run", file, "--record", trace, stdin="7\n").stdout == "13\n"

    def debug(*commands):
        return run("exec", "debug", file, trace, stdin="\n".join((*commands, "quit", ""))).stdout

    view = debug("break Travel.pr:6", "continue", "state", "goto 2", "state",
                 "reverse-continue", "state", "clear", "verify")
    assert re.search(r"verified [1-9]\d* source stops", view), view
    assert view.count("Travel.pr:6:") == 2, view
    assert view.count("y : Int = 8") == 2 and view.count("y : Int = 13") == 1, view
    assert "stack: compute <- main" in view and "Ask.ask" in view, view
    assert "x : Int = 7" in view and "%" not in view, view
    steps = debug("line", "call", "back-call", "break compute", "continue", "line",
                  "back-line", "goto 0", "effect", "effect", "state", "back-effect")
    assert "Travel.pr:5:" in steps and "Travel.pr:6:" in steps, steps
    assert "perform ask" in steps and steps.count("read int 7") == 2, steps

    # The same source location has two distinct dynamic environments.
    trace = work / "twice.trace"
    file.write_text("""fn emit(x : Int) = println(x)
fn main() =
  emit(41)
  emit(42)
""")
    run("run", file, "--record", trace)
    visits = debug("break emit", "continue", "locals", "continue", "locals",
                   "reverse-continue", "locals")
    assert re.findall(r"locals: x : Int = (\d+)", visits) == ["41", "42", "41"], visits
    changes = debug("goto 3", "last local x", "goto 1", "last local x")
    assert re.search(r"local x: 41 -> 42 at .*Travel.pr:", changes), changes
    assert "no earlier change" in changes, changes
    calls = debug("call", "call", "back-call")
    assert re.findall(r"Travel.pr:(\d+):", calls) == ["3", "1", "3"], calls

    file = Path(__file__).resolve().parents[1] / "fixtures/replay/Handler.pr"
    trace = work / "handler.trace"
    assert run("run", file, "--record", trace).stdout == "5\n"
    changes = debug("goto 2", "last count", "verify")
    assert re.search(r"count: 2 -> 5 at .*Handler.pr:8:7", changes), changes
    assert "verified " in changes, changes


def edited_source(run, work):
    before = work / "Original.pr"
    after = work / "Edited.pr"
    recording = work / "source.trace"
    source = '''fn fetch() = read_file("old")
fn main() =
  println(fetch())
  append_file("audit", "!")
'''
    before.write_text(source)
    (work / "old").write_text("saved")
    run("run", before, "--record", recording)
    (work / "old").unlink()
    original = recording.read_bytes()
    view = run("exec", "debug", before, recording, stdin="verify\ngoto 2\nstate\nquit\n")
    assert re.search(r"verified [1-9]\d* source stops", view.stdout), view
    assert (work / "audit").read_text() == "!" and not (work / "old").exists()
    check = ("exec", "compare", before, recording, after)
    after.write_text(source.replace("println(fetch())", "let reply = fetch()\n  println(reply)"))
    assert "exact observation match" in run(*check).stdout
    run("exec", "replay", after, recording, code=None)
    after.write_text(source.replace('"old"', '"new"'))
    refusal = run(*check, code=None).stderr
    assert "FileSystem.read_file" in refusal and "Edited.pr:1:" in refusal and "fetch" in refusal, refusal
    after.write_text(source.replace("println(fetch())", 'println("saved")'))
    assert "event 1" in run(*check, code=None).stderr
    after.write_text(source.replace('append_file("audit", "!")', 'println("extra")'))
    assert "Edited.pr:4:" in run(*check, code=None).stderr
    after.write_text(source.replace('append_file("audit", "!")', '()'))
    assert "missing event" in run(*check, code=None).stderr
    after.write_text(source.replace('append_file("audit", "!")', 'append_file("audit", "?")'))
    mismatch = run(*check, code=None).stderr
    assert "FileSystem.append_file" in mismatch and "Edited.pr:4:" in mismatch, mismatch
    after.write_text(source + "  exit(9)\n")
    assert "termination changed" in run(*check, code=None).stderr
    assert (work / "audit").read_text() == "!" and recording.read_bytes() == original


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        exercise(Path(sys.argv[1]).resolve(), Path(directory))
    print("execution control passed")
