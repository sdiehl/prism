"""Installed debugger, cut reconstruction and legacy input checks."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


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


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        exercise(Path(sys.argv[1]).resolve(), Path(directory))
    print("execution control passed")
