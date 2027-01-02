"""Replay a committed row observation and reduce a failed retry offline."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from research_agent import research_agent

COMPILER = Path(__file__).resolve().parents[1]
PAGES = COMPILER / "fixtures/replay/pages"
SQLITE = COMPILER.parent / "packages/sqlite"


def row_change(run, work, obj):
    run("build", SQLITE / "tests/Watch.pr", "--foreign-object", obj,
        "--link-library", "sqlite3", "--backend-opt", "0", "-o", "watch")
    database = work / "test.db"
    receipt = run_writer(work / "watch", database)
    assert run_writer(work / "watch", database) == receipt
    database.unlink()
    (work / "row").write_bytes(receipt)
    (work / "Read.pr").write_text('fn main() = println(read_file("row"))\n')
    run("run", "Read.pr", "--record", "observed")
    (work / "row").unlink()
    result = run("exec", "debug", "Read.pr", "observed",
                 stdin="last row counter\ngoto 2\nlast row counter\nverify\nquit\n")
    assert result.count("no recorded change") == 1, result
    assert 'SqlInt(2)]" -> "[Sqlite.Protocol.SqlInt(5)]" at Read.pr:' in result, result
    assert "verified " in result and not database.exists(), result


def run_writer(binary, database):
    return subprocess.check_output([binary, database], timeout=30)


def pages(run, work):
    for file in PAGES.glob("*.pr"):
        shutil.copy(file, work)
    for key in "abcd":
        (work / key).write_text(key)
    assert run("run", "Run.pr", "--record", "parent") == "abcdb\n"
    parent = (work / "parent").read_bytes()
    report = work / "report"
    assert report.read_text() == "abcdb"
    report.write_text("untouched")
    for key in "abcd":
        (work / key).unlink()

    request, timeout, again = json.loads((PAGES / "timeout.json").read_text())
    fork = ("exec", "branch", "Run.pr", "parent", "--at", "5", "--reply")
    for script, flags, reason in (
        ([request, timeout], [], "unmatched request 6 (FileSystem.read_file) at Run.pr:"),
        ([request, timeout, 0], [], "incompatible reply"),
        ([[request[0], ["a"]], timeout], [], "selected request does not match"),
        ([request, timeout, again, again], [], "unused or mismatched"),
        ([request, timeout], ["--allow", request[0]], "offline only"),
    ):
        run(*fork, json.dumps(script), *flags, "-o", "bad", error=reason)
        assert not (work / "bad").exists()

    assert run("run", "Model.pr") == '("abcdb", ["abcdb"])\n("failed", [])\n'
    for trace, retry, output, writes in (("ok", "b", "abcdb", 1), ("failed", again, "failed", 0)):
        diff = run(*fork, json.dumps([request, timeout, retry]), "-o", trace)
        assert "first difference at event 5" in diff and "live reads: 0" in diff, diff
        if writes:
            assert "file effects: identical" in diff and "output: identical" in diff, diff
        assert run("exec", "replay", "Run.pr", trace) == output + "\n"
        test = run("exec", "test", "Run.pr", trace)
        assert f"writes={writes}" in test, test

    bug = work / "bug"
    shutil.copytree(PAGES, bug)
    program = bug / "Pages.pr"
    source = program.read_text()
    arm = 'Timeout => "failed"'
    assert source.count(arm) == 1
    program.write_text(source.replace(arm, 'Timeout =>\n          save(report)\n          "failed"'))
    assert "reproduced [(5, false), (5, true)]" in run("run", "bug/Model.pr")
    check = ("exec", "compare", "Run.pr", "failed")
    run(*check, "bug/Run.pr", error="unmatched request 7 (FileSystem.append_file) at bug/Run.pr:")
    run(*check, "Run.pr")
    assert report.read_text() == "untouched" and (work / "parent").read_bytes() == parent


def exploration(run, work):
    source = work / "Partial.pr"
    shutil.copy(PAGES.parent / source.name, source)
    for key in "abcd":
        (work / key).write_text(key)
    report = work / "report"
    report.write_text("")
    assert run("run", source.name, "--record", "success") == "abcdb\n"
    run("exec", "export", source.name, "success", "-o", "success.prt")
    original = (work / "success").read_bytes()
    for key in "abcd":
        (work / key).unlink()

    def search(parent, budget, out):
        return run("explore", source.name, parent, "--budget", str(budget),
                   "--forbid-writes", "-o", out)

    assert "tried 4" in search("success", 4, "small")
    assert not (work / "small").exists()
    first = search("success", 20, "found")
    assert 'event 5 FileSystem.read_file = "timeout" at Partial.pr:8:' in first, first
    assert 'violation: FileSystem.append_file at Partial.pr:11:' in first, first
    assert "suffix answers: 1 -> 0" in first and "failures 1, distinct 1" in first, first
    assert first == search("success.prt", 20, "again").replace("again/", "found/")
    case, = (work / "found").glob("*.case")
    for artifact in (case, work / "found/1.prt"):
        assert artifact.read_bytes() == (work / "again" / artifact.name).read_bytes()
        assert not artifact.stat().st_mode & 0o077
    assert '5  read_file "timeout"' in run("exec", "open", "found/1.prt")
    run("explore", source.name, case, "--check", error="violation: FileSystem.append_file")
    bug = '          let _partial = append_file("report", text)\n'
    text = source.read_text()
    assert text.count(bug) == 1
    source.write_text(text.replace(bug, ""))
    assert "offline property passed" in run("explore", source.name, case, "--check")
    assert (work / "success").read_bytes() == original and report.read_text() == "abcdb"
    case.write_bytes(case.read_bytes() + b" ")
    run("explore", source.name, case, "--check", error="digest mismatch")

    # Missing retry inputs are never a successful or a failing test.
    result = run("explore", "Run.pr", "parent", "--budget", "5")
    assert "inconclusive 5" in result and "failures 0" in result, result


def paired_trials(run, work):
    source = "TimedPartial.pr"
    shutil.copy(PAGES.parent / source, work)
    for name, text in (("mode", "ok"), ("page", "full"), ("report", "")):
        (work / name).write_text(text)
    assert run("run", source, "--record", "timed") == "full\n"
    run("exec", "export", source, "timed", "-o", "timed.prt")
    for name in ("mode", "page"):
        (work / name).unlink()
    (work / "unscripted").write_text("must never be read")
    found = run("explore", source, "timed", "--forbid-writes", "-o", "timed-bug")
    assert "failures 1" in found and "inconclusive 1" in found, found
    pair = ("explore", source, "timed-bug/1.prt", "--causes", "timed.prt")
    run(*pair, error="no reproduced failure")
    first = run(*pair, "--forbid-writes", "--seed", "7", "--budget", "6", "-o", "pairs")
    assert first.index("event 3 FileSystem.read_file") < first.index("event 2 Clock.wall_now")
    assert "recurrence 1/1 -> 0/1" in first and "recurrence 3/3 -> 3/3" in first, first
    assert "other failures 1" not in first, first
    assert "inconclusive, reduction bounds 0/2..2/2" in first, first
    assert "unmatched 1, execution budget exhausted 1" in first, first
    assert "inconclusive: no unique reduction" in first, first
    settings = json.loads((work / "pairs/settings.json").read_text())
    assert settings == {"seed": 7, "budget": 6, "forbid_writes": True}
    repeated = run(*pair, "--forbid-writes", "--seed", str(settings["seed"]),
                   "--budget", str(settings["budget"]), "-o", "again-pairs")
    assert first == repeated.replace("again-pairs/", "pairs/")
    for name in ("control.prt", "alternative.prt", "settings.json"):
        path = work / "pairs" / name
        assert path.read_bytes() == (work / "again-pairs" / name).read_bytes()
        assert not path.stat().st_mode & 0o077
    assert "redacted" in run("exec", "open", "pairs/control.prt")
    assert (work / "pairs/alternative.prt").read_bytes() == (work / "timed.prt").read_bytes()
    short = run(*pair, "--forbid-writes", "--budget", "1", "-o", "one-pair")
    assert "untried 3" in short and "untried 2" in short, short
    assert (work / "report").read_text() == "full"


def terminal_failures(run, work):
    shutil.copy(PAGES.parent / "JournalReply.pr", work)
    (work / "reply").write_text("OK")
    assert run("run", "JournalReply.pr", "--record", "healthy") == "saved\n"
    (work / "reply").unlink()
    (work / "marker").write_text("unchanged")
    search = ("explore", "JournalReply.pr", "healthy")
    denied = run(*search, "--fault", "busy", "-o", "busy")
    assert "violation: exit 5" in denied and "violation: exit 2" in denied, denied
    assert "distinct 2" in denied and "Permission denied" in denied, denied
    assert "exit 5" in run("exec", "open", "busy/1.prt")
    trap = run(*search, "--budget", "1", "-o", "trap")
    assert "violation: trap at JournalReply.pr:" in trap, trap
    assert "redacted" in run("exec", "open", "trap/1.prt")
    assert (work / "marker").read_text() == "unchanged"


def exercise(prism, work):
    def run(*args, stdin="", error=None):
        result = subprocess.run([prism, *args], cwd=work, input=stdin, text=True,
                                capture_output=True, timeout=90)
        if error is None:
            result.check_returncode()
        else:
            assert result.returncode == 1 and error in result.stderr, result
        return result.stdout

    obj = work / "adapter.o"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-I", COMPILER / "src/Runtime",
                    "-c", SQLITE / "c/sqlite.c", "-o", obj], check=True)
    row_change(run, work, obj)
    research_agent(prism, run, work, SQLITE, obj)
    pages(run, work)
    exploration(run, work)
    terminal_failures(run, work)
    paired_trials(run, work)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("counterfactual checks require assertions")
    with TemporaryDirectory() as directory:
        exercise(Path(sys.argv[1]).resolve(), Path(directory))
    print("offline row history, research agent, retries and reduction passed")
