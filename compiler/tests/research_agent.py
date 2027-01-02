"""Exercise the debugger with local pages, a fixed model reply and a linked note sink."""
from pathlib import Path
import select
import shutil
import sqlite3
import subprocess


FIXTURES = Path(__file__).resolve().parent / "fixtures/research"
NOTES = "rain, high"
LOCAL_REPLIES = {"forecast": "rain", "tide": "high", "publish": "yes"}


def record(prism, work, source, trace, database):
    # The linked writer lives outside the replay runtime. The agent prints
    # its request and reads the committed row back over the console.
    with subprocess.Popen([prism, "run", source, "--record", trace], cwd=work,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as agent:
        try:
            expected = (NOTES + "\n").encode()
            request = b""
            while request != expected:
                assert select.select([agent.stdout], [], [], 90)[0], "missing note request"
                chunk = agent.stdout.read1()
                request += chunk
                assert chunk and expected.startswith(request), request
            reply = subprocess.check_output([work / "notes", database, request.decode().rstrip("\n")],
                                            timeout=30)
            output, _ = agent.communicate(reply, timeout=30)
            assert agent.returncode == 0 and output == expected, output
            return request.decode(), output.decode()
        finally:
            if agent.poll() is None:
                agent.kill()


def research_agent(prism, run, work, sqlite, adapter):
    shutil.copytree(sqlite / "src", work / "sink")
    shutil.copy(FIXTURES / "Notes.pr", work / "sink")
    run("build", "sink/Notes.pr", "--foreign-object", adapter, "--link-library", "sqlite3",
        "--backend-opt", "0", "-o", "notes")
    source = "Research.pr"
    shutil.copy(FIXTURES / source, work)
    for name, text in LOCAL_REPLIES.items():
        (work / name).write_text(text)
    database = work / "notes.db"
    trace = "research.trace"
    request, output = record(prism, work, source, trace, database)
    with sqlite3.connect(database) as conn:
        assert conn.execute("SELECT body FROM notes").fetchall() == [(NOTES,)]
    original = (work / trace).read_bytes()
    saved = database.read_bytes()
    report = work / "forecast-report"
    assert report.read_text() == NOTES
    report.write_text("untouched")
    for name in LOCAL_REPLIES:
        (work / name).unlink()
    (work / "notes").unlink()

    assert run("exec", "replay", source, trace) == request + output
    commands = "goto 9\nbreak Research.pr:11\nreverse-continue\nstate\nverify\nquit\n"
    view = run("exec", "debug", source, trace, stdin=commands)
    assert "[6/9] Research.pr:11:" in view and "stack: investigate <- main" in view, view
    assert 'answer : String = "yes"' in view and f'notes : String = "{NOTES}"' in view, view
    child = "withheld.trace"
    diff = run("exec", "branch", source, trace, "--at", "6", "--reply", '"no"', "-o", child)
    assert "first difference at event 6 (reply changed)" in diff and "writes=0" in diff, diff
    assert run("exec", "replay", source, child) == request + "withheld\n"
    run("exec", "test", source, child)
    assert (work / trace).read_bytes() == original
    run("exec", "export", source, trace, "-o", "research.prt")
    run("exec", "export", source, child, "--parent", "research.prt", "-o", "withheld.prt")
    for name in (source, trace, child):
        (work / name).unlink()
    detached = run("exec", "open", "withheld.prt", "--parent", "research.prt")
    assert 'first changed reply at event 6: "yes" -> "no"' in detached, detached
    assert report.read_text() == "untouched" and database.read_bytes() == saved
