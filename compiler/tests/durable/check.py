"""Kill real compiled guests at each persistence boundary. No hooks in shipped binaries."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import select
import signal
import sqlite3
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
COMPILER = HERE.parents[1]
TIMED = COMPILER.parent / "packages/durable/tests/Workflow.pr"
SQLITE = COMPILER.parent / "packages/sqlite"
sys.path.insert(0, str(COMPILER / "scripts"))
import runtime
import seed

PIN = "0" * 64
KEY = rb"reconciliation required for request ([a-f0-9]{64})"
if not __debug__:
    raise RuntimeError("recovery checks require Python assertions")


def build(prism, work):
    libs = work / "libraries"
    runtime.libraries(libs)
    seed.sources("runtime", work / "headers", release=True)
    cc = [os.environ.get("CC", "cc"), "-O2", "-I", COMPILER / "src/Runtime",
          "-include", HERE / "boundary.h"]
    for entry, name in ((HERE / "Workflow.pr", "guest"), (TIMED, "timers")):
        subprocess.run([prism, "build", entry, "--backend", "native",
                        "--save-temps", "-o", work / "workflow"], check=True)
        subprocess.run([*cc, "-I", work / "headers", "-Dprism_print_float=live_print_float",
                        COMPILER / "src/Runtime/replay.c", HERE / "boundary.c", work / "workflow.o",
                        "-L", libs / "replay", "-lprism_rt", "-lprism_libm", "-lm", "-lpthread",
                        "-o", work / name], check=True)
    subprocess.run([*cc, "-DPRISM_SQL_TEST", "-c", SQLITE / "c/sqlite.c", "-o", work / "adapter.o"], check=True)
    subprocess.run([*cc, "-c", HERE / "boundary.c", "-o", work / "point.o"], check=True)
    subprocess.run([cc[0], "-nostdlib", "-r", work / "adapter.o", work / "point.o", "-o", work / "sql.o"], check=True)
    subprocess.run([prism, "build", SQLITE / "tests/Durable.pr", "--foreign-object", work / "sql.o",
                    "--link-library", "sqlite3", "--backend-opt", "0", "-o", work / "database"], check=True)


def run(command, directory, status=0, **opts):
    result = subprocess.run(command, cwd=directory, capture_output=True, timeout=120 if command[0].name == "prism" else 15,
                            env=dict(os.environ, **opts))
    assert result.returncode == status, (directory, command, opts, status, result)
    return result


def fresh(work, name):
    d = work / str(name)
    d.mkdir()
    (d / "input").write_bytes(b"input")
    return d


def state(directory):
    return {p.name: p.read_bytes() for p in directory.iterdir()}


def points(result):
    found = re.findall(rb"@(\d+) ([a-z_-]+) ([a-z-]+)\n", result.stderr)
    assert found and [int(i) for i, _, _ in found] == list(range(1, len(found) + 1))
    return [(i.decode(), op.decode(), stage.decode()) for i, op, stage in found]


def reconcile(cmd, directory):
    before = state(directory)
    result = run(cmd, directory, 125)
    assert not result.stdout and state(directory) == before
    match = re.search(KEY, result.stderr)
    assert match, result.stderr
    return match[1]


def journal(work):
    cmd = [work / "guest", "durable", "log", PIN]
    baseline = fresh(work, "baseline")
    boundaries = points(run(cmd, baseline, LIST_POINTS="1"))
    expected = state(baseline)
    assert expected["out"] == b"inputinput" and expected["copy"] == b"input"
    assert "input" not in expected
    writing = pending = False
    keys = set()
    uncertain = 0
    for step, op, stage in boundaries:
        # A killed process leaves a complete frame visible at before-sync.
        # A torn receipt still leaves its preceding intent in force.
        if stage == "before-intent":
            writing = True
        if stage == "before-sync" and (pending or writing):
            pending = not pending
            writing = False
        d = fresh(work, step)
        killed = run(cmd, d, -signal.SIGKILL, KILL_AT=step)
        if pending:
            key = reconcile(cmd, d)
            assert key == reconcile(cmd, d)
            if op == "append_file":
                keys.add(key)
            uncertain += 1
        else:
            resumed = run(cmd, d)
            assert state(d) == expected, (step, op, stage)
            assert killed.stdout + resumed.stdout == b"done\n0.125\n", step
            assert killed.stderr + resumed.stderr == b"complete\n", step
    assert len(keys) == 2 and not pending
    print(f"{len(boundaries)} native cuts, {uncertain} uncertain writes refused", flush=True)

    # Swap in a valid frame from the same event on a run with other input.
    # Both checksums pass. The request must still match the saved intent.
    d = fresh(work, "changed")
    (d / "input").write_bytes(b"other")
    run(cmd, d)
    changed = (d / "log").read_bytes()
    data = expected["log"]
    start = len(b"prism.durable/1\n") + 64
    while data[start + 16] != 254:
        start += 80 + int.from_bytes(data[start:start+8], "little")
    start += 80 + int.from_bytes(data[start:start+8], "little")
    end = start + 80 + int.from_bytes(data[start:start+8], "little")
    (d / "log").write_bytes(data[:start] + changed[start:end] + data[end:])
    before = state(d)
    assert b"does not match intent" in run(cmd, d, 125).stderr
    assert state(d) == before

    d = fresh(work, "full-before")
    pre = next(i for i, op, s in boundaries if op == "append_file" and s == "before-intent")
    assert b"log write failed" in run(cmd, d, 125, FULL_AT=pre).stderr
    assert not (d / "out").exists()
    run(cmd, d)
    assert state(d) == expected
    d = fresh(work, "full")
    first = next(i for i, op, s in boundaries if op == "append_file" and s == "after-write")
    assert b"log write failed" in run(cmd, d, 125, FULL_AT=first).stderr
    assert (d / "out").read_bytes() == b"input"
    reconcile(cmd, d)
    d = fresh(work, "lock")
    with subprocess.Popen(cmd, cwd=d, env=dict(os.environ, STOP_AT="2"),
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as holder:
        try:
            assert select.select([holder.stderr], [], [], 10)[0]
            assert holder.stderr.readline() == b"locked\n"
            assert b"unlocked durable log" in run(cmd, d, 125).stderr
        finally:
            holder.kill()
            holder.wait(timeout=10)
    run(cmd, d)
    assert state(d) == expected


def observations(path):
    raw = path.read_bytes()
    pos = len(b"prism.durable/1\n") + 64
    while pos < len(raw):
        n = int.from_bytes(raw[pos:pos+8], "little")
        data = raw[pos+16:pos+16+n]
        yield data[0], data
        pos += n + 80
    assert pos == len(raw)


def timed_routes(prism, work):
    directory = fresh(work, "timed-routes")
    trace = directory / "run.trace"
    record = [prism, "run", TIMED, "--record", trace]
    assert run(record, directory).stdout == b"4\n"
    order = directory / "order"
    assert order.read_bytes() == b"0abc1"
    replay = [prism, "exec", "replay", TIMED, trace, "--general", "--backend", "native", "-O2"]
    assert run(replay, directory).stdout == b"4\n"
    assert b"offline replay passed" in run([prism, "exec", "test", TIMED, trace], directory).stdout
    run([prism, "exec", "export", TIMED, trace, "-o", "run.prt"], directory)
    opened = run([prism, "exec", "open", "run.prt"], directory)
    assert opened.stdout.count(b"wait-until") == 4 and order.read_bytes() == b"0abc1"
    print("timed LLVM, general native, Core and portable replay passed")


def timers(work):
    cmd = [work / "timers", "durable", "log", PIN]
    baseline = fresh(work, "timed")
    events = points(run(cmd, baseline, LIST_POINTS="1"))
    cuts = [(i, step) for i, op, step in events if op == "wait-until"]
    assert len([1 for _, step in cuts if step == "before-wait"]) == 4
    for i, step in cuts:
        d = fresh(work, "timer-" + i)
        run(cmd, d, -signal.SIGKILL, KILL_AT=i)
        # Let the pending retry expire during downtime.
        if step == "before-wait":
            time.sleep(.05)
        resumed = run(cmd, d, LIST_POINTS="1")
        assert resumed.stdout == b"4\n" and (d / "order").read_bytes() == b"0abc1"
        rows = list(observations(d / "log"))
        clocks = [int.from_bytes(data[-8:], "little") for tag, data in rows if tag == 19]
        wakes = [data for tag, data in rows if tag == 25]
        deadlines = [int.from_bytes(data[9:17], "little") for data in wakes]
        start, retry = clocks
        assert deadlines == [start - 1, start, start, retry + 30_000_000], (i, deadlines)
        assert all(int.from_bytes(row[-8:], "little") >= due for row, due in zip(wakes, deadlines))
        assert not run(cmd, d, LIST_POINTS="1").stderr
        assert (d / "order").read_bytes() == b"0abc1"
    print(f"{len(cuts)} timer cuts, ordered ties, pending retry and silent resumption passed")


def upgrade(prism, work):
    directory = fresh(work, "upgrade")
    entry = directory / "Main.pr"
    source = (HERE / "Upgrade.pr").read_text()
    entry.write_text(source)
    parent = directory / "base"
    child = directory / "child"
    cmd = [prism, "run", entry, "--durable"]
    assert run([*cmd, parent], directory).stdout == b"first\n"
    (directory / "input").unlink()
    prefix = parent.read_bytes()
    assert b"def write_once" in prefix and b"def main" in prefix
    entry.write_text(source + '  println("next")\n')
    refused = run([*cmd, parent], directory, 125)
    assert b"--branch-from" in refused.stderr and not refused.stdout
    assert b'"def main"' in refused.stderr and b'"def write_once"' not in refused.stderr
    branch = [*cmd, child, "--branch-from", parent]
    assert run(branch, directory).stdout == b"next\n"
    assert not run([*cmd, child], directory).stdout
    before = state(directory)
    assert not run(branch, directory, 125).stdout
    assert state(directory) == before
    entry.write_text(source.replace('"out"', '"other"'))
    bad = [*cmd, "different", "--branch-from", parent]
    assert b"mismatch" in run(bad, directory, 125).stderr
    assert not (directory / "different").exists() and not (directory / "other").exists()
    assert parent.read_bytes() == prefix and (directory / "out").read_bytes() == b"input"
    print("changed definitions, verified branch, divergent requests and repeated resume passed")


def database(work):
    def call(db, step="0", action="ok", workflow="run"):
        return [work / "database", work / db, workflow, step, action]

    boundaries = points(run(call("base.db"), work, LIST_POINTS="1"))
    assert [s for _, _, s in boundaries] == [
        "before-batch", "before-receipt", "after-receipt", "before-commit", "after-commit"]
    for i, _, stage in boundaries:
        db = f"cut{i}.db"
        run(call(db), work, -signal.SIGKILL, KILL_AT=i)
        with sqlite3.connect(work / db) as conn:
            tables = conn.execute("SELECT count(*) FROM sqlite_master WHERE type='table'").fetchone()[0]
            assert tables == (2 if stage == "after-commit" else 0)
        assert run(call(db), work).stdout == b"1\n"
        assert run(call(db, "1"), work).stdout == b"2\n"
        assert run(call(db), work).stdout == b"1\n"
        assert run(call(db, action="conflict"), work).stdout == b"conflict\n"
        assert run(call(db, "2", "fail"), work).stdout == b"sqlite 1\n"
        assert run(call(db, "2", "tamper"), work).stdout == b"sqlite 23\n"
        assert run(call(db, workflow="next"), work).stdout == b"3\n"
        with sqlite3.connect(work / db) as conn:
            assert conn.execute("SELECT * FROM counter").fetchall() == [(3,)]
            assert conn.execute("SELECT count(*) FROM prism_receipts_v1").fetchone() == (3,)
    for bad in (call("bad.db", "-1"), call("bad.db", workflow="")):
        assert run(bad, work).stdout == b"invalid\n"
        assert not (work / "bad.db").exists()
    cmd = call("overlap.db")
    with subprocess.Popen(cmd, cwd=work, env=dict(os.environ, STOP_AT="3"),
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as holder:
        try:
            assert select.select([holder.stderr], [], [], 10)[0]
            assert holder.stderr.readline() == b"locked\n"
            assert run(cmd, work).stdout == b"sqlite 5\n"
        finally:
            holder.send_signal(signal.SIGCONT)
        assert holder.communicate(timeout=10)[0] == b"1\n"
    assert run(cmd, work).stdout == b"1\n"
    assert run(call("overlap.db", "1"), work).stdout == b"2\n"
    print(f"{len(boundaries)} SQLite cuts, cached results, conflicts and rollback passed")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        build(Path(sys.argv[1]).resolve(), root)
        upgrade(Path(sys.argv[1]).resolve(), root)
        database(root)
        journal(root)
        timers(root)
        timed_routes(Path(sys.argv[1]).resolve(), root)
