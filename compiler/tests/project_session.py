"""Black-box draft sessions. Only the CLI may change the checkout after snapshot."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import os
from pathlib import Path
import select
import shutil
import signal
import subprocess
import time


class Session:
    def __init__(self, process, directory):
        self.process = process
        self.directory = directory

    def read(self, ok=True):
        pipe = self.process.stdout
        if not select.select([pipe], [], [], 120)[0]:
            raise TimeoutError("session stopped responding")
        reply = json.loads(pipe.readline())
        if ok is not None and reply["ok"] is not ok:
            raise AssertionError(reply)
        return reply

    def send(self, message):
        self.process.stdin.write(json.dumps(message) + "\n")
        self.process.stdin.flush()

    def call(self, op, *, ok=True, **args):
        self.send(dict(op=op, **args))
        return self.read(ok)

    def edit(self, key, source, ok=True):
        item = self.call("inspect", target=key)
        self.send([dict(op="replace", target=item["id"], source=source)])
        result = self.read(ok)
        assert result["provisional"] and "lint" in result, result
        return result

    def crash(self):
        os.killpg(self.process.pid, signal.SIGKILL)
        self.process.wait(timeout=10)

    @property
    def journal(self):
        return (self.directory / "draft.json").read_bytes()


@contextmanager
def session(prism, repo, base, directory, *, shim=None, restored=0):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("GIT_", "PRISM_"))}
    if shim:
        env["PATH"] = str(shim) + os.pathsep + env["PATH"]
    command = [prism, "draft", directory, base]
    with subprocess.Popen(command, cwd=repo, env=env, text=True, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, start_new_session=True) as proc:
        client = Session(proc, directory)
        try:
            opened = client.read()
            assert opened["restored"] == restored
            client.work = Path(opened["work"])
            yield client
        finally:
            if proc.poll() is None:
                try:
                    proc.stdin.close()
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    client.crash()
                    raise


def files(root):
    return {p.name: p.read_bytes() for p in (root / "src").glob("*.pr")}


def git(repo):
    def read(*args):
        return subprocess.check_output(["git", *args], cwd=repo)
    return read("rev-parse", "HEAD"), read("ls-files", "--stage", "-z")


def state(repo, base):
    head = base.parent / "HEAD"
    roots = {p.name for p in base.parent.iterdir() if p.is_dir()}
    return files(repo), git(repo), head.read_bytes() if head.exists() else None, roots


def broken(s):
    result = s.edit("Core.inc", "pub fn inc(x : Int) = (x + 1 + 1, true)", ok=False)
    assert "E1022" in result["output"] and "src/Main.pr:" in result["output"]
    assert str(s.directory) not in result["output"]


def repair(s):
    r = s.edit("main", "fn main() = println(twice(fst(inc(1))))")
    assert r["lint"]["ok"], r


def recovery(prism, repo, base, work):
    initial = state(repo, base)
    directory = work / "resumable"
    with session(prism, repo, base, directory) as s:
        assert s.call("diff")["diff"] == ""
        broken(s)
        patch = s.call("diff")["diff"]
        assert "diff --git a/src/Core.pr b/src/Core.pr" in patch
        assert "+pub fn inc(x : Int) = (x + 1 + 1, true)" in patch
        assert str(directory) not in patch
        log = s.journal
        refusal = s.call("commit", ok=False)
        assert "E1022" in refusal["error"] and str(directory) not in refusal["error"]
        assert state(repo, base) == initial and s.journal == log
        s.crash()
    with session(prism, repo, base, directory, restored=1) as s:
        assert s.journal == log
        assert s.call("diff")["diff"] == patch
        repair(s)
        assert "b/src/Main.pr" in s.call("diff")["diff"]
        s.call("test", args=["src/Tests.pr", "--fail-if-no-tests"])
        out = s.work / "program"
        s.call("build", args=["src/Main.pr", "-o", out.name])
        assert subprocess.check_output([out]) == b"6\n"
        assert state(repo, base) == initial
        leaf = repo / "src/Core.pr"
        before = leaf.read_bytes()
        leaf.write_bytes(before + b"\n-- concurrent change\n")
        dirty = state(repo, base)
        assert "stale" in s.call("commit", ok=False)["error"]
        assert state(repo, base) == dirty
        leaf.write_bytes(before)
        s.call("abort")
    assert state(repo, base) == initial


def concurrent(prism, repo, base, work):
    initial = state(repo, base)
    with session(prism, repo, base, work / "one") as a, session(prism, repo, base, work / "two") as b:
        assert a.work != b.work
        with ThreadPoolExecutor(max_workers=2) as pool:
            left = pool.submit(a.edit, "Core.hidden", "fn hidden(x : Int) = x - x")
            right = pool.submit(b.edit, "Core.inc", "pub fn inc(x : Int) = x + 1 + 1")
            left.result()
            right.result()
        sessions = (a, b)
        drafts = [files(s.work) for s in sessions]
        logs = [s.journal for s in sessions]
        assert drafts[0] != drafts[1] and state(repo, base) == initial
        for s in sessions:
            s.send({"op": "commit"})
        results = [s.read(None) for s in sessions]
        winner, = [i for i, result in enumerate(results) if result["ok"]]
        loser = 1 - winner
        published = state(repo, base)
        assert results[winner]["published"] and published[0] == drafts[winner]
        assert published[1] == initial[1]
        target = Path(results[winner]["candidate"])
        assert published[2] == f"{base.name} {target.name}\n".encode()
        assert published[3] == initial[3] | {target.name}
        assert "stale" in results[loser]["error"], results
        assert files(sessions[loser].work) == drafts[loser]
        assert sessions[loser].journal == logs[loser]


def session_fixture(image, work):
    from project_roundtrip import agent_fixture, driver, snapshot

    modules = {
        "Main.pr": "import Core (inc, twice)\n\nfn main() = println(twice(inc(1)))\n",
        "Core.pr": (
            "-- | Increment a number.\npub fn inc(x : Int) = x + 1\n\n"
            "fn hidden(x : Int) = x + x\n\n"
            "-- | Double a number.\npub fn twice(x : Int) = hidden(x)\n"
        ),
    }
    repo, _ = agent_fixture(work, modules)
    generation = snapshot(driver(image), work / "store", repo, "src/Main.pr")
    return repo, Path(generation["generation"])


def lint_gate(prism, repo, base, work):
    initial = state(repo, base)
    with session(prism, repo, base, work / "denied") as s:
        bad = s.edit("main", "fn main() = println(twice(inc(20)))")
        assert "L0108" in {r["code"] for r in bad["lint"]["findings"]}
        assert "lint" in s.call("commit", ok=False)["error"].lower()
        assert state(repo, base) == initial
        s.call("abort")
    assert state(repo, base) == initial


def interrupt_git(repo, shim, fault):
    """Let the actual Git preflight run. Interrupt only the writing apply."""
    import shlex

    shim.mkdir()
    real = shlex.quote(shutil.which("git"))
    prefix = subprocess.check_output(["git", "rev-parse", "--show-prefix"], cwd=repo, text=True)
    main = shlex.quote(prefix.strip() + "src/Main.pr")
    partial = f'{real} "$@" --include={main} || exit 74' if fault != "before" else ""
    marker = shlex.quote(str(shim / "applied"))
    pause = f'while test -e {marker}; do sleep 0.05; done' if fault == "interrupt" else ""
    wrapper = shim / "git"
    wrapper.write_text(f"""#!/bin/sh
case " $* " in
  *" --check "*) ;;
  *" apply "*)
    {partial}
    echo "$PPID" > {marker}.next
    mv {marker}.next {marker}
    echo 'session projection fault' >&2
    {pause}
    exit 73
    ;;
esac
exec {real} "$@"
""")
    wrapper.chmod(0o755)


def rollback(prism, repo, base, work):
    initial = state(repo, base)
    directory = work / "retry"
    for i, fault in enumerate(("before", "partial", "interrupt")):
        shim = work / fault
        interrupt_git(repo, shim, fault)
        with session(prism, repo, base, directory, shim=shim, restored=2 if i else 0) as s:
            if not i:
                broken(s)
                repair(s)
                expected = files(s.work)
                journal = s.journal
            assert files(s.work) == expected and s.journal == journal
            s.send({"op": "commit"})
            marker = shim / "applied"
            if fault == "interrupt":
                deadline = time.monotonic() + 60
                while not marker.exists() and time.monotonic() < deadline:
                    time.sleep(.02)
                assert marker.exists()
                try:
                    partial = files(repo)
                    assert partial["Main.pr"] == expected["Main.pr"]
                    assert partial["Core.pr"] == initial[0]["Core.pr"]
                    worker = int(marker.read_text())
                    assert worker > 1 and worker != os.getpid()
                    os.kill(worker, signal.SIGKILL)
                    s.crash()
                finally:
                    # Git can be running in a separate process group.
                    marker.unlink(missing_ok=True)
            else:
                failure = s.read(False)
                assert "session projection fault" in failure["error"], failure
                assert marker.exists() and state(repo, base) == initial
            assert s.journal == journal
    with session(prism, repo, base, work / "other") as fresh:
        assert state(repo, base) == initial
        fresh.call("abort")
    with session(prism, repo, base, directory, restored=2) as s:
        assert state(repo, base) == initial and s.journal == journal
        result = s.call("commit")
        assert result["published"] and result["validations"] == 1
        after = state(repo, base)
        target = Path(result["candidate"])
        assert after[0] == expected and after[1] == initial[1]
        assert after[2] == f"{base.name} {target.name}\n".encode()
        assert after[3] == initial[3] | {target.name}


def links(prism, repo, base, work):
    leaf = repo / "src/Core.pr"
    dependency = work / "linked.pr"
    leaf.rename(dependency)
    leaf.symlink_to(dependency)
    original = dependency.read_bytes()
    initial = state(repo, base)
    with session(prism, repo, base, work / "forbidden") as s:
        link = s.work / "src/Core.pr"
        assert link.is_symlink() and link.read_bytes() == original
        assert link.resolve().is_relative_to(s.directory) and not link.samefile(dependency)
        before = s.journal
        key = s.call("inspect", target="Core.hidden")["id"]
        s.send([dict(op="replace", target=key, source="fn hidden(x : Int) = x - x")])
        assert s.read(False)["error"] == "expected a regular draft file: src/Core.pr"
        assert s.journal == before and link.is_symlink() and link.read_bytes() == original
        assert leaf.is_symlink() and dependency.read_bytes() == original
        assert state(repo, base) == initial
        s.call("abort")
    with session(prism, repo, base, work / "readonly") as s:
        s.edit("main", "fn main() = println(twice(inc(0)))")
        assert s.call("commit")["published"]
        assert leaf.is_symlink() and dependency.read_bytes() == original
        assert (s.work / "src/Core.pr").is_symlink()
        assert files(repo) == files(s.work) and git(repo) == initial[1]


def select_imports(prism, repo, base, work):
    initial = state(repo, base)
    with session(prism, repo, base, work / "imports") as s:
        drop = {"op": "unimport", "module": "", "from": "Core", "name": "inc"}
        s.send([dict(drop, name="missing")])
        s.read(False)
        s.send([drop])
        refusal = s.read(False)
        assert refusal.get("provisional"), refusal
        s.call("commit", ok=False)
        assert state(repo, base) == initial
        assert s.edit("main", "fn main() = println(twice(1))")["lint"]["ok"]
        assert (s.work / "src/Main.pr").read_text() == "import Core (twice)\n\nfn main() = println(twice(1))\n"
        s.send([dict(drop, name="twice")])
        s.read(False)
        s.send([
            {"op": "replace", "target": "def Core.twice", "source": "pub fn twice(x : Int) = x + x"},
            {"op": "delete", "target": "def Core.hidden"},
        ])
        s.read()
        assert (s.work / "src/Core.pr").read_text() == (
            "-- | Increment a number.\npub fn inc(x : Int) = x + 1\n\n"
            "-- | Double a number.\npub fn twice(x : Int) = x + x\n"
        ), (s.work / "src/Core.pr").read_text()
        assert s.call("commit")["published"]
        assert files(repo) == files(s.work)


def main():
    import argparse
    from tempfile import TemporaryDirectory

    if not __debug__:
        raise SystemExit("session tests require assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    image = parser.parse_args().image.resolve(strict=True)
    with TemporaryDirectory() as temp:
        work = Path(temp).resolve()
        for case in (recovery, lint_gate, rollback, concurrent, links, select_imports):
            root = work / case.__name__
            repo, base = session_fixture(image, root)
            case(image / "bin/prism", repo, base, root)
            print(f"session {case.__name__} passed", flush=True)
        if (image / "bin/store-host").is_file():
            from project_session_kill import boundaries
            boundaries(image, work)


if __name__ == "__main__":
    main()
