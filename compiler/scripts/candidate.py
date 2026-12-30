"""Evaluate one compiler commit in an exported tree and record the verdict.

The checks run on a copy of the commit, never on the working tree, with the
trusted compiler and a private home directory. One receipt per commit and
profile records every input and result. A pointer to the last passing commit
moves only forward along history.
"""
import argparse
from dataclasses import dataclass
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = "prism.candidate/1"
DEADLINE_SECONDS = 3600
POLL_SECONDS = 0.2
TAIL_LINES = 20
SHORT = 12
RECENT = 10
# The host is shared with other builds.
CARGO_JOBS = 4
FAILED, BUSY = 1, 3
IMAGE = "target/standalone"
# Every other PRISM_ variable is a compiler knob and would change the result.
KEPT = ("PRISM_CC",)
TOOLCHAINS = (("CARGO_HOME", ".cargo"), ("RUSTUP_HOME", ".rustup"))


@dataclass(frozen=True)
class Check:
    name: str
    argv: tuple
    needs: tuple = ()


def just(*recipe):
    return ("just", *recipe)


def installed(script):
    return ("python3", f"tests/{script}.py", IMAGE)


QUICK = (
    Check("units", ("python3", "-m", "unittest", "discover", "-s", "tests", "-p", "test_*.py")),
    Check("fmt", just("fmt-check")),
    Check("lint", just("lint")),
    Check("dupes", just("dupes")),
)
STABLE = QUICK + (
    Check("build", just("build")),
    Check("test", just("test"), ("build",)),
    Check("rejection", just("rejection"), ("build",)),
    Check("schemes", just("schemes"), ("build",)),
    Check("diagnostic-audit", just("diagnostic-audit"), ("schemes",)),
)
NATIVE = STABLE + (
    Check("standalone", just("standalone")),
    Check("relocate", installed("standalone"), ("standalone",)),
    Check("optimizer", just("optimizer-lab", "target/optimizer-lab"), ("standalone",)),
    Check("incremental", installed("incremental"), ("standalone",)),
    Check("invalidation", installed("invalidation"), ("standalone",)),
    Check("diagnostics", installed("diagnostics"), ("standalone",)),
    Check("explanations", installed("explanations"), ("standalone",)),
    Check("store", installed("store"), ("standalone",)),
    Check("replay", just("replay"), ("standalone",)),
    Check("sweep", just("sweep"), ("standalone",)),
)
PROFILES = {"quick": QUICK, "stable": STABLE, "native": NATIVE}


def git(repo, *args, check=True):
    done = subprocess.run(["git", "-C", repo, *args], capture_output=True, check=check)
    return done.stdout


def holds(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], capture_output=True).returncode == 0


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def tree_state(repo):
    """Digest every uncommitted byte, or None when the tree matches its HEAD."""
    listed = git(repo, "status", "--porcelain", "-z")
    if not listed:
        return None
    untracked = git(repo, "ls-files", "-o", "--exclude-standard", "-z").split(b"\0")
    extra = b"".join((repo / os.fsdecode(p)).read_bytes() for p in untracked
                     if p and (repo / os.fsdecode(p)).is_file())
    return sha256(listed + git(repo, "diff", "HEAD") + extra)


def first_line(*argv):
    try:
        done = subprocess.run(argv, capture_output=True, text=True)
    except OSError:
        return None
    return (done.stdout or done.stderr).split("\n")[0]


def inputs(repo, compiler, checks):
    """Everything outside the commit that can change a verdict."""
    reference = repo.parent / "prism"
    checkout = None
    if (reference / ".git").exists():
        checkout = git(reference, "rev-parse", "HEAD").decode().strip()
    cc = os.environ.get("PRISM_CC", "clang")
    found = {
        "compiler": {"path": str(compiler), "version": first_line(compiler, "--version"),
                     "sha256": sha256(compiler.read_bytes())},
        "reference": checkout,
        "cc": {"path": shutil.which(cc), "version": first_line(cc, "--version")},
        "checks": [[c.name, list(c.argv)] for c in checks],
    }
    return dict(found, digest=sha256(json.dumps(found, sort_keys=True).encode()))


def export(repo, commit, dest):
    dest.mkdir(parents=True)
    archive = subprocess.Popen(["git", "-C", repo, "archive", commit], stdout=subprocess.PIPE)
    subprocess.run(["tar", "-x", "-C", dest], stdin=archive.stdout, check=True)
    if archive.wait():
        sys.exit(f"Cannot export {commit}")


def export_reference(repo, commit, work, state):
    """Give the checks the reference compiler as committed, with a build cache of their own.

    Edits in progress there and its build directory belong to someone else.
    """
    source = repo.parent / "prism"
    if commit is None:
        if source.is_dir():
            (work / "prism").symlink_to(source, target_is_directory=True)
        return
    export(source, commit, work / "prism")
    cache = state / "cargo"
    cache.mkdir(exist_ok=True)
    (work / "prism/target").symlink_to(cache, target_is_directory=True)


def export_worktree(repo, dest):
    """Copy tracked and unignored files as they are on disk."""
    for name in git(repo, "ls-files", "-co", "--exclude-standard", "-z").split(b"\0"):
        source = repo / os.fsdecode(name)
        if name and (source.is_file() or source.is_symlink()):
            target = dest / os.fsdecode(name)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, target, follow_symlinks=False)
    for name in git(repo, "ls-files", "-d", "-z").split(b"\0"):
        if name:
            (dest / os.fsdecode(name)).unlink(missing_ok=True)


def environment(compiler, home):
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("PRISM_", "XDG_")) or k in KEPT}
    for name, folder in TOOLCHAINS:
        actual = Path(os.environ.get(name, Path.home() / folder))
        if actual.is_dir():
            env[name] = str(actual)
    env.setdefault("CARGO_BUILD_JOBS", str(CARGO_JOBS))
    return dict(env, PRISM=str(compiler), HOME=str(home), NO_COLOR="1")


def stop(pid):
    # Darwin answers EPERM for a group that holds only unreaped processes.
    try:
        os.killpg(pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


def group_memory(group):
    """RSS in bytes for the check and its children in the same process group."""
    listing = subprocess.check_output(["/bin/ps", "-axo", "pgid=,rss="], text=True)
    return sum(int(rss) * 1024 for pgid, rss in (line.split() for line in listing.splitlines())
               if int(pgid) == group)


def execute(check, cwd, env, log, deadline, *, memory_limit=None):
    started = time.monotonic()
    timed_out = False
    group_peak = 0
    with open(log, "wb") as out:
        child = subprocess.Popen(check.argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                 stdout=out, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            while True:
                pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                if pid:
                    break
                if memory_limit is not None:
                    group_peak = max(group_peak, group_memory(child.pid))
                timed_out = time.monotonic() - started > deadline
                if timed_out or memory_limit is not None and group_peak > memory_limit:
                    stop(child.pid)
                    _, status, usage = os.wait4(child.pid, 0)
                    break
                time.sleep(POLL_SECONDS if memory_limit is None else 0.04)
        except BaseException:
            stop(child.pid)
            os.wait4(child.pid, 0)
            child.returncode = -signal.SIGKILL
            raise
    # A check can leave helpers behind in its session.
    stop(child.pid)
    child.returncode = os.waitstatus_to_exitcode(status)
    scale = 1 if sys.platform == "darwin" else 1024
    result = {"name": check.name, "argv": list(check.argv), "exit": child.returncode,
              "status": "pass" if child.returncode == 0 else "fail",
              "seconds": round(time.monotonic() - started, 1),
              "peak_rss": usage.ru_maxrss * scale, "log": str(log)}
    if memory_limit is not None:
        timed_out = timed_out or time.monotonic() - started > deadline
        result.update(seconds=time.monotonic() - started, cpu_seconds=usage.ru_utime + usage.ru_stime,
                      group_peak=max(group_peak, result["peak_rss"]))
        if result["group_peak"] > memory_limit or timed_out:
            result.update(status="fail", limit="time" if timed_out else "memory")
    if timed_out:
        result["timeout"] = deadline
    if result["status"] == "fail":
        text = log.read_text(errors="replace").splitlines()
        result["tail"] = text[-TAIL_LINES:]
    return result


def artifacts(tree):
    built = [tree / "target/prism-in-prism", *sorted((tree / IMAGE / "bin").glob("*"))]
    return {str(p.relative_to(tree)): p.stat().st_size for p in built if p.is_file()}


def read(path):
    return json.loads(path.read_text()) if path.is_file() else None


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    draft = path.with_name(path.name + ".tmp")
    draft.write_text(json.dumps(value, indent=1) + "\n")
    os.replace(draft, path)


def receipt_path(state, key, profile):
    return state / "receipts" / f"{key}.{profile}.json"


def accepted(state, profile):
    pointer = state / "accepted" / profile
    return pointer.read_text().strip() if pointer.is_file() else None


def advance(repo, state, profile, commit):
    """Move the pointer only to a descendant, or past a commit that is gone."""
    before = accepted(state, profile)
    if (before and holds(repo, "cat-file", "-e", before + "^{commit}")
            and not holds(repo, "merge-base", "--is-ancestor", before, commit)):
        return before, before
    pointer = state / "accepted" / profile
    pointer.parent.mkdir(parents=True, exist_ok=True)
    pointer.write_text(commit + "\n")
    return before, commit


def lock(state, label, wait):
    state.mkdir(parents=True, exist_ok=True)
    handle = open(state / "lock", "a+")
    try:
        fcntl.flock(handle, fcntl.LOCK_EX if wait else fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        handle.seek(0)
        print(f"Another evaluation holds the lock: {handle.read().strip()}", file=sys.stderr)
        handle.close()
        return None
    handle.truncate(0)
    handle.write(f"pid {os.getpid()} {label}\n")
    handle.flush()
    return handle


def megabytes(size):
    return f"{size / 2**20:,.0f} MB"


def report(result):
    line = f"{result['status']:5} {result['name']:18}"
    if "seconds" in result:
        line += f"{result['seconds']:8.1f}s {megabytes(result['peak_rss']):>10}"
    print(line, flush=True)
    for text in result.get("tail", ()):
        print("    " + text, file=sys.stderr)


def evaluate(repo, state, compiler, checks, profile="stable", commit="HEAD", worktree=False,
             warm=False, force=False, fail_fast=False, wait=False, deadline=DEADLINE_SECONDS):
    repo, state, compiler = Path(repo).resolve(), Path(state).resolve(), Path(compiler).resolve()
    if not holds(repo, "rev-parse", "--verify", commit + "^{commit}"):
        sys.exit(f"Not a commit: {commit}")
    commit = git(repo, "rev-parse", commit + "^{commit}").decode().strip()
    dirty = tree_state(repo) if worktree else None
    key = commit if not dirty else f"{commit}-{dirty[:SHORT]}"
    held = lock(state, f"{key[:SHORT]} {profile}", wait)
    if held is None:
        return BUSY
    with held:
        found = inputs(repo, compiler, checks)
        path = receipt_path(state, key, profile)
        earlier = read(path)
        if earlier and not force and earlier["inputs"]["digest"] == found["digest"]:
            print(f"{earlier['verdict']}  {key[:SHORT]}  already evaluated  {path}")
            return 0 if earlier["verdict"] == "pass" else FAILED

        # Each evaluation owns the whole work directory.
        work = state / "work"
        if work.is_dir():
            shutil.rmtree(work)
        tree = work / "prism-in-prism"
        export(repo, commit, tree)
        if dirty:
            export_worktree(repo, tree)
        export_reference(repo, found["reference"], work, state)
        home = state / "home" if warm else work / "home"
        home.mkdir(parents=True, exist_ok=True)
        env = environment(compiler, home)
        logs = state / "logs" / f"{key}.{profile}"
        logs.mkdir(parents=True, exist_ok=True)

        started = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        clock = time.monotonic()
        results, failed = [], set()
        for check in checks:
            blocked = [n for n in check.needs if n in failed]
            if blocked or (fail_fast and failed):
                result = {"name": check.name, "argv": list(check.argv), "status": "skip",
                          "blocked_by": blocked or sorted(failed)}
            else:
                result = execute(check, tree, env, logs / f"{check.name}.log", deadline)
            if result["status"] != "pass":
                failed.add(check.name)
            results.append(result)
            report(result)

        verdict = "fail" if failed else "pass"
        before = after = accepted(state, profile)
        if verdict == "pass" and not dirty:
            before, after = advance(repo, state, profile, commit)
        write(path, {
            "schema": SCHEMA, "commit": commit, "uncommitted": dirty, "profile": profile,
            "subject": git(repo, "log", "-1", "--format=%s", commit).decode().strip(),
            "verdict": verdict, "started": started,
            "seconds": round(time.monotonic() - clock, 1), "cold": not warm,
            "host": {"system": platform.system(), "machine": platform.machine(),
                     "cpus": os.cpu_count()},
            "inputs": found, "checks": results, "artifacts": artifacts(tree),
            "accepted": {"before": before, "after": after},
        })
        print(f"{verdict}  {key[:SHORT]}  {profile}  {path}")
        return 0 if verdict == "pass" else FAILED


def status(repo, state):
    repo, state = Path(repo).resolve(), Path(state).resolve()
    print(f"state  {state}")
    for profile in PROFILES:
        base = accepted(state, profile)
        span = (f"{base}~1..HEAD",) if base else (f"-{RECENT}",)
        log = git(repo, "log", "--reverse", "--format=%H %s", *span, check=False).decode()
        if base and not log:
            log = git(repo, "log", "--reverse", "--format=%H %s", "-1", base, "HEAD",
                      check=False).decode()
        if not base and not any(
                receipt_path(state, line.split()[0], profile).is_file()
                for line in log.splitlines()):
            continue
        print(f"{profile}  accepted {base[:SHORT] if base else 'none'}")
        for line in log.splitlines():
            commit, subject = line.split(" ", 1)
            receipt = read(receipt_path(state, commit, profile))
            verdict, cause = "-", ""
            if receipt:
                verdict = receipt["verdict"]
                cause = next((c["name"] for c in receipt["checks"] if c["status"] == "fail"), "")
            print(f"  {commit[:SHORT]}  {verdict:4}  {cause:18}{subject}")


def default_state():
    base = os.environ.get("XDG_STATE_HOME") or Path.home() / ".local/state"
    return os.environ.get("PRISM_CANDIDATE_HOME") or Path(base) / "prism-in-prism/candidate"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--state", default=default_state())
    commands = parser.add_subparsers(dest="command")
    run = commands.add_parser("run", help="evaluate a commit (default)")
    run.add_argument("commit", nargs="?", default="HEAD")
    run.add_argument("--profile", choices=PROFILES, default="stable")
    run.add_argument("--worktree", action="store_true",
                     help="include uncommitted files; never moves the accepted commit")
    run.add_argument("--warm", action="store_true", help="reuse the evaluator's compiler cache")
    run.add_argument("--force", action="store_true", help="repeat an evaluation already recorded")
    run.add_argument("--fail-fast", action="store_true")
    run.add_argument("--wait", action="store_true", help="queue behind a running evaluation")
    commands.add_parser("status", help="list verdicts since the accepted commit")
    args = parser.parse_args()
    if args.command is None:
        args = parser.parse_args([*sys.argv[1:], "run"])
    if args.command == "status":
        return status(ROOT, args.state)
    compiler = os.environ.get("PRISM") or shutil.which("prism") or sys.exit(
        "Set PRISM to the trusted compiler.")
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(128 + signal.SIGTERM))
    return evaluate(ROOT, args.state, compiler, PROFILES[args.profile], args.profile,
                    args.commit, args.worktree, args.warm, args.force, args.fail_fast, args.wait)


if __name__ == "__main__":
    sys.exit(main())
