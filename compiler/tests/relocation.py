"""Exercise just the distributed file, with no installation on PATH."""
import fcntl
import hashlib
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import time
from tempfile import TemporaryDirectory


REPO = Path(__file__).resolve().parents[1]


def check_linkage(binary):
    if sys.platform == "darwin":
        lines = subprocess.check_output(["otool", "-L", binary], text=True).splitlines()
        libraries = [line.strip().split(" (")[0] for line in lines[1:]]
        assert libraries and all(lib.startswith(("/usr/lib/", "/System/Library/")) for lib in libraries), libraries
    elif sys.platform.startswith("linux"):
        dynamic = subprocess.check_output(["readelf", "-d", binary], text=True)
        assert "(RPATH)" not in dynamic and "(RUNPATH)" not in dynamic, dynamic
        for name in re.findall(r"\(NEEDED\).*?\[(.*?)\]", dynamic):
            assert "/" not in name and not name.startswith(("libLLVM", "libprism")), name


def audit_trace(trace, forbidden):
    # Linux strace follows children, including compiler/linker subprocesses.
    # Read line by line so a verbose toolchain cannot swamp the CI log.
    children = set()
    with trace.open(errors="replace") as events:
        for row in events:
            for path in forbidden:
                assert f'"{path}/' not in row and f'"{path}"' not in row, row
            if "connect(" in row or "sendto(" in row or "sendmsg(" in row:
                assert "AF_INET" not in row, row
            child = re.search(r'execve\("([^"]+)"', row)
            if child and " = -1 " not in row:
                children.add(Path(child[1]).name)
    assert "renamed prism" in children and "prism" in children, children
    print("Observed executable names:", ", ".join(sorted(children)))


def isolation(source, root):
    # Keep the build tree, sibling sources and the developer's installed
    # compiler out of the entire process tree, including compiler children.
    forbidden = [REPO, REPO.parent / "prism", source.resolve()]
    for directory in os.get_exec_path():
        installed = Path(directory) / "prism"
        if installed.is_file():
            forbidden.append(installed.resolve())
    if sys.platform == "darwin":
        prefix = ["/usr/bin/sandbox-exec"]
        profile = "(version 1)(allow default)(deny network-outbound)"
        for i, path in enumerate(forbidden):
            prefix.extend(["-D", f"DENY{i}={path}"])
            profile += f'(deny file-read* (subpath (param "DENY{i}")))'
        prefix.extend(["-p", profile])
        probe = subprocess.run([*prefix, "/bin/cat", source.resolve()], cwd=root,
                               stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        assert probe.returncode != 0, "original executable still accessible"
        return prefix, forbidden
    tracer = shutil.which("strace")
    if sys.platform.startswith("linux") and tracer:
        return [tracer, "-f", "-qq", "-s", "4096", "-e", "trace=%file,%process,%network",
                "-A", "-o", str(root / "access.trace")], forbidden
    print("No process trace available. Checking relocation and linkage only.")
    return [], forbidden


def watch_scan_errors(binary, work, env, prefix):
    project = work / "watched"
    project.mkdir()
    source = project / "Main.pr"
    source.write_text("fn main() = ()\n")
    command = [*prefix, binary, "check", "--watch", source]
    log = work / "watch.log"
    with log.open("w") as err:
        child = subprocess.Popen(command, cwd=work, env=env, stderr=err, stdout=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + 30
            while "for changes" not in log.read_text():
                assert child.poll() is None and time.monotonic() < deadline, log.read_text()
                time.sleep(0.05)
            project.rename(work / "removed")
            assert child.wait(timeout=10) > 0
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()
    assert "cannot scan" in log.read_text() and "change detected" not in log.read_text()
    first = subprocess.run(command, cwd=work, env=env, capture_output=True, text=True, timeout=10)
    assert first.returncode > 0 and "cannot scan" in first.stderr and "watched" in first.stderr, first


def exercise(source):
    with TemporaryDirectory(prefix="prism relocation ") as tmp:
        root = Path(tmp).resolve()
        home, scratch, work = (root / n for n in ("home", "tmp", "work"))
        store = home / ".cache/prism/store"
        for path in (home, scratch, work):
            path.mkdir()
        binary = root / "renamed prism"
        shutil.copy2(source, binary)
        check_linkage(binary)
        prefix, forbidden = isolation(source, root)
        link = work / "prism"
        link.symlink_to("../renamed prism")
        tools = root / "native tools"
        tools.mkdir()
        for name in ("clang", "ld", "as", "xcrun", "dsymutil"):
            tool = shutil.which(name, path=os.defpath) or shutil.which(name)
            if tool:
                (tools / name).symlink_to(tool)
        env = dict(PATH=str(tools), HOME=str(home), TMPDIR=str(scratch))

        def run(*args, exe=link, stdin="", fail=False, extra=None):
            p = subprocess.run([*prefix, exe, *args], cwd=work, input=stdin, env=env | (extra or {}),
                               capture_output=True, text=True, timeout=120)
            assert (p.returncode > 0 if fail else p.returncode == 0), (args, p)
            assert not list(scratch.glob("prism.*")), list(scratch.iterdir())
            return p.stdout + p.stderr

        assert run("--version", exe=binary) == run("--version")
        (work / "main.pr").write_text('import Data.List (reverse)\nfn main() = println(show(reverse([1, 2])))\n')
        assert "cold" in run("check", "--stats", "main.pr", exe=binary)
        cache = home / ".cache/prism/embedded"
        image, = cache.iterdir()
        notice = image / "runtime/LICENSE.linenoise"
        assert notice.read_bytes() == (REPO / "vendor/linenoise/LICENSE").read_bytes()
        prelude = image / "lib/prelude.pr"
        stamp = prelude.stat()
        # Simulate a writer killed before atomic publication.
        pending = cache / "pending"
        pending.mkdir()
        (pending / "unfinished").write_text("interrupted")
        assert "hit" in run("check", "--stats", "main.pr")
        assert not pending.exists() and prelude.stat().st_ino == stamp.st_ino
        assert prelude.stat().st_mtime_ns == stamp.st_mtime_ns
        original = prelude.read_bytes()
        prelude.write_bytes(b"!" + original[1:])
        run("check", "main.pr")
        assert prelude.read_bytes() == original
        # Identical bytes behind a symlink must still trigger cache repair.
        copy = home / "copy.pr"
        copy.write_bytes(original)
        prelude.unlink()
        prelude.symlink_to(copy)
        run("check", "main.pr")
        assert not prelude.is_symlink() and prelude.read_bytes() == original
        assert copy.read_bytes() == original
        # Move the same inode with a warm cache. All internal role links
        # must now resolve to the moved executable, including the store host.
        moved = root / "moved again" / "prism"
        moved.parent.mkdir()
        binary.rename(moved)
        binary = moved
        link.unlink()
        link.symlink_to(Path("..") / binary.relative_to(root))
        run("check", "main.pr")
        for role in ("compiler", "frontend", "store-host", "prism"):
            assert (image / "bin" / role).samefile(binary), role
        watch_scan_errors(link, work, env, prefix)
        (work / "src").mkdir()
        # Use the selected bootstrap toolchain for byte-for-byte comparisons.
        # System Apple clang can emit different LC_UUIDs for identical IR.
        cc = os.environ.get("PRISM_CC") or shutil.which("clang") or "clang"
        assert "fixture repeatability passed" in run("bootstrap", "--smoke", extra={"PRISM_CC": cc})
        assert "[2, 1]" in run("run", "main.pr")
        for backend in ("llvm", "native", "native-stack"):
            run("build", "--backend", backend, "main.pr", "-o", backend)
            assert run(exe=work / backend) == "[2, 1]\n"
        (work / "tests.pr").write_text("test fn pass() = ()\n")
        assert "1 tests passed" in run("test", "tests.pr")
        run("docs", "main.pr")
        assert (work / "target/docs/index.md").is_file()
        program = "Some(3)\nit\n:q\n"
        direct = run(exe=binary, stdin=program, extra={"PRISM_CC": "/usr/bin/false"})
        assert "Some(3)" in direct and direct == run("repl", "--no-banner", stdin=program)
        (work / "bad.pr").write_text("fn main() = missing_binding\n")
        assert "missing_binding" in run("check", "bad.pr", fail=True)
        # The explicit worker override must still select the external protocol.
        assert "missing_binding" not in run("check", "bad.pr", fail=True,
                                            extra={"PRISM_FRONTEND": "/usr/bin/false"})
        store.mkdir(parents=True, exist_ok=True)
        (store / "VERSION").write_text("prism-core-hash-v2\nprism-store-v1\n")
        (store / "index").mkdir()
        with (store / "index/lock").open("w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            assert "store writer lock" in run("store", "gc", fail=True)
            run("store", "gc", "--dry-run")
        assert "0 bytes reclaimed" in run("store", "gc")
        run("store", "gc")
        trace = root / "access.trace"
        if trace.exists():
            audit_trace(trace, forbidden)
        digest = hashlib.sha256(binary.read_bytes()).hexdigest()
        print(f"Relocated executable passed ({binary.stat().st_size} bytes, sha256 {digest})")


if __name__ == "__main__":
    exercise(Path(sys.argv[1]))
