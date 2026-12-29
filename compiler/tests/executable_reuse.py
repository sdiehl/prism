"""Exercise installed test executable reuse, never reuse a verdict."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def exercise(driver, work):
    src = work / "src"
    src.mkdir()
    leaf = src / "Leaf.pr"
    leaf.write_text("pub fn value() = 42\n")
    (src / "Middle.pr").write_text("import Leaf (value)\npub fn wrapper() = value()\n")
    (src / "A.pr").write_text("""import Middle (wrapper)
test fn observed() =
  println(wrapper())
  if getenv("STOP") == "yes" then exit(1) else ()
""")
    (src / "B.pr").write_text("test fn observed() = println(123)\n")
    cache = work / "cache"
    log = work / "link.log"
    cc = work / "count-links"
    cc.write_text("""#!/bin/sh
case " $* " in *" -x ir - "*) echo link >> "$LINKS";; esac
exec "$REAL_CC" "$@"
""")
    cc.chmod(0o755)
    env = dict(HOME=str(work), PATH=os.environ["PATH"], PRISM_CC=str(cc),
               LINKS=str(log), REAL_CC=shutil.which(os.environ.get("PRISM_CC") or "clang"))

    def links():
        return len(log.read_text().splitlines()) if log.exists() else 0

    def run(*args, hit=False, cold=False, stop=False, fail=False):
        before = links()
        command = [driver, "test", "--show-output", "--reuse-tests", cache, *args]
        if cold:
            command.append("--no-compiler-cache")
        result = subprocess.run(command, cwd=work, env=dict(env, STOP="yes" if stop else "no"),
                                capture_output=True, text=True, timeout=120)
        assert result.returncode == int(stop or fail), result
        assert ("test executable hit " in result.stderr) == hit, result
        assert ("test executable miss " in result.stderr) == (not hit and not cold), result
        assert links() - before == int(not hit), result
        return result.stdout

    a = "src/A.pr"
    original = run(a)
    assert "42\n" in original and run(a, hit=True) == run(a, cold=True) == original
    run(a, hit=True, stop=True)
    (src / "B.pr").write_text("test fn observed() = println(456)\n")
    assert run(a, hit=True) == original
    binary, = cache.glob("*.bin")
    binary.write_bytes(b"invalid")
    assert run(a) == original
    receipt, = cache.glob("*.tests")
    receipt.write_bytes(b"{")
    assert run(a) == original
    leaf.write_text("pub fn value() = 43\n")
    changed = run(a)
    assert "43\n" in changed and run(a, hit=True) == run(a, cold=True) == changed
    run(a, "--max-steps", "1", fail=True)
    run(a, "--max-steps", "1", hit=True, fail=True)
    run(a, "--general")
    run(a, "-O0")
    run(a, "--backend-opt", "1")
    cc.write_text(cc.read_text() + "# new compiler driver\n")
    run(a)
    manifest = work / "files"
    manifest.write_text("src/A.pr\nsrc/B.pr\n")
    batch = ["--batch-size", "2", "--files-from", manifest]
    both = run(*batch)
    assert "43\n" in both and "456\n" in both and run(*batch, hit=True) == both
    manifest.write_text("src/B.pr\nsrc/A.pr\n")
    swapped = run(*batch)
    assert swapped != both and run(*batch, hit=True) == run(*batch, cold=True) == swapped
    leaf.write_text("pub fn value() = 44\n")
    assert "44\n" in run(*batch)
    # A previously absent local path now wins over the standard library.
    (src / "C.pr").write_text("import Data.Graph (graph_from_edges)\ntest fn graph() = let _g = graph_from_edges([(1, 2)]) in ()\n")
    run("src/C.pr")
    run("src/C.pr", hit=True)
    (src / "Data").mkdir()
    local = src / "Data/Graph.pr"
    local.write_text("pub fn graph_from_edges() = false\n")
    for flags in ([], ["--no-compiler-cache"]):
        p = subprocess.run([driver, "test", "src/C.pr", "--reuse-tests", cache, *flags],
                           cwd=work, env=env, text=True, capture_output=True, timeout=120)
        assert p.returncode == 1 and "test executable hit" not in p.stderr, p
        assert "FAILED src/C.pr" in p.stderr, p
    local.unlink()
    run("src/C.pr", hit=True)
    print("Test executable reuse passed")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        exercise(Path(sys.argv[1]).resolve(strict=True), Path(directory))
