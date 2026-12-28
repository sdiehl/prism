"""Exercise discovery, combined compilation, private names and per-case isolation."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def exercise(driver, root):
    src = root / "src"
    src.mkdir()
    (src / "A.pr").write_text("""-- test fn invisible() = ()
fn helper() = "A"
test fn same() = println(helper())
test fn other() = ()
""")
    (src / "B.pr").write_text("""fn helper() = "B"
test fn same() = println(helper())
""")
    (src / "None.pr").write_text('fn example() = "test fn fake()"\n')
    manifest = root / "selected files"
    manifest.write_text("src/B.pr\nsrc/A.pr\n")
    log = root / "links"
    cc = root / "record-cc"
    cc.write_text("""#!/bin/sh
case " $* " in *" -x ir - "*) echo link >> "$LINK_LOG";; esac
exec "$REAL_CC" "$@"
""")
    cc.chmod(0o755)
    env = dict(PATH=os.environ["PATH"], HOME=str(root), PRISM_CC=str(cc),
               REAL_CC=shutil.which("clang"), LINK_LOG=str(log))

    def run(*args, fail=False):
        p = subprocess.run([driver, "test", "--batch-size", "4", *args],
                           cwd=root, env=env, capture_output=True, text=True, timeout=120)
        assert p.returncode == int(fail), p
        return p

    assert run("--list").stdout.splitlines() == ["A::other", "A::same", "B::same"]
    assert run("--list", "--exact", "src", "A::same").stdout.splitlines() == ["A::same"]
    assert not log.exists()
    result = run("--files-from", manifest, "--show-output")
    assert result.stdout.splitlines() == [
        "ok src/B.pr same", "B", "ok src/A.pr other", "ok src/A.pr same", "A", "3 tests passed"
    ], result
    assert log.read_text().splitlines() == ["link"], result
    assert run("--no-run", "--general").returncode == 0
    assert len(log.read_text().splitlines()) == 2
    assert "exceeded --max-steps" in run("--max-steps", "1", fail=True).stderr
    (src / "A.pr").write_text('test fn stop() = exit(3)\n')
    result = run("--format", "json", "--junit", "report.xml", fail=True)
    assert 'failures="1"' in (root / "report.xml").read_text()
    events = [json.loads(line) for line in result.stdout.splitlines()]
    assert [(e["event"], e["id"]) for e in events if e["event"] in
            ("test_failed", "test_passed")] == [
                ("test_failed", "A::stop"), ("test_passed", "B::same")], events
    manifest.write_text("src/B.pr\nsrc/B.pr\n")
    assert "duplicate" in run("--files-from", manifest, fail=True).stderr
    manifest.write_text("")
    run("--files-from", manifest, "--fail-if-no-tests", fail=True)
    (src / "A.pr").write_text("test fn broken(x) = ()\n")
    result = run(fail=True)
    assert "FAILED src/A.pr" in result.stderr and "ok src/B.pr same" in result.stdout, result
    print("Batched test runner passed")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp))
