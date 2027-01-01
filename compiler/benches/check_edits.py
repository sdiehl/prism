"""Compare offline replay, live sessions, incremental checks and cold reports."""
import argparse
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

COMPILER = Path(__file__).resolve().parents[1]


@contextmanager
def session(worker, *args):
    with subprocess.Popen([worker, *args], text=True, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          env=dict(os.environ, PRISM_CHECK_LEAKS="1")) as proc:
        def exchange(request=None):
            if request is not None:
                proc.stdin.write(request + "\n")
                proc.stdin.flush()
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError(proc.stderr.read())
            return json.loads(line)

        try:
            yield exchange
        finally:
            proc.stdin.close()
            proc.wait(timeout=30)
        errors = proc.stderr.read()
        if proc.returncode or errors.splitlines() != ["prism: 0 cells leaked"]:
            raise RuntimeError(proc.returncode, errors)


def replay(worker, file, lib, rules, batch, prior):
    """One process-local checker per fixed environment. Remove the real
    sources after recording, even when testing a malformed candidate."""
    with session(worker, "freeze", file, lib, rules) as check:
        pin, capture = check()
        if len(pin) != 64 or pin == prior:
            raise ValueError(("unchanged or invalid pin", pin))
        directory = file.parent / "offline"
        directory.mkdir(exist_ok=True)
        hidden = [path for path in (file, lib, file.parent / "Local.pr") if path.exists()]
        for path in hidden:
            path.rename(directory / path.name)
        try:
            frames, setup = check(pin)
            if frames <= 0:
                raise ValueError("empty replay prefix")
            if prior:
                stale, _ = check(json.dumps([prior, batch[0][0]]))
                if not stale.startswith("error:") or stale == batch[0][1]:
                    raise ValueError("accepted an obsolete check pin")
            for source, expected, row in batch:
                got, elapsed = check(json.dumps([pin, source]))
                if got != expected:
                    raise ValueError(("residual disagrees", row["edit"], got, expected))
                row.update(residual_ns=elapsed, prefix_frames=frames)
        finally:
            for path in hidden:
                (directory / path.name).rename(path)
        batch[0][2].update(record_ns=capture, specialize_ns=setup)
        print("prefix", frames, "requests", capture, setup, "ns", flush=True)
        return pin


def exercise(worker, library, tmp):
    file = tmp / "Content.pr"
    lib = tmp / "lib"
    lib.mkdir()
    shutil.copy(library / "prelude.pr", lib)
    (lib / "std").symlink_to((library / "std").resolve())
    (lib / "packages").mkdir()
    module = lib / "packages/Local.pr"
    instance = """pub class Size(a)
  size_of : (a) -> Int

instance sizeInt : Size(Int)
  fn size_of(x) = x
"""
    module.write_text(instance)
    original = (COMPILER / "src/Common/Content.pr").read_text()
    changed = original.replace(':{s}', ':{s}!')
    assert changed != original
    imported = 'import Local (..)\n' + original + '\nfn count(x : Int) = size_of(x)\n'
    rows = []
    batch = []
    pin = None
    current = sha256(worker.read_bytes()).hexdigest()
    revised = current + ":revised"

    def finish(rules=current):
        nonlocal pin
        pin = replay(worker, file, lib, rules, batch, pin)
        batch.clear()

    with session(worker, file, lib, tmp / "cache") as live:
        def check(label, source, want, rules=current):
            file.write_text(source)
            decision, baseline, session_ns, incremental, cold, answer = live(rules)
            decision = decision.split(" ", 1)[0]
            if decision != want:
                raise ValueError((label, want, decision))
            rows.append(dict(edit=label, decision=decision, baseline=baseline,
                             session_ns=session_ns, incremental_ns=incremental, cold_ns=cold))
            batch.append((source, answer, rows[-1]))
            print(label, decision, session_ns, incremental, cold, flush=True)

        check("initial", original, "cold")
        check("repeat", original, "answer")
        check("body", changed, "specialized")
        check("revert", original, "answer")
        check("invalid", original + "\nfn bad() = missing_name\n", "error")
        check("syntax", original + "\nfn broken(\n", "error")
        check("repair", changed, "answer")
        for i in range(5):
            check(f"body-{i}", original.replace(':{s}', f':{{s}}{i}'), "specialized")
        check("evicted", original, "specialized")
        finish()
        check("import", imported, "imports")
        check("import-body", imported + "\nfn twice(x : Int) = count(x) + count(x)\n", "specialized")
        check("class-import", imported.replace("Local (..)", "Local (Size)"), "specialized")
        check("missing-export", imported.replace("Local (..)", "Local (absent)"), "error")
        check("visible-again", imported, "answer")
        finish()
        module.write_text(instance.replace("= x", "= x + 1"))
        check("instance", imported, "dependency")
        finish()
        module.write_text(instance.split("instance")[0])
        check("lost-instance", imported, "error")
        finish()
        module.write_text(instance)
        check("restored", imported, "dependency")
        finish()
        (tmp / "Local.pr").write_text(instance)
        check("shadow", imported, "shadow")
        finish()
        check("rules", imported, "rules", revised)
        finish(revised)
        with (lib / "prelude.pr").open("a") as stream:
            stream.write("\n-- changed\n")
        check("prelude", imported, "prelude", revised)
        finish(revised)
    edits = [row for row in rows if row["decision"] == "specialized"]
    for key in ("residual_ns", "session_ns", "incremental_ns", "cold_ns"):
        print("changed entry median", key, median(row[key] for row in edits))
    # Include recording and validation once per changed environment.
    setup = sum(row.get("record_ns", 0) + row.get("specialize_ns", 0) for row in rows)
    print("whole sequence ns", "replay", setup + sum(row["residual_ns"] for row in rows),
          "session", sum(row["session_ns"] for row in rows),
          "incremental", sum(row["incremental_ns"] for row in rows))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prism", type=Path)
    parser.add_argument("--worker", type=Path)
    parser.add_argument("--library", type=Path, default=COMPILER.parent / "lib")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        work = Path(folder)
        binary = args.worker or work / "check-edits"
        if not args.worker:
            subprocess.run([args.prism.resolve(), "build", "benches/CheckEdits.pr",
                            "--backend-opt", "0", "-o", binary], check=True, cwd=COMPILER,
                           env=dict(os.environ, PRISM_WARN_SHADOWING="0"), timeout=600)
        results = exercise(binary.resolve(), args.library, work)
        if args.report:
            args.report.write_text(json.dumps(results, indent=2) + "\n")
