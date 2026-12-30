"""Compare in-process checks with ordinary incremental and cold reports."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

COMPILER = Path(__file__).resolve().parents[1]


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
    with subprocess.Popen([worker, file, lib, tmp / "cache"], text=True,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          env=dict(os.environ, PRISM_CHECK_LEAKS="1")) as proc:
        def check(label, source, want, rules="current"):
            file.write_text(source)
            proc.stdin.write(rules + "\n")
            proc.stdin.flush()
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError(label, proc.stderr.read())
            decision, baseline, session, incremental, cold = json.loads(line)
            decision = decision.split(" ", 1)[0]
            if decision != want:
                raise ValueError((label, want, line))
            rows.append(dict(edit=label, decision=decision, baseline=baseline,
                             session_ns=session, incremental_ns=incremental, cold_ns=cold))
            print(label, decision, session, incremental, cold, flush=True)

        try:
            check("initial", original, "cold")
            check("repeat", original, "answer")
            check("body", changed, "specialized")
            check("revert", original, "answer")
            check("invalid", original + "\nfn bad() = missing_name\n", "error")
            check("repair", changed, "answer")
            for i in range(5):
                check(f"body-{i}", original.replace(':{s}', f':{{s}}{i}'), "specialized")
            check("evicted", original, "specialized")
            check("import", imported, "imports")
            check("import-body", imported + "\nfn twice(x : Int) = count(x) + count(x)\n", "specialized")
            module.write_text(instance.replace("= x", "= x + 1"))
            check("instance", imported, "dependency")
            module.write_text(instance.split("instance")[0])
            check("lost-instance", imported, "error")
            module.write_text(instance)
            check("restored", imported, "dependency")
            (tmp / "Local.pr").write_text(instance)
            check("shadow", imported, "shadow")
            check("rules", imported, "rules", "revised")
            with (lib / "prelude.pr").open("a") as stream:
                stream.write("\n-- changed\n")
            check("prelude", imported, "prelude", "revised")
        finally:
            if proc.poll() is None:
                proc.stdin.close()
            proc.wait(timeout=30)
        errors = proc.stderr.read()
        if proc.returncode or errors.splitlines() != ["prism: 0 cells leaked"]:
            raise RuntimeError(proc.returncode, errors)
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
