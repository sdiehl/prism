"""Opt-in compiler edit rehearsal against a split development image."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from project_roundtrip import COMPILER, driver, snapshot, record


NAME = "Optimize.Simplify.identity"
MATCH = "  match (op, a, b) of\n"
RULE = ("    (IntSub, Var(left, _, []), Var(right, _, [])) if left == right =>\n"
        "      Some({ c | node = Return(IntVal(0)) })\n")


def optimizer_change(run, project, base, work):
    name = NAME
    shown = run("store", "show", base, name, cwd=project)
    original = shown[shown.index("fn identity("):]
    assert original.count(MATCH) == 1
    change = work / "identity.pr"
    change.write_text(original.replace(MATCH, MATCH + RULE))
    edits = work / "proposal.jsonl"
    edits.write_text(run("patch", "propose", base, name, change, cwd=project))
    return name, edits


def exercise(image, project, base, work):
    run = driver(image)
    if base is None:
        base = Path(snapshot(run, work / "store", project, "src/Main.pr")["generation"])
    name, edits = optimizer_change(run, project, base, work)
    report = run("patch", "stage", base, edits, cwd=project)
    candidate = Path(dict(line.split("\t") for line in report.splitlines())["generation"])
    diff = run("patch", "git-diff", base, candidate, cwd=project)
    assert diff.count("diff --git ") == 1 and "src/Optimize/Simplify.pr" in diff
    summary = run("diff", base, candidate, cwd=project)
    assert "1 changed, 0 added, 0 removed, 0 moved," in summary.splitlines()[0], summary
    assert f"  ~ {name} " in summary, summary
    print(summary.splitlines()[0])
    restored = work / "compiler"
    restored.mkdir()
    (restored / "vendor").symlink_to(project / "vendor")
    for path in record(base, "names", "external"):
        (restored / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(project / path, restored / path)
    print(run("store", "checkout", candidate, restored, cwd=work).strip())
    changed = work / "image"
    shutil.copytree(image, changed, symlinks=True)
    worker = changed / "bin/frontend"
    worker.unlink()
    run("build", "src/Main.pr", "--backend", "llvm", "--backend-opt", "0", "--opt", "1",
        "-o", worker, cwd=restored)
    compare(run, changed, work)


def compare(run, changed, work):
    probe = COMPILER / "tests/fixtures/graph/Cancel.pr"
    counts = []
    for compiler, label in ((run, "base"), (driver(changed), "candidate")):
        ir = compiler("dump", "llvm", "--opt", "2", probe, cwd=work)
        # The dump includes the prelude. Count the lost call and check its operands.
        sub = "call i64 @prism_rt_int_sub("
        same = re.escape(sub) + r"i64 (%\w+), i64 \1\)"
        counts.append((ir.count(sub), len(re.findall(same, ir))))
        for backend in ("native", "llvm"):
            binary = work / f"cancel-{label}-{backend}"
            compiler("build", probe, "--backend", backend, "--opt", "2", "-o", binary, cwd=work)
            for n in (-2**61, -1, 0, 1, 2**61):
                result = subprocess.check_output([binary, str(n)], text=True, timeout=10)
                assert result == "0\n1\n", (backend, n, result)
            print(f"{label} passed on {backend}")
    assert counts[0] == (counts[1][0] + 1, counts[1][1] + 1), counts
    print("Removed one subtraction with identical operands")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("--project", type=Path, default=COMPILER)
    parser.add_argument("--base", type=Path, help="existing writable store's Main.pr generation")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exercise(args.image.resolve(), args.project.resolve(),
                 args.base.resolve() if args.base else None, Path(tmp))
