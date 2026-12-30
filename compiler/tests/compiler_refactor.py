"""Rebuild the frontend after a graph-native refactor of Optimize.Simplify."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile

from project_roundtrip import COMPILER, driver, snapshot, record
from project_refactor import bindings, generation

RENAMES = {
    "literal": "folded_literal",
    "string_builtin": "fold_string_builtin",
    "select_leaf": "select_case_leaf",
    "fuse_arms": "merge_case_arms",
    "join_cases": "merge_cases",
    "identity": "integer_identity",
    "redex": "contract_once",
}
MODULE = "src/Optimize/Simplify.pr"


def reference(source):
    for old, new in RENAMES.items():
        source, count = re.subn(r"\b" + old + r"(?=\()", new, source)
        assert count
    return source.replace("rw_apply(redex,", "rw_apply(contract_once,")


def restore(run, project, revision, dest):
    dest.mkdir()
    (dest / "vendor").symlink_to(project / "vendor")
    for path in record(revision, "names", "external"):
        (dest / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(project / path, dest / path)
    run("store", "checkout", revision, dest, cwd=dest.parent)


def rebuild(run, directory):
    run("build", "src/Main.pr", "--backend", "llvm", "--backend-opt", "0",
        "--opt", "1", "-o", "frontend", cwd=directory)
    return (directory / "frontend").read_bytes()


def exercise(image, project, work):
    run = driver(image)
    base = Path(snapshot(run, work / "store", project, "src/Main.pr")["generation"])
    plan = work / "plan.json"
    plan.write_text(json.dumps([dict(op="rename", target="def Optimize.Simplify." + old,
                                     name=new) for old, new in RENAMES.items()]))
    batch = work / "batch.jsonl"
    batch.write_text(run("patch", "refactor", base, plan, cwd=project))
    candidate = generation(run("patch", "stage", base, batch, cwd=project))
    summary = run("diff", base, candidate, cwd=project).splitlines()[0]
    assert "0 changed, 0 added, 0 removed, 7 moved," in summary, summary
    before = bindings(run, project, base)
    after = bindings(run, project, candidate)
    assert {uid: h for uid, h in before.values()} == {uid: h for uid, h in after.values()}
    control, restored = work / "control", work / "restored"
    restore(run, project, base, control)
    restore(run, project, candidate, restored)
    source = control / MODULE
    source.write_text(reference(source.read_text()))
    for path in record(base, "deps", "file"):
        assert (control / path).read_bytes() == (restored / path).read_bytes(), path
    expected = rebuild(run, control)
    assert rebuild(run, restored) == expected
    rebuilt = work / "image"
    shutil.copytree(image, rebuilt, symlinks=True)
    worker = rebuilt / "bin/frontend"
    worker.unlink()
    shutil.copy2(restored / "frontend", worker)
    assert rebuild(driver(rebuilt), restored) == expected
    print("Reproduced frontend after seven helper renames and a self-build")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("--project", type=Path, default=COMPILER)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exercise(args.image.resolve(), args.project.resolve(), Path(tmp))
