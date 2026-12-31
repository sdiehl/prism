"""Materialize review-only compiler variants. Never modify an installed compiler."""

from pathlib import Path
from time import monotonic
import difflib
import json
import shutil
import subprocess
import sys

from edits import ROOT, digest
import successor

HERE = Path(__file__).resolve().parent
SUBJECT = Path("src/Elaborate/Types.pr")
TAIL = Path("src/Elaborate/Effects.pr")


def candidate(text):
    marker = "-- | The rows a handler clause fixes"
    call = "match occurrences(fst(p), body) of { use :: _ => row_bindings((snd(p), core_type(use))), [] => [] }"
    if text.count(marker) != 1 or text.count(call) != 1:
        raise ValueError("unexpected occurrence lookup")
    first = (HERE / "first.pr.in").read_text() + "\n"
    return text.replace(marker, first + marker).replace(
        call,
        "match first_use(fst(p), body) of { Some(use) => row_bindings((snd(p), core_type(use))), None => [] }",
    )


def diff(base, before, after, path):
    old, new = [
        ((base / g / path).read_text()).splitlines(True) for g in (before, after)
    ]
    patch = base / (after + ".patch")
    patch.write_text(
        "".join(difflib.unified_diff(old, new, "a/" + str(path), "b/" + str(path)))
    )
    return digest(patch)


def build(base, gen, image):
    project = base / gen
    start = monotonic()
    cmd = [
        image / "bin/prism",
        "build",
        "src/Main.pr",
        "-O1",
        "--backend-opt",
        "0",
        "--save-temps",
        "-o",
        project / "front",
    ]
    subprocess.run(cmd, cwd=project, check=True, timeout=600)
    return dict(
        seconds=monotonic() - start,
        binary=digest(project / "front"),
        llvm=digest(project / "front.ll"),
    )


def propose(base):
    out = base / "g2"
    shutil.copytree(base / "compiler", out)
    path = out / SUBJECT
    path.write_text(candidate(path.read_text()))
    driver = base / "installed/bin/prism"
    subprocess.run([driver, "fmt", path], check=True)
    subprocess.run([driver, "lint", path], check=True)
    return {"g1": diff(base, "g0", "g1", TAIL), "g2": diff(base, "g1", "g2", SUBJECT)}


def baseline(text):
    # Restore only the old handler clause, keeping the rest of this release.
    begin = text.index("-- Peel only a tail call")
    end = text.index("-- | A clause can answer", begin)
    if "match tail_operand(k, t) of" not in text[begin:end]:
        raise ValueError("unexpected tail resumption implementation")
    return text[:begin] + (HERE / "clause.pr.in").read_text() + "\n" + text[end:]


def init(base, seed):
    base.mkdir()
    shutil.copytree(seed, base / "seed")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    (base / "revision").write_text(revision + "\n")
    archive = base / "tree.tar"
    subprocess.run(
        ["git", "archive", "-o", archive, revision, "compiler", "runtime", "lib", "packages"],
        cwd=ROOT, check=True,
    )
    subprocess.run(["tar", "-xf", archive], cwd=base, check=True)
    archive.unlink()
    successor.stamp(base / "compiler/src/Stage0.pr", independent=True)
    shutil.copy(HERE / "budget.json", base / "budget.json")
    for gen in ("g0", "g1"):
        tree = base / gen
        shutil.copytree(base / "compiler", tree)
        if gen == "g0":
            path = tree / TAIL
            path.write_text(baseline(path.read_text()))
        result = build(base, gen, base / "seed")
        (base / (gen + ".log")).write_text(f"real {result['seconds']}\n")
        print(gen, result, flush=True)
    installed = base / "installed"
    successor.pinned_resources(installed, base / "compiler")
    shutil.copytree(base / "seed/bin", installed / "bin")
    shutil.copy2(base / "g1/front", installed / "bin/frontend")
    subprocess.run(
        [
            base / "seed/bin/prism",
            "build",
            "src/Compiler.pr",
            "-O1",
            "--backend-opt",
            "0",
            "-o",
            installed / "bin/compiler",
        ],
        cwd=base / "g1",
        check=True,
    )


if __name__ == "__main__":
    folder = Path(sys.argv[1]).resolve()
    if len(sys.argv) == 3:
        init(folder, Path(sys.argv[2]).resolve())
    print(propose(folder))
