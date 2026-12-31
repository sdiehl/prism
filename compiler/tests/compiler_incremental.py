"""Build an optimizer edit through the graph and compare an independent native link."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from compiler_graph_edit import compare, optimizer_change
from compiler_refactor import restore
from project_refactor import generation
from project_roundtrip import COMPILER, driver, snapshot


def verify_report(path, subject):
    report = json.loads(path.read_text())
    affected = {row["definition"]: row for row in report["invalidated"]}
    assert len(affected) == len(report["invalidated"]) > 1
    assert affected[subject]["reason"] == "implementation"
    for key, row in affected.items():
        assert row["before"] != row["after"], row
        seen = set()
        while key != subject:
            assert key not in seen, key
            seen.add(key)
            key = affected[key]["via"]
            assert key in affected, key
    modules = report["checked"]["last_worker"]["modules"]
    decisions = {k: v for module in modules for k, v in module["decisions"].items()}
    hits = [k for k, v in decisions.items() if v.endswith("hit")]
    assert hits and any(k.startswith("Optimize.Simplify.") for k in hits)
    assert "Optimize.Simplify.identity" not in hits
    print(f"{len(affected)} explained definitions, {len(hits)} checked import hits")


def reuse_stats(log):
    stats = re.search(r"function groups (\d+) optimized hits (\d+) ownership hits (\d+)", log)
    assert stats, log[-600:]
    total, optimized, owned = map(int, stats.groups())
    # A single rule should leave most groups reusable. Counting any hit
    # at all let program-wide fresh counters evict nearly the entire cache.
    assert total >= optimized >= owned > total // 2, stats.group()
    obj = re.search(r"native object hit (\S+) \((\d+) functions\)", log)
    assert obj, log[-600:]
    print(stats.group(), obj.group())
    return dict(total=total, optimized=optimized, ownership=owned), dict(key=obj[1], functions=int(obj[2]))


def exercise(image, project, base, work):
    run = driver(image)
    if base is None:
        base = Path(snapshot(run, work / "store", project, "src/Main.pr")["generation"])
    name, edits = optimizer_change(run, project, base, work)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("PRISM_", "GIT_"))}
    env["PRISM_GRAPH_CACHE"] = str(work / "cache")

    def graph(*args):
        result = subprocess.run([image / "bin/prism", "patch", *args], cwd=project, env=env,
                                text=True, capture_output=True, timeout=1800)
        assert result.returncode == 0, result.stderr[-2000:]
        return generation(result.stdout), result.stderr

    seed, _ = graph("prime", base, work / "seed")
    assert seed == base
    candidate, log = graph("build", base, edits, work / "frontend")
    verify_report(work / "frontend.rebuild.json", f"def {name}")
    reuse_stats(log)
    (work / "reuse.log").write_text(log)
    clean = work / "clean"
    restore(run, project, candidate, clean)
    # Preserve the split link shape, but start with no checked, group or object data.
    run("build", "src/Main.pr", "--backend", "native", "--opt", "1",
        "--reuse-objects", work / "empty", "-o", clean / "frontend", cwd=clean)
    assert (clean / "frontend").read_bytes() == (work / "frontend").read_bytes()
    print("Incremental compiler matches clean native build byte for byte")
    changed = work / "changed"
    shutil.copytree(image, changed, symlinks=True)
    worker = changed / "bin/frontend"
    worker.unlink()
    shutil.copy2(work / "frontend", worker)
    compare(run, changed, work)
    return candidate


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("--project", type=Path, default=COMPILER)
    parser.add_argument("--base", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exercise(args.image.resolve(), args.project.resolve(),
                 args.base.resolve() if args.base else None, Path(tmp))
