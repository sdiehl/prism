"""Review an optimizer replacement using only a private compiler store."""
import argparse
import json
import os
from pathlib import Path
import select
import shutil
import subprocess
from tempfile import TemporaryDirectory

from compiler_graph_edit import MATCH, NAME, RULE
from compiler_incremental import exercise, reuse_stats
from compiler_refactor import MODULE, restore
from project_offline import compare, digest, files, load, object_path
from project_pack import restore as restore_pack, unpack
from project_refactor import generation
from project_roundtrip import COMPILER, driver, snapshot

SUBJECT = "def " + NAME
COMMENT = "  -- Keep both operand evaluations in their original order.\n\n"


def identity(generation_dir):
    _, root, projection = (generation_dir / "index/canonical").read_text().splitlines()
    return dict(generation=generation_dir.name, root=root.split("\t")[1],
                projection=projection.split("\t")[1])


def verify_pin(base, proposal):
    edit = json.loads(proposal.read_text())
    patch = edit["patch"]
    assert edit["subject"] == SUBJECT
    assert patch["base_namespace"]["digest"] == base.name
    index = (base / "index/names").read_text().splitlines()
    key, = [s.split("\t")[2] for s in index if s.startswith("core\t")]
    rows = object_path(base, key).read_text().splitlines()
    address, = [s.split("\t")[1] for s in rows if s.startswith(SUBJECT + "\t")]
    assert patch["target"]["digest"] == address
    return address


def presentation(run, project, base, work):
    # Definition proposals intentionally canonicalize their term. A user's
    # whitespace-only edits travel through the lossless source route instead.
    original = (project / MODULE).read_text()
    assert original.count(MATCH) == 1
    with TemporaryDirectory() as folder:
        tree = Path(folder)
        for side, text in (("a", original), ("b", original.replace(MATCH, COMMENT + MATCH))):
            path = tree / side / MODULE
            path.parent.mkdir(parents=True)
            path.write_text(text)
        diff = subprocess.run(["git", "diff", "--no-index", "--no-prefix", "--no-color",
                               "--no-ext-diff", "--no-textconv", "--", "a", "b"],
                              cwd=tree, capture_output=True)
        assert diff.returncode == 1, diff.stderr
    patch = work / "comment.patch"
    patch.write_bytes(diff.stdout)
    edits = work / "presentation.jsonl"
    edits.write_text(run("patch", "git-import", base, patch, cwd=project))
    cosmetic = generation(run("patch", "stage", base, edits, cwd=project))
    before, after = identity(base), identity(cosmetic)
    assert before["root"] == after["root"] and before["projection"] != after["projection"]
    run("patch", "stage", cosmetic, work / "proposal.jsonl", cwd=project, refused="stale-generation")
    return cosmetic


def review(run, project, base, candidate, work, label):
    # Check the precise source change independently of the compiler's patch renderer.
    original = (project / MODULE).read_text()
    assert original.count(MATCH) == 1
    expected = original.replace(MATCH, COMMENT + MATCH if label == "presentation" else MATCH + RULE)
    patch = work / (label + ".patch")
    patch.write_text(run("patch", "git-diff", base, candidate, cwd=project))
    assert patch.read_text().count("diff --git ") == 1 and MODULE in patch.read_text()
    # The importer receives no candidate objects. A separate cache prevents a
    # prior compilation from serving as the witness for its own correctness.
    with TemporaryDirectory(dir=work) as folder:
        private = Path(folder)
        origin = private / "history" / base.name
        shutil.copytree(base, origin)
        imported = work / (label + "-import.jsonl")
        imported.write_text(run("patch", "git-import", origin, patch, cwd=project))
        result = generation(run("patch", "stage", origin, imported, cwd=project))
        assert identity(result) == identity(candidate)
        tree = private / "tree"
        restore(run, project, result, tree)
        assert (tree / MODULE).read_bytes() == expected.encode()
        unchanged = files(project / "src")
        restored = files(tree / "src")
        changed = MODULE.removeprefix("src/")
        assert unchanged.pop(changed) != restored.pop(changed)
        compare(unchanged, restored, "unchanged module")
        assert not (origin.parent / "HEAD").exists()
    # Discard the reviewer's entire private store, never a shared generation.
    assert not result.exists() and candidate.exists()
    print(f"{label}: independent Git reimport matched {candidate.name}", flush=True)


def interrupted(host, instrumented, base, candidate, rival, point):
    store = base.parent
    head = store / "HEAD"
    original = head.read_bytes()
    with subprocess.Popen([instrumented, "advance", store, base.name, candidate.name],
                          env=dict(os.environ, INTERRUPT_AT=point), stdout=subprocess.PIPE) as writer:
        try:
            assert select.select([writer.stdout], [], [], 10)[0], "writer failed to reach rename"
            assert writer.stdout.readline().decode().strip() == point
            other = subprocess.run([host, "advance", store, base.name, rival.name],
                                   capture_output=True, timeout=10)
            assert other.returncode > 0 and b"store writer lock" in other.stderr, other
        finally:
            writer.kill()
            writer.wait()
    expected = original if point == "before" else f"{base.name} {candidate.name}\n".encode()
    assert head.read_bytes() == expected
    print(f"Interrupted {point} rename: complete head, competing writer refused", flush=True)


def publication(run, image, project, base, candidate, rival, work):
    store = base.parent
    head = store / "HEAD"
    assert not head.exists()
    host = image / "bin/store-host"
    instrumented = work / "interrupt"
    subprocess.run(["clang", "-Wall", "-Wextra", "-Werror",
                    COMPILER / "tests/fixtures/graph/Interrupt.c", "-o", instrumented], check=True)

    def patch(*args, refused=None):
        return run("patch", *args, cwd=project, refused=refused)

    # First use the public CLI to recheck and publish the exact reviewed edit.
    assert generation(patch("publish", base, work / "proposal.jsonl", candidate)) == candidate
    accepted = f"{base.name} {candidate.name}\n"
    assert head.read_text() == accepted
    patch("rollback", candidate, rival, refused="predecessor")
    patch("publish", base, work / "presentation.jsonl", rival, refused="stale project head")
    assert head.read_text() == accepted
    restored = f"{candidate.name} {base.name}\n"
    assert generation(patch("rollback", candidate, base)) == base
    assert head.read_text() == restored
    # Stop immediately on either side of the actual atomic ref rename.
    for point in ("before", "after"):
        interrupted(host, instrumented, base, candidate, rival, point)
    stale = subprocess.run([host, "advance", store, base.name, rival.name], capture_output=True)
    assert stale.returncode > 0 and b"stale project head" in stale.stderr
    assert head.read_text() == accepted
    assert generation(patch("rollback", candidate, base)) == base
    assert head.read_text() == restored
    print("Stale promotion refused, recorded parent restored", flush=True)


def evidence(work, root, image, base, candidate, rival, log):
    report = json.loads((work / "frontend.rebuild.json").read_text())
    assert report["base"] == base.name and generation(report["candidate"]) == candidate
    assert report["source_changes"] == [{"definition": SUBJECT, "reason": "implementation"}]
    assert identity(base)["root"] != identity(candidate)["root"]
    address = verify_pin(base, work / "proposal.jsonl")
    changed, = [row for row in report["invalidated"] if row["definition"] == SUBJECT]
    assert changed["before"] == address
    groups, obj = reuse_stats(log)
    return dict(schema="prism.compiler-review/1", build=root, tools=files(image / "bin"),
                base=identity(base), candidate=identity(candidate), presentation=identity(rival),
                subject=SUBJECT, address=address, invalidated=report["invalidated"],
                groups=groups, reused_object=obj,
                frontend=frontend_digest(work))


def frontend_digest(work):
    clean = digest(work / "clean/frontend")
    assert digest(work / "frontend") == clean
    return clean


def qualify(bundle, root, image, work, out):
    manifest = load(bundle, root)
    packed = work / "packed"
    unpack(bundle / "payload/graph.tar", packed)
    run = driver(image, graph_cache=work / "review-cache")
    project = work / "compiler"
    restore_pack(run, packed, "Main.pr", project)
    untouched = files(project)
    report = snapshot(run, work / "history", project, "src/Main.pr")
    base = Path(report["generation"])
    assert (base / "index/canonical").read_bytes() == (packed / "Main.pr/index/canonical").read_bytes()
    assert report["root"] == manifest["generations"]["Main.pr"]["root"]
    candidate = exercise(image, project, base, work)
    rival = presentation(run, project, base, work)
    review(run, project, base, rival, work, "presentation")
    review(run, project, base, candidate, work, "optimizer")
    result = evidence(work, root, image, base, candidate, rival, (work / "reuse.log").read_text())
    publication(run, image, project, base, candidate, rival, work)
    compare(untouched, files(project), "untouched working source")
    save(work, result, out)


def save(work, result, out):
    out.mkdir(parents=True)
    artifacts = ("optimizer.patch", "presentation.patch", "proposal.jsonl", "presentation.jsonl",
                 "frontend.rebuild.json", "reuse.log")
    for name in artifacts:
        shutil.copyfile(work / name, out / name)
    result["artifacts"] = files(out)
    (out / "review.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The review gate requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("root")
    parser.add_argument("image", type=Path)
    parser.add_argument("output", type=Path)
    options = parser.parse_args()
    if options.output.exists():
        parser.error("choose a new review directory")
    with TemporaryDirectory() as tmp:
        qualify(options.bundle.resolve(), options.root, options.image.resolve(),
                Path(tmp).resolve(), options.output)
