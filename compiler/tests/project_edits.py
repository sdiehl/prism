"""Exercise graph edits and Git export in a disposable, nested project."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from project_projection import projection
from project_publication import interrupted, writers
from project_refactor import generation


def transactions(run, snapshot, work, manifest_name, manifest, lock):
    repo = work / "repo"
    project = repo / "sample"
    src = project / "src"
    src.mkdir(parents=True)

    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}

    def git(*args, patch=None):
        return subprocess.run(["git", *args], cwd=repo, env=env, text=True, input=patch,
                              capture_output=True, check=True).stdout

    git("init", "-q")
    git("config", "user.name", "Project Test")
    git("config", "user.email", "project@example.invalid")
    git("config", "core.hooksPath", "/dev/null")
    git("config", "commit.gpgsign", "false")
    (project / manifest_name).write_text(manifest)
    (project / "prism.lock").write_text(lock)
    logo = src / "logo.png"
    png = b"\x89PNG\r\n\x1a\n\x00\xff"
    logo.write_bytes(png)
    leaf = src / "Leaf.pr"
    leaf.write_text("-- Keep this comment.\npub fn inc(x : Int) = x + 1\n")
    main = src / "Main.pr"
    main.write_text("import Leaf (inc)\n\nfn twice(x : Int) = inc(x) + 1\n\n"
                    "fn main() = println(twice(1))\n")
    git("add", "sample")
    git("commit", "-qm", "Original")
    head = git("rev-parse", "HEAD")
    store = work / "history"
    original_report = snapshot(run, store, project, "src/Main.pr")
    base = Path(original_report["generation"])

    def patch(verb, *args, refused=None):
        return run("patch", verb, base, *args, cwd=project, refused=refused)

    def propose(key, declaration):
        replacement = work / "change.pr"
        replacement.write_text(declaration + "\n")
        return patch("propose", key, replacement).strip() + "\n"

    def stage():
        return generation(patch("stage", edits))

    edits = work / "changes.jsonl"
    wrong = propose("Leaf.inc", "fn different(x : Int) = x + 1")
    edits.write_text(wrong)
    patch("stage", edits, refused="owned declaration")
    first = propose("Leaf.inc", "fn inc(x : Int) = x > 0")
    second = propose("twice", "fn twice(x : Int) = if inc(x) then 41 else 0")
    edits.write_text(first.replace("Leaf.inc", "Leaf.other"))
    patch("stage", edits, refused="")
    edits.write_text(first + first)
    patch("stage", edits, refused="duplicate graph edit")
    edits.write_text(first)
    before = set(store.iterdir())
    patch("stage", edits, refused="error")
    assert set(store.iterdir()) == before
    edits.write_text(second)
    patch("stage", edits, refused="error")
    assert set(store.iterdir()) == before
    edits.write_text(first + second)
    saved = main.read_text()
    main.write_text(saved + "-- formatting only\n")
    cosmetic = snapshot(run, store, project, "src/Main.pr")
    assert cosmetic["root"] == original_report["root"]
    run("patch", "stage", cosmetic["generation"], edits, cwd=project, refused="stale-generation")
    main.write_text(saved)
    logo.write_bytes(png[:-1])
    patch("stage", edits, refused="logo.png differs")
    logo.write_bytes(png)
    candidate = stage()
    # Publication must check source bytes even for definition proposals,
    # which have no Git preimage to check. Include untouched carried files.
    for path in (leaf, main, project / "prism.lock", project / manifest_name):
        original = path.read_bytes()
        path.write_bytes(original + b"\n")
        patch("publish", edits, candidate, refused="working source conflict")
        assert not (store / "HEAD").exists()
        path.write_bytes(original)
    out = work / "restored"
    (out / "src").mkdir(parents=True)
    (out / "src/logo.png").write_bytes(png)
    run("store", "checkout", candidate, out, cwd=work)
    assert (out / manifest_name).read_text() == manifest
    assert (out / "prism.lock").read_text() == lock
    assert run("run", ".", cwd=out).strip() == "41"
    incremental = work / "incremental"
    assert generation(patch("prime", work / "seed")) == base
    assert generation(patch("build", edits, incremental)) == candidate
    clean = out / "incremental"
    run("build", "src/Main.pr", "--backend", "native", "--opt", "1",
        "--reuse-objects", work / "cold", "-o", clean, cwd=out)
    assert clean.read_bytes() == incremental.read_bytes()
    assert subprocess.check_output([incremental], text=True) == "41\n"
    assert not (store / "HEAD").exists()
    assert (out / "src/Leaf.pr").read_text().startswith("-- Keep this comment.\npub fn inc")
    run("patch", "stage", candidate, edits, cwd=project, refused="stale-generation")
    # An ordinary diff from a nested, dirty checkout must reproduce exactly
    # the same generation as the coordinated definition transaction.
    delta = work / "changes.patch"
    old_leaf = leaf.read_text()
    leaf.write_bytes((out / "src/Leaf.pr").read_bytes())
    main.write_bytes((out / "src/Main.pr").read_bytes())
    ordinary = git("diff", "HEAD")
    delta.write_text(ordinary)
    status = git("status", "--porcelain")
    imported = patch("git-import", delta)
    assert len(imported.splitlines()) == 1
    assert git("status", "--porcelain") == status and git("diff", "HEAD") == ordinary
    edits.write_text(imported)
    assert stage() == candidate
    run("patch", "stage", cosmetic["generation"], edits, cwd=project, refused="stale-generation")
    edits.write_text(imported + first)
    patch("stage", edits, refused="overlapping")
    edits.write_text(imported)
    main.write_text(saved + "-- concurrent edit\n")
    patch("git-import", delta, refused="working source conflict")
    patch("publish", edits, candidate, refused="working source conflict")
    assert not (store / "HEAD").exists()
    main.write_text(saved)
    leaf.write_text(old_leaf)
    # Even a clean hunk must not be applied to a different preimage.
    run("patch", "git-import", cosmetic["generation"], delta, cwd=project, refused="Git base conflict")
    delta.write_text(ordinary.replace("sample/src/Leaf.pr", "sample/src/Other.pr"))
    patch("git-import", delta, refused="unowned path")
    delta.write_text(ordinary.replace("-pub fn inc", "-pub fn missing"))
    patch("git-import", delta, refused="Git patch conflict")
    leaf.write_bytes((out / "src/Leaf.pr").read_bytes())
    delta.write_text(git("diff", "--full-index"))
    leaf.write_text(old_leaf)
    edits.write_text(patch("git-import", delta))
    before = set(store.iterdir())
    patch("stage", edits, refused="error")
    assert set(store.iterdir()) == before
    # A comment is part of the projection even if no function changes.
    main.write_text(saved + "-- formatting only\n")
    delta.write_text(git("diff"))
    main.write_text(saved)
    edits.write_text(patch("git-import", delta))
    assert stage() == Path(cosmetic["generation"])
    exported = patch("git-diff", candidate)
    assert "a/sample/src/Leaf.pr" in exported and "b/sample/src/Main.pr" in exported
    git("apply", "--check", "-", patch=exported)
    delta.write_text(exported)
    alternative = propose("Leaf.inc", "fn inc(x : Int) = x + 3")
    imported = review(run, project, base, candidate, delta, out, alternative)
    edits.write_text(imported)
    assert stage() == candidate
    export = ("git-commit", candidate, "--branch", "review", "-m", "Reviewed")
    assert not (store / "HEAD").exists()
    patch(*export, refused="")
    edits.write_text(alternative)
    other = stage()
    patch("publish", edits, candidate, refused="differs from candidate")
    assert not (store / "HEAD").exists()
    edits.write_text(imported)
    # Even a previously staged candidate must be verified again.
    index = candidate / "index/deps"
    original = index.read_bytes()
    index.write_bytes(original + b"\n")
    patch("publish", edits, candidate, refused="inconsistent project seal")
    assert not (store / "HEAD").exists()
    index.write_bytes(original)
    patch("project", candidate, refused="")
    patch("publish", edits, candidate)
    patch("project", other, refused="expected the published project transition")
    projection(run, git, project, base, candidate, out)
    edits.write_text(alternative)
    patch("publish", edits, other, refused="stale project head")
    assert (store / "HEAD").read_text() == f"{base.name} {candidate.name}\n"
    saved = main.read_text()
    main.write_text(saved + "-- manual edit\n")
    patch(*export, refused="working source differs")
    main.write_text(saved)
    (repo / "notes").write_text("unrelated")
    git("add", "notes")
    main.write_bytes((out / "src/Main.pr").read_bytes())
    status = git("status", "--porcelain")
    commit = patch(*export).strip()
    assert commit == git("rev-parse", "review").strip()
    message = git("show", "-s", "--format=%B", commit)
    assert f"Prism-Base: {base.name}" in message
    assert f"Prism-Generation: {candidate.name}" in message
    assert "Prism-Root: " in message and "Prism-Projection: " in message
    assert patch("git-verify", candidate, "review").strip() == commit
    patch("git-verify", candidate, head.strip(), refused="does not record")
    # Copying the trailers onto the wrong tree cannot certify it.
    forged = git("commit-tree", "HEAD^{tree}", "-p", head.strip(), "-m", message).strip()
    patch("git-verify", candidate, forged, refused="source projection differs")
    wrong_parent = git("commit-tree", "review^{tree}", "-p", commit, "-m", message).strip()
    patch("git-verify", candidate, wrong_parent, refused="source projection differs")
    # Binary assets affect the semantic root without moving the projection.
    env["GIT_INDEX_FILE"] = str(work / "test-index")
    git("read-tree", "review")
    blob = git("hash-object", "-w", "--stdin", patch="different bytes").strip()
    git("update-index", "--cacheinfo", f"100644,{blob},sample/src/logo.png")
    changed = git("write-tree").strip()
    del env["GIT_INDEX_FILE"]
    bad_asset = git("commit-tree", changed, "-p", head.strip(), "-m", message).strip()
    patch("git-verify", candidate, bad_asset, refused="semantic root differs")
    patch(*export, refused="")
    assert git("rev-parse", "HEAD") == git("rev-parse", "review^") == head
    assert git("status", "--porcelain") == status
    assert git("ls-tree", "review", "notes") == ""
    for name in ("Leaf.pr", "Main.pr"):
        assert git("show", f"review:sample/src/{name}") == (out / "src" / name).read_text()


def review(run, project, base, candidate, delta, out, alternative):
    """Hand a second reviewer only the pinned base and an ordinary Git diff."""
    with TemporaryDirectory(dir=delta.parent) as private:
        history = Path(private) / "history"
        independent = history / base.name
        shutil.copytree(base, independent)
        edits = Path(private) / "edits"
        assert not (history / candidate.name).exists()
        imported = run("patch", "git-import", independent, delta, cwd=project)
        edits.write_text(imported)
        reviewed = generation(run("patch", "stage", independent, edits, cwd=project))
        assert reviewed == history / candidate.name
        assert run("patch", "git-diff", independent, reviewed, cwd=project) == delta.read_text()
        run("patch", "publish", independent, edits, reviewed, cwd=project)
        run("patch", "rollback", reviewed, independent, cwd=project)

        def read(current):
            # Readers must recover both halves together while the writer
            # still holds the lock, even before it has returned success.
            target = Path(private) / current.name
            (target / "src").mkdir(parents=True)
            shutil.copyfile(project / "src/logo.png", target / "src/logo.png")
            run("store", "checkout", current, target, cwd=project)
            expected = project if current == independent else out
            for module in ("Leaf.pr", "Main.pr"):
                assert (target / "src" / module).read_bytes() == (expected / "src" / module).read_bytes()

        rival_plan = Path(private) / "rival"
        rival_plan.write_text(alternative)
        rival = generation(run("patch", "stage", independent, rival_plan, cwd=project))
        host, watched = writers(Path(private))
        for point in ("before", "after"):
            interrupted(host, watched, independent, reviewed, rival, point, read)
        run("patch", "publish", independent, rival_plan, rival, cwd=project, refused="stale project head")
        assert generation(run("patch", "rollback", reviewed, independent, cwd=project)) == independent
    assert not reviewed.exists() and not rival.exists() and candidate.exists()
    return imported
