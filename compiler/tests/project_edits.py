"""Exercise graph edits and Git export in a disposable, nested project."""
import os
from pathlib import Path
import subprocess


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
        return Path(dict(row.split("\t") for row in
                         patch("stage", edits).splitlines())["generation"])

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
    out = work / "restored"
    (out / "src").mkdir(parents=True)
    (out / "src/logo.png").write_bytes(png)
    run("store", "checkout", candidate, out, cwd=work)
    assert (out / manifest_name).read_text() == manifest
    assert (out / "prism.lock").read_text() == lock
    assert run("run", ".", cwd=out).strip() == "41"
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
    imported = patch("git-import", delta)
    edits.write_text(imported)
    assert stage() == candidate
    export = ("git-commit", candidate, "--branch", "review", "-m", "Reviewed")
    assert not (store / "HEAD").exists()
    patch(*export, refused="")
    edits.write_text(propose("Leaf.inc", "fn inc(x : Int) = x + 3"))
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
    patch("publish", edits, candidate)
    edits.write_text(propose("Leaf.inc", "fn inc(x : Int) = x + 3"))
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
