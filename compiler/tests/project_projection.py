"""Check publication and retry against the two-module transaction fixture."""
import shutil


def projection(run, git, project, base, candidate, checkout):
    files = [project / "src" / name for name in ("Leaf.pr", "Main.pr")]
    leaf, main = files
    before = [p.read_bytes() for p in files]
    after = [(checkout / "src" / p.name).read_bytes() for p in files]
    assert all(a != b for a, b in zip(before, after))
    head = git("rev-parse", "HEAD")
    unrelated = project / "scratch.txt"
    unrelated.write_text("leave me alone")

    def apply(refused=None, cwd=project):
        return run("patch", "project", base, candidate, cwd=cwd, refused=refused)

    outside = project.parent.parent / "outside"
    shutil.copytree(project, outside)
    apply("", outside)
    assert [(outside / "src" / p.name).read_bytes() for p in files] == before

    # A conflict in the second module must leave the first untouched.
    dirty = before[1] + b"-- local note\n"
    main.write_bytes(dirty)
    apply("working source differs")
    assert [p.read_bytes() for p in files] == [before[0], dirty]
    git("add", "sample/src/Main.pr")
    main.write_bytes(before[1])
    apply("")
    assert git("show", ":sample/src/Main.pr").encode() == dirty
    assert [p.read_bytes() for p in files] == before
    git("add", "sample/src/Main.pr")

    main.unlink()
    main.symlink_to(outside / "src/Main.pr")
    apply("")
    assert main.is_symlink() and leaf.read_bytes() == before[0]
    assert main.read_bytes() == before[1]
    main.unlink()
    main.write_bytes(before[1])

    # A generated input may be absent from Git. A destination may not.
    git("init", "-q", str(outside))

    def track(module):
        git("-C", str(outside), "add", module)
        git("-C", str(outside), "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
            "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", "commit", "-qm", module)

    track("src/Main.pr")
    apply("", outside)
    assert (outside / "src/Main.pr").read_bytes() == before[1]
    track("src/Leaf.pr")
    lock = outside / "prism.lock"
    original = lock.read_bytes()
    lock.write_bytes(original + b"# local change\n")
    apply("working source differs", outside)
    lock.write_bytes(original)
    apply(cwd=outside)
    assert [(outside / "src" / p.name).read_bytes() for p in files] == after

    index = git("write-tree")
    result = apply()
    assert result.strip() == candidate.name
    assert [p.read_bytes() for p in files] == after
    # Simulate interruption after just one file and retry twice.
    leaf.write_bytes(before[0])
    for _ in range(2):
        result = apply()
        assert result.strip() == candidate.name
        assert [p.read_bytes() for p in files] == after
    assert git("write-tree") == index and git("rev-parse", "HEAD") == head
    assert unrelated.read_text() == "leave me alone"
    for p, original in zip(files, before):
        p.write_bytes(original)
