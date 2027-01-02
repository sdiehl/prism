"""Exercise a shared checked-import directory against independent clean outputs."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from invalidation import environment, limited


def exercise(image, root):
    driver = image / "bin/prism"
    cache = root / "shared snapshots"
    work = root / "source"
    work.mkdir()
    (work / "Main.pr").write_text("import Leaf (plus)\nfn main() = println(plus(41))\n")
    leaf = work / "Leaf.pr"
    original = "pub fn plus(n : Int) : Int = n + 1\n"
    leaf.write_text(original)
    samples = []

    def run(*args, limit=None, home="warm"):
        base = root / home
        base.mkdir(exist_ok=True)
        return subprocess.run([driver, *args], cwd=work,
                              env=environment(base, base / "check", None),
                              preexec_fn=None if limit is None else limited(limit, False),
                              capture_output=True, timeout=120)

    def build(label, expected=42, clean=False, limit=None):
        out = root / ("output-" + label) / "app"
        out.parent.mkdir()
        opts = ["--no-compiler-cache"] if clean else ["--reuse-core", cache]
        start = monotonic()
        p = run("build", "Main.pr", "--save-temps", "-o", out, *opts,
                limit=limit, home="home-" + label if clean else "warm")
        elapsed = monotonic() - start
        if limit is not None:
            assert p.returncode and not out.exists(), p
            return
        assert not p.returncode, p.stderr
        got = subprocess.check_output([out], cwd=work, timeout=10)
        assert got == f"{expected}\n".encode(), (label, got)
        files = [out.with_suffix(ext) for ext in (".core", ".lowered", ".ll", "")]
        hashes = [sha256(f.read_bytes()).hexdigest() for f in files]
        return hashes, elapsed

    def report():
        p = run("why", "rebuild", "Main.pr", "--json", "--reuse-core", cache)
        assert not p.returncode, p.stderr
        data = json.loads(p.stdout)["checked_imports"]
        assert data["graph_bytes"] == sum(f.stat().st_size for f in cache.glob("*.graph"))
        assert data["project_bytes"] == sum(f.stat().st_size for f in cache.glob("*.core"))
        library = cache / "std"
        if library.is_dir():
            assert data["library_bytes"] == sum(f.stat().st_size for f in library.glob("*.core"))
        return data

    def sample(label, wanted, decision, expected=42, state=None):
        hashes, elapsed = build(label, expected)
        assert hashes == wanted, label
        data = report()
        row, = [m for m in data["last_worker"]["modules"] if m["module"] == "Leaf"]
        assert row["decisions"]["Leaf.plus"] == decision, row
        if state:
            assert row["snapshot"] == state, row
        samples.append(dict(edit=label, seconds=elapsed, bytes=data["project_bytes"],
                            decision=decision, key=row["key"]))
        return cache / (row["key"] + ".core")

    wanted, clean = build("clean", clean=True)
    saved = sample("cold", wanted, "miss: empty slot", state="absent or unreadable")
    good = saved.read_bytes()
    sample("warm", wanted, "core hit")
    (cache / "std").mkdir(exist_ok=True)
    (cache / "std" / "stale.core").write_bytes(b"discardable")
    assert report()["library_bytes"] >= len(b"discardable")
    # Observing a hypothetical change must not advance either history.
    assert run("check", "Main.pr").returncode == 0
    before = report()
    leaf.write_text(original.replace("+ 1", "+ 2"))
    query = run("why", "rebuild", "--reuse-core", cache, "--json", "Main.pr")
    assert query.returncode == 0, query
    changed = json.loads(query.stdout)
    assert changed["checked_imports"] == before and changed["changed"], changed
    leaf.write_text(original)
    assert report() == before
    history, = cache.glob("reuse-*.json")
    previous = history.read_bytes()
    saved.unlink()
    build("interrupted", limit=1)
    assert not saved.exists() and history.read_bytes() == previous
    assert any(p.is_dir() and p.name.startswith("." + saved.name) for p in cache.iterdir())
    assert report()["project_bytes"] == 0
    # Each writer links into a different directory entry. Only the cache is shared.
    with ThreadPoolExecutor(4) as pool:
        races = list(pool.map(build, [f"race{i}" for i in range(4)]))
    assert all(hashes == wanted for hashes, _ in races)
    assert saved.read_bytes() == good
    sample("after-race", wanted, "core hit")
    saved.write_bytes(good[:23])
    sample("corrupt", wanted, "miss: empty slot", state="invalid snapshot")
    assert saved.read_bytes() == good
    leaf.write_text(original.replace("+ 1", "+ 2"))
    changed, _ = build("other", 43, clean=True)
    sample("edit", changed, "miss: empty slot", 43)
    leaf.write_text(original)
    sample("rollback", wanted, "core hit")
    history.write_bytes(b"broken")
    assert report()["last_worker"] is None
    sample("broken-history", wanted, "core hit")
    saved.unlink()
    sample("evicted", wanted, "miss: empty slot", state="absent or unreadable")
    work = work.rename(root / "relocated")
    assert report()["last_worker"] is None
    moved, _ = build("relocated-clean", clean=True)
    other = sample("relocated-cold", moved, "miss: empty slot")
    assert other != saved
    sample("relocated-warm", moved, "core hit")
    print(json.dumps(dict(clean_seconds=clean, samples=samples)))


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp).resolve())
