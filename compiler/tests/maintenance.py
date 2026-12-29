"""Exercise maintenance commands on throwaway data with only the installed image."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from store import restore, shard


def exercise(image, root):
    store = root / "store"
    restore(store)
    env = dict(HOME=str(root), PATH=os.environ["PATH"], PRISM_STORE_PATH=str(store))

    def run(*args, cwd=root, fails=False):
        p = subprocess.run([image / "bin/prism", *args], cwd=cwd, env=env,
                           capture_output=True, timeout=120)
        if not (0 < p.returncode < 126 if fails else p.returncode == 0):
            raise AssertionError((args, p.returncode, p.stdout[:300], p.stderr[:500]))
        return p.stdout

    host = image / "bin/store-host"
    if not host.is_file():
        host = root / "bin/store-host"
        host.parent.mkdir()
        host.symlink_to(image / "bin/prism")

    # Refusal must precede publication, including journal removal.
    link = root / "linked-parent"
    link.symlink_to(store, target_is_directory=True)
    stage = root / "replacement"
    stage.write_bytes(b"new")
    dest = store / "existing"
    dest.write_bytes(b"old")
    for args in (["replace", stage, link / dest.name], ["forget", link / dest.name]):
        result = subprocess.run([host, *args], capture_output=True)
        assert result.returncode == 1 and dest.read_bytes() == b"old"
        assert stage.read_bytes() == b"new"
    dest.unlink()

    def age(layer, char, content):
        path = store / shard(layer, char * 64)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
        os.utime(path, (1, 1))
        return path

    dead = age("objects", "a", "orphan")
    pinned = age("objects", "b", "live")
    meta = age("meta", "a", "annotation")
    recent = age("objects", "c", "new")
    os.utime(recent)
    ref = age("objects", "d", "retained")
    (store / "index/refs").write_text("prism-store-refs\tv1\ncurrent\t" + "d"*64 + "\n")
    binding = age("queries/test", "e", "prism-query-index-v1\n" + "b"*64 + "\n")
    os.utime(binding)
    stale = age("queries/test", "f", "bad")
    run("store", "gc", fails=True)
    assert dead.exists()
    stale.write_text("prism-query-index-v1\n" + "a"*64 + "\n")
    os.utime(stale, (1, 1))
    assert b"would remove 1 query bindings, 1 objects, 1 metadata" in run("store", "gc", "--dry-run")
    assert dead.exists() and stale.exists()
    partial = store / "index/.tmp.txn..abcdefgh/value"
    partial.parent.mkdir()
    partial.write_bytes(b"interrupted")
    run("store", "gc", "--dry-run")
    assert partial.read_bytes() == b"interrupted"
    unexpected = partial.with_name("unknown")
    unexpected.touch()
    run("store", "gc", fails=True)
    unexpected.unlink()
    journal = store / "index/pending-test"
    journal.touch()
    run("store", "gc", fails=True)
    journal.unlink()
    link = store / shard("objects", "0"*64)
    link.parent.mkdir(exist_ok=True)
    link.symlink_to(dead)
    run("store", "gc", fails=True)
    assert dead.exists()
    link.unlink()
    run("store", "gc")
    assert not any(p.exists() for p in (dead, stale, meta))
    assert all(p.exists() for p in (ref, pinned, binding, recent))
    run("store", "read", store, "caller")

    source = root / "Main.pr"
    source.write_text("fn main() = println(42)\n")
    run("index", source.name, "-o", source.name, fails=True)
    run("index", source.name)
    index = json.loads((root / "target/index.json").read_bytes())
    assert index["defs"][0]["name"] == "main"
    assert index["defs"][0]["source"].strip() == source.read_text().strip()
    run("index", source.name, "--check")
    assert b"println" not in run("index", source.name, "--no-source", "-o", "redacted.json")
    assert "println" not in (root / "redacted.json").read_text()
    other = root / "Other.pr"
    other.write_text("fn main() = println(43)\n")
    run("index", other.name, "--check", fails=True)
    assert b"1 changed" in run("diff", source.name, other.name)
    assert b"1 unchanged" in run("diff", source.name, source.name)
    assert json.loads(run("bootstrap", "check", source.name, "--json"))["ok"]
    run("bootstrap", "check", source.name, "--against", image, fails=True)
    if os.uname().machine in ("aarch64", "arm64"):
        assert b"identical across LLVM, native" in run("store", "attest", source.name)
    run("docs", source.name, "-o", "docs")
    run("docs", source.name, "-o", "docs", "--verify-manifest")
    viewer = root / "viewer"
    viewer.write_text('#!/bin/sh\nprintf %s "$1" > viewed\n')
    viewer.chmod(0o755)
    env["BROWSER"] = str(viewer)
    run("docs", source.name, "-o", "docs", "--open")
    assert (root / "viewed").read_text() == "docs/index.md"
    stale = root / "stale.pr"
    stale.write_text("-- | Example.\n-- ```prism\n-- 1 + 1\n-- ```\n-- ```output\n-- 999\n-- ```\npub fn noop(x) = x\n")
    original = stale.read_bytes()
    run("docs", "--test", stale.name, fails=True)
    assert stale.read_bytes() == original
    for accept in ("--accept", "--bless"):
        stale.write_bytes(original)
        run("docs", "--test", accept, stale.name, fails=True)
        assert stale.read_bytes() == original.replace(b"999", b"2")
    run("docs", "--test", stale.name)
    stale.write_text("-- | Test.\n-- ```prism\n-- # import Data.List (head)\n-- println(head([1,2]))\n-- ```\n-- ```output\n-- Some(1)\n-- ```\npub fn noop(x) = x\n")
    run("docs", "--test", stale.name)
    for name in ["Foo", "Bar"]:
        (root / (name + ".pr")).write_text(f"pub fn {name.lower()}(x : Int) = x + 1\n")
        run("index", "--as-library", name + ".pr", "-o", name + ".json")
    run("index", "--merge", "Foo.json", "Bar.json", "--no-source", "--title", "Both", "-o", "both.json")
    merged = json.loads((root / "both.json").read_bytes())
    assert merged["envelope"]["title"] == "Both"
    assert [row["id"] for row in merged["defs"]] == ["Foo.foo", "Bar.bar"]
    assert all(row["source"] is None for row in merged["defs"] + merged["modules"])
    run("index", "--merge", "Foo.json", "Foo.json", fails=True)
    summary = run("index", "--diff", "Foo.json", "Bar.json")
    assert b"1 moved" in summary and b"Bar.bar  (was Foo.foo)" in summary
    delta = json.loads(run("index", "--diff", "Foo.json", "Bar.json", "-o", "-"))
    assert delta["envelope"]["counts"]["moved"] == 1
    assert delta["entries"][0]["old_id"] == "Foo.foo"
    doc = "docs/docs.prl"
    graph = json.loads((root / doc).read_bytes())
    # Relocation is transparent, but a same-length stdlib change invalidates the graph.
    lib = root / "relocated"
    if (image / "lib").is_dir():
        shutil.copytree(image / "lib", lib)
    else:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
        import seed
        seed.sources("lib", lib, release=True)
    env["PRISM_LIB"] = str(lib) + "/"
    run("docs", source.name, "-o", "docs", "--verify-manifest")
    unit = lib / "std/Data/List.pr"
    unit.write_bytes(unit.read_bytes() + b"\n-- a\n")
    run("docs", source.name, "-o", "docs", "--verify-manifest", fails=True)
    run("docs", source.name, "-o", "different")
    unit.write_bytes(unit.read_bytes()[:-2] + b"b\n")
    run("docs", source.name, "-o", "different", "--verify-manifest", fails=True)
    del env["PRISM_LIB"]
    same = json.loads(run("diff", doc, doc, "--json"))
    assert same["preserved"] and not any(same[k] for k in ("moved", "added", "removed"))
    artifact = next(n["payload"]["path"] for n in graph["nodes"] if n["kind"] == "artifact")
    a = json.loads(run("lineage", "why", doc, artifact, "--json"))
    assert a == json.loads(run("why-output", "docs/docs", artifact, "--json"))
    assert a["selected"]["payload"]["path"] == artifact and a["compiler"]
    run("why-output", doc)
    run("lineage", "verify", doc, "--certify", "proof")
    run("lineage", "check-cert", "proof", doc)
    (root / "bad").write_bytes((root / "proof").read_bytes() + b"!")
    run("lineage", "check-cert", "bad", doc, fails=True)
    run("lineage", "why", doc, "missing", fails=True)
    page = root / "docs" / artifact
    original = page.read_bytes()
    page.write_bytes(original + b"!")
    run("docs", source.name, "-o", "docs", "--verify-manifest", fails=True)
    run("lineage", "verify", doc, fails=True)
    run("lineage", "check-cert", "proof", doc, fails=True)
    page.unlink()
    (root / "outside").write_bytes(original)
    page.symlink_to("../outside")
    run("lineage", "verify", doc, fails=True)
    run("pkg", "export", source.name, "-o", "out")
    assert (root / "out/Main.pr").read_text() == source.read_text()
    namespace = run("store", "namespace", source.name).strip()
    assert (root / "out/Main.namespace").read_bytes().endswith(b"root\t" + namespace + b"\n")

    stable = root / "Save.pr"
    stable.write_text("""import Wire (..)
stable Save {
  V1 = { hero: String, depth: Int },
  V2 = { ..V1, fog: Int = 30 },
  V3 = { ..V2, mist: Int = 5 },
  migrations {
    V1 -> V2 = auto
    V2 -> V3 = auto
    V1 -> V3 = auto
  }
}
fn main() = println("ok")
""")
    preview = run("store", "lock", stable.name)
    lock = root / "Save.pr.stable-lock"
    assert not lock.exists()
    # Independent reference identities from the three-rung Save fixture.
    family = json.loads(preview)["families"]["Save"]
    assert family["routes"][0]["route"] == "0625826ced5ee381435dee8f40a1610b34c872e371a09c6f7b6e99946ea452fb"
    run("store", "lock", stable.name, "--accept")
    assert json.loads(lock.read_bytes()) == json.loads(preview)
    run("store", "lock", stable.name)
    stable.write_text(stable.read_text().replace("30", "31"))
    run("store", "lock", stable.name, fails=True)
    assert lock.read_bytes() == preview

    prior = stable.read_bytes()
    run("store", "wire", stable.name)
    assert stable.read_bytes() == prior
    run("store", "wire", stable.name, "--accept")
    frozen = stable.read_bytes()
    assert frozen.count(b'frozen "') == 2
    run("store", "wire", stable.name, "--accept")
    assert stable.read_bytes() == frozen

    # The reference CLI produces this bundle from the same UTF-8 bytes.
    toml = root / "toml"
    (toml / "dep/src").mkdir(parents=True)
    (toml / "src").mkdir()
    template = """[package]
name = "{}"
version = "0.1.0"
authors = ["Test"]
maintainers = ["Test"]
license = "MIT"
[bin]
entry = "src/Main.pr"
"""
    (toml / "dep/prism.toml").write_text(template.format("dep"))
    (toml / "dep/src/Hello.pr").write_text('pub fn hello() = "λ"\n')
    config = toml / "prism.toml"
    config.write_text(template.format("app") + '\n[dependencies]\ndep = { path = "dep" }\n')
    run("pkg", "vendor", "dep", cwd=toml)
    assert "prism-core-hash-v2:" in config.read_text()
    std = (toml / "prism.lock").read_text().splitlines()[1].split("\t")[-1]
    receipt = image / "build.json"
    if receipt.is_file():
        info = json.loads(receipt.read_text())
        assert std == info.get("abi", info.get("stdlib"))
    if std == "66386c40e7bccbe5838b68726b91afe2eb7416edb1d68ca76b3794b4c78e4a50":
        assert "a0e523fafaea8768f72ab1986203a2deb9c0032a5c94b7775ddd81d87fa23375" in config.read_text()

    pin = config.read_text().split("prism-core-hash-v2:")[1][:64]
    config.write_text(template.format("app"))
    run("pkg", "add", pin, cwd=toml)
    assert pin in config.read_text() and "dep =" in config.read_text()
    before = config.read_bytes()
    run("pkg", "add", "invalid", cwd=toml, fails=True)
    assert config.read_bytes() == before

    for name, dep in (("leaf", ""), ("util", "leaf"), ("app", "util")):
        project = root / name
        (project / "src").mkdir(parents=True)
        deps = f'path_dependency("{dep}", "../{dep}")' if dep else ""
        (project / "prism.pr").write_text(f'''import Project (..)
fn config() : Project =
  {{ project("{name}", "0.1.0") | authors = ["Test"], maintainers = ["Test"], license = "MIT", dependencies = [{deps}] }}
''')
    (root / "leaf/src/Leaf.pr").write_text('pub fn message() = "λ"\n')
    (root / "util/src/Util.pr").write_text("import Leaf (message)\npub fn answer() = message()\n")
    (project / "src/Main.pr").write_text("import Util (answer)\nfn main() = println(answer())\n")
    run("pkg", "vendor", "other", "../util", cwd=project, fails=True)
    assert not (project / "prism.lock").exists()
    run("pkg", "vendor", "util", cwd=project)
    assert "pinned_dependency" in (project / "prism.pr").read_text()
    manifest = project / "prism.pr"
    pin = manifest.read_text().split("prism-core-hash-v2:")[1][:64]
    manifest.write_text(manifest.read_text().split("dependencies = ")[0] + "dependencies = [] }\n")
    run("pkg", "add", "prism-core-hash-v2:" + pin, cwd=project)
    assert '"util"' in manifest.read_text() and pin in manifest.read_text()
    shutil.rmtree(root / "leaf")
    shutil.rmtree(root / "util")
    vendor = project / "vendor"
    assert len(list(vendor.glob("*.bundle"))) == 2
    for bundle in vendor.glob("*.bundle"):
        assert (store / shard("objects", bundle.stem)).read_bytes() == bundle.read_bytes()
    shutil.rmtree(vendor)
    run("pkg", "vendor", "util", cwd=project)
    run("check", "src/Main.pr", cwd=project)
    run("build", "src/Main.pr", "-o", "offline", cwd=project)
    assert subprocess.check_output([project / "offline"], cwd=project, env=env) == "λ\n".encode()
    next(vendor.glob("*.bundle")).write_text("corrupt")
    run("pkg", "vendor", "util", cwd=project, fails=True)
    print("Store maintenance, lineage, namespace export and offline restoration passed")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp))
