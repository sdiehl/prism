"""Exercise maintenance commands on throwaway data with only the installed image."""
import argparse
from functools import partial
import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

if __package__:
    from .harness import RUN, add_selection, replace_once, run, scenarios
    from .store import restore, shard
else:
    from harness import RUN, add_selection, replace_once, run, scenarios
    from store import restore, shard


class Workspace:
    def __init__(self, image, root):
        self.image = image
        self.root = root
        self.store = root / "store"
        restore(self.store)
        self.env = dict(HOME=str(root), PATH=os.environ["PATH"], PRISM_STORE_PATH=str(self.store))

    def prism(self, *args, cwd=None, fails=False):
        status = range(1, 126) if fails else 0
        return run([self.image / "bin/prism", *args], cwd=cwd or self.root,
                   env=self.env, expect=status).stdout

    def main_source(self):
        source = self.root / "Main.pr"
        source.write_text("fn main() = println(42)\n")
        return source


def require(condition, reason):
    if not condition:
        raise AssertionError(reason)


def publication(ws):
    root, store, image = ws.root, ws.store, ws.image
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
        run([host, *args], cwd=root, env=ws.env, expect=1, timeout=RUN)
        require(dest.read_bytes() == b"old", "refusal changed destination")
        require(stage.read_bytes() == b"new", "refusal consumed staged file")


def collection(ws):
    store = ws.store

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
    ws.prism("store", "gc", fails=True)
    require(dead.exists(), "malformed binding allowed collection")
    stale.write_text("prism-query-index-v1\n" + "a"*64 + "\n")
    os.utime(stale, (1, 1))
    require(b"would remove 1 query bindings, 1 objects, 1 metadata" in ws.prism("store", "gc", "--dry-run"),
            "incorrect GC preview")
    require(dead.exists() and stale.exists(), "dry run deleted data")
    partial = store / "index/.tmp.txn..abcdefgh/value"
    partial.parent.mkdir()
    partial.write_bytes(b"interrupted")
    ws.prism("store", "gc", "--dry-run")
    require(partial.read_bytes() == b"interrupted", "dry run changed interrupted transaction")
    unexpected = partial.with_name("unknown")
    unexpected.touch()
    ws.prism("store", "gc", fails=True)
    unexpected.unlink()
    journal = store / "index/pending-test"
    journal.touch()
    ws.prism("store", "gc", fails=True)
    journal.unlink()
    link = store / shard("objects", "0"*64)
    link.parent.mkdir(exist_ok=True)
    link.symlink_to(dead)
    ws.prism("store", "gc", fails=True)
    require(dead.exists(), "symlink refusal deleted an object")
    link.unlink()
    ws.prism("store", "gc")
    require(not any(p.exists() for p in (dead, stale, meta)), "orphaned data survived collection")
    require(all(p.exists() for p in (ref, pinned, binding, recent)), "retained data was deleted")
    ws.prism("store", "read", store, "caller")


def source_index(ws):
    root = ws.root
    source = ws.main_source()
    ws.prism("index", source.name, "-o", source.name, fails=True)
    ws.prism("index", source.name)
    index = json.loads((root / "target/index.json").read_bytes())
    require(index["defs"][0]["name"] == "main", "missing main definition")
    require(index["defs"][0]["source"].strip() == source.read_text().strip(),
            "index does not preserve the source")
    ws.prism("index", source.name, "--check")
    require(b"println" not in ws.prism("index", source.name, "--no-source", "-o", "redacted.json"),
            "redacted output leaked source")
    require("println" not in (root / "redacted.json").read_text(), "redacted file leaked source")
    other = root / "Other.pr"
    other.write_text("fn main() = println(43)\n")
    ws.prism("index", other.name, "--check", fails=True)
    require(b"1 changed" in ws.prism("diff", source.name, other.name), "missed changed definition")
    require(b"1 unchanged" in ws.prism("diff", source.name, source.name),
            "missed unchanged definition")


def bootstrap(ws):
    image = ws.image
    source = ws.main_source()
    require(json.loads(ws.prism("bootstrap", "check", source.name, "--json"))["ok"],
            "bootstrap report failed")
    ws.prism("bootstrap", "check", source.name, "--against", image, fails=True)
    if os.uname().machine in ("aarch64", "arm64"):
        require(b"identical across LLVM, native" in ws.prism("store", "attest", source.name),
                "missing native agreement")


def viewer(ws):
    root, env = ws.root, ws.env
    source = ws.main_source()
    ws.prism("docs", source.name, "-o", "docs")
    ws.prism("docs", source.name, "-o", "docs", "--verify-manifest")
    viewer = root / "viewer"
    viewer.write_text('#!/bin/sh\nprintf %s "$1" > viewed\n')
    viewer.chmod(0o755)
    env["BROWSER"] = str(viewer)
    ws.prism("docs", source.name, "-o", "docs", "--open")
    require((root / "viewed").read_text() == "docs/index.md", "incorrect viewer argument")


def doctests(ws):
    root = ws.root
    stale = root / "stale.pr"
    stale.write_text("-- | Example.\n-- ```prism\n-- 1 + 1\n-- ```\n-- ```output\n-- 999\n-- ```\npub fn noop(x) = x\n")
    original = stale.read_bytes()
    ws.prism("docs", "--test", stale.name, fails=True)
    require(stale.read_bytes() == original, "test mode rewrote example")
    for accept in ("--accept", "--bless"):
        stale.write_bytes(original)
        ws.prism("docs", "--test", accept, stale.name, fails=True)
        require(stale.read_bytes() == replace_once(original, b"999", b"2"),
                "incorrect accepted output")
    ws.prism("docs", "--test", stale.name)
    stale.write_text("-- | Test.\n-- ```prism\n-- # import Data.List (head)\n-- println(head([1,2]))\n-- ```\n-- ```output\n-- Some(1)\n-- ```\npub fn noop(x) = x\n")
    ws.prism("docs", "--test", stale.name)


def library_index(ws):
    root = ws.root
    for name in ["Foo", "Bar"]:
        (root / (name + ".pr")).write_text(f"pub fn {name.lower()}(x : Int) = x + 1\n")
        ws.prism("index", "--as-library", name + ".pr", "-o", name + ".json")
    ws.prism("index", "--merge", "Foo.json", "Bar.json", "--no-source", "--title", "Both", "-o", "both.json")
    merged = json.loads((root / "both.json").read_bytes())
    require(merged["envelope"]["title"] == "Both", "incorrect merged title")
    require([row["id"] for row in merged["defs"]] == ["Foo.foo", "Bar.bar"],
            "wrong merged definitions")
    require(all(row["source"] is None for row in merged["defs"] + merged["modules"]),
            "merge leaked source")
    ws.prism("index", "--merge", "Foo.json", "Foo.json", fails=True)
    summary = ws.prism("index", "--diff", "Foo.json", "Bar.json")
    require(b"1 moved" in summary and b"Bar.bar  (was Foo.foo)" in summary,
            "move absent in summary")
    delta = json.loads(ws.prism("index", "--diff", "Foo.json", "Bar.json", "-o", "-"))
    require(delta["envelope"]["counts"]["moved"] == 1, "wrong move count")
    require(delta["entries"][0]["old_id"] == "Foo.foo", "wrong previous identity")


def relocation(ws):
    root, image, env = ws.root, ws.image, ws.env
    source = ws.main_source()
    ws.prism("docs", source.name, "-o", "docs")
    # Relocation is transparent, but a same-length stdlib change invalidates the graph.
    lib = root / "relocated"
    if (image / "lib").is_dir():
        shutil.copytree(image / "lib", lib)
    else:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
        try:
            import seed
            seed.sources("lib", lib, release=True)
        finally:
            sys.path.pop(0)
    env["PRISM_LIB"] = str(lib) + "/"
    ws.prism("docs", source.name, "-o", "docs", "--verify-manifest")
    unit = lib / "std/Data/List.pr"
    unit.write_bytes(unit.read_bytes() + b"\n-- a\n")
    ws.prism("docs", source.name, "-o", "docs", "--verify-manifest", fails=True)
    ws.prism("docs", source.name, "-o", "different")
    unit.write_bytes(unit.read_bytes()[:-2] + b"b\n")
    ws.prism("docs", source.name, "-o", "different", "--verify-manifest", fails=True)


def lineage(ws):
    root = ws.root
    source = ws.main_source()
    ws.prism("docs", source.name, "-o", "docs")
    doc = "docs/docs.prl"
    graph = json.loads((root / doc).read_bytes())
    same = json.loads(ws.prism("diff", doc, doc, "--json"))
    require(same["preserved"] and not any(same[k] for k in ("moved", "added", "removed")),
            "identical graph differs")
    artifact = next(n["payload"]["path"] for n in graph["nodes"] if n["kind"] == "artifact")
    a = json.loads(ws.prism("lineage", "why", doc, artifact, "--json"))
    require(a == json.loads(ws.prism("why", "output", "docs/docs", artifact, "--json")),
            "lineage aliases disagree")
    require(a["selected"]["payload"]["path"] == artifact and a["compiler"],
            "missing artifact or compiler")
    ws.prism("why", "output", doc)
    ws.prism("lineage", "verify", doc, "--certify", "proof")
    ws.prism("lineage", "check-cert", "proof", doc)
    (root / "bad").write_bytes((root / "proof").read_bytes() + b"!")
    ws.prism("lineage", "check-cert", "bad", doc, fails=True)
    ws.prism("lineage", "why", doc, "missing", fails=True)
    page = root / "docs" / artifact
    original = page.read_bytes()
    page.write_bytes(original + b"!")
    ws.prism("docs", source.name, "-o", "docs", "--verify-manifest", fails=True)
    ws.prism("lineage", "verify", doc, fails=True)
    ws.prism("lineage", "check-cert", "proof", doc, fails=True)
    page.unlink()
    (root / "outside").write_bytes(original)
    page.symlink_to("../outside")
    ws.prism("lineage", "verify", doc, fails=True)


def namespace_export(ws):
    root = ws.root
    source = ws.main_source()
    ws.prism("pkg", "export", source.name, "-o", "out")
    require((root / "out/Main.pr").read_text() == source.read_text(), "export changed source")
    namespace = ws.prism("store", "namespace", source.name).strip()
    require((root / "out/Main.namespace").read_bytes().endswith(b"root\t" + namespace + b"\n"),
            "export namespace mismatch")


def stable_migrations(ws):
    root = ws.root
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
    preview = ws.prism("store", "lock", stable.name)
    lock = root / "Save.pr.stable-lock"
    require(not lock.exists(), "preview wrote a lock")
    # Independent reference identities from the three-rung Save fixture.
    family = json.loads(preview)["families"]["Save"]
    require(family["routes"][0]["route"] == "0625826ced5ee381435dee8f40a1610b34c872e371a09c6f7b6e99946ea452fb",
            "migration route changed")
    ws.prism("store", "lock", stable.name, "--accept")
    require(json.loads(lock.read_bytes()) == json.loads(preview),
            "accepted lock differs from preview")
    ws.prism("store", "lock", stable.name)
    stable.write_text(replace_once(stable.read_text(), "30", "31"))
    ws.prism("store", "lock", stable.name, fails=True)
    require(lock.read_bytes() == preview, "stale check modified lock")

    prior = stable.read_bytes()
    ws.prism("store", "wire", stable.name)
    require(stable.read_bytes() == prior, "preview froze source")
    ws.prism("store", "wire", stable.name, "--accept")
    frozen = stable.read_bytes()
    require(frozen.count(b'frozen "') == 2, "expected two frozen migrations")
    ws.prism("store", "wire", stable.name, "--accept")
    require(stable.read_bytes() == frozen, "freeze was not idempotent")


def toml_dependency(ws):
    root, image = ws.root, ws.image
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
    ws.prism("pkg", "vendor", "dep", cwd=toml)
    require("prism-core-hash-v2:" in config.read_text(), "missing pinned dependency")
    std = (toml / "prism.lock").read_text().splitlines()[1].split("\t")[-1]
    receipt = image / "build.json"
    if receipt.is_file():
        info = json.loads(receipt.read_text())
        require(std == info.get("abi", info.get("stdlib")), "unexpected standard library identity")
    if std == "66386c40e7bccbe5838b68726b91afe2eb7416edb1d68ca76b3794b4c78e4a50":
        require("a0e523fafaea8768f72ab1986203a2deb9c0032a5c94b7775ddd81d87fa23375" in config.read_text(),
                "bundle identity changed")

    pin = config.read_text().split("prism-core-hash-v2:")[1][:64]
    config.write_text(template.format("app"))
    ws.prism("pkg", "add", pin, cwd=toml)
    require(pin in config.read_text() and "dep =" in config.read_text(), "add lost dependency")
    before = config.read_bytes()
    ws.prism("pkg", "add", "invalid", cwd=toml, fails=True)
    require(config.read_bytes() == before, "failed add changed configuration")


def offline_restore(ws):
    root, store = ws.root, ws.store
    for name, dep in (("leaf", ""), ("util", "leaf"), ("app", "util")):
        project = root / name
        (project / "src").mkdir(parents=True)
        deps = f'path_dependency("{dep}", "../{dep}")' if dep else ""
        (project / "prism.pr").write_text(f'''import Project (..)
fn config() : Project =
  {{ project("{name}", "0.1.0") | authors = ["Test"], maintainers = ["Test"], license = MIT, dependencies = [{deps}] }}
''')
    (root / "leaf/src/Leaf.pr").write_text('pub fn message() = "λ"\n')
    (root / "util/src/Util.pr").write_text("import Leaf (message)\npub fn answer() = message()\n")
    (project / "src/Main.pr").write_text("import Util (answer)\nfn main() = println(answer())\n")
    ws.prism("pkg", "vendor", "other", "../util", cwd=project, fails=True)
    require(not (project / "prism.lock").exists(), "wrong dependency created lock")
    ws.prism("pkg", "vendor", "util", cwd=project)
    require("pinned_dependency" in (project / "prism.pr").read_text(),
            "vendor did not pin dependency")
    manifest = project / "prism.pr"
    pin = manifest.read_text().split("prism-core-hash-v2:")[1][:64]
    manifest.write_text(manifest.read_text().split("dependencies = ")[0] + "dependencies = [] }\n")
    ws.prism("pkg", "add", "prism-core-hash-v2:" + pin, cwd=project)
    require('"util"' in manifest.read_text() and pin in manifest.read_text(),
            "add lost util dependency")
    shutil.rmtree(root / "leaf")
    shutil.rmtree(root / "util")
    vendor = project / "vendor"
    require(len(list(vendor.glob("*.bundle"))) == 2, "missing transitive bundle")
    for bundle in vendor.glob("*.bundle"):
        require((store / shard("objects", bundle.stem)).read_bytes() == bundle.read_bytes(),
                "stored bytes differ")
    shutil.rmtree(vendor)
    ws.prism("pkg", "vendor", "util", cwd=project)
    ws.prism("check", "src/Main.pr", cwd=project)
    ws.prism("build", "src/Main.pr", "-o", "offline", cwd=project)
    require(run([project / "offline"], cwd=project, env=ws.env, timeout=RUN).stdout == "λ\n".encode(),
            "restored program output changed")
    next(vendor.glob("*.bundle")).write_text("corrupt")
    ws.prism("pkg", "vendor", "util", cwd=project, fails=True)


CASES = (publication, collection, source_index, bootstrap, viewer, doctests, library_index,
         relocation, lineage, namespace_export, stable_migrations, toml_dependency, offline_restore)


def in_workspace(case, image, root):
    case(Workspace(image, root))


def cases(image):
    return {case.__name__: partial(in_workspace, case, image) for case in CASES}


def exercise(image, root):
    """Allow callers to supply the parent directory of the disposable cases."""
    for case in cases(image).values():
        with TemporaryDirectory(dir=root) as folder:
            case(Path(folder))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    add_selection(parser)
    args = parser.parse_args(argv)
    scenarios(cases(args.image.resolve()), args.cases, list_only=args.list)
    if not args.list and not args.cases:
        print("Store maintenance, lineage, namespace export and offline restoration passed")


if __name__ == "__main__":
    main()
