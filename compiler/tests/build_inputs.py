"""Inspect explained builds without using the report to predict program output."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from standalone import MANIFEST


def exercise(image, root, cross_runtime=None):
    driver = image / "bin/prism"
    cache = root / "receipts"
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env.update(HOME=str(root), PRISM_CHECK_CACHE=str(cache))
    leaf = root / "Leaf.pr"
    main = root / "Main.pr"
    original = "fn value() = 42\npub fn answer() = value()\n"
    leaf.write_text(original)
    main.write_text("import Leaf (answer)\nfn main() = println(answer())\n")

    def build(*args, expected=b"42\n", **settings):
        binary = root / "program"
        binary.unlink(missing_ok=True)
        result = subprocess.run([driver, "build", "--explain-cache", "Main.pr", "-o", binary, *args],
                                cwd=root, env=dict(env, **settings), capture_output=True, timeout=120)
        assert result.returncode == 0, result
        if expected is not None:
            assert subprocess.check_output([binary], cwd=root, env=env, timeout=30) == expected
        packets = [json.loads(line) for line in result.stderr.splitlines() if line.startswith(b"{")]
        assert len(packets) == 1, result.stderr
        report, = packets
        assert report["schema"] == "prism.build-inputs/1"
        assert all(v["action"] == "rebuild" for v in report["stages"].values())
        return report

    first = build("-O1")
    assert first["stages"]["resolve"]["inputs"]["compiler_version"]
    assert first["stages"]["link"]["inputs"]["runtime"]
    assert first["stages"]["parse"]["inputs"]["sources"]["Leaf"]
    assert first["stages"]["lower"]["inputs"]["abi"]["word"] == 8
    history, = cache.glob("build-*.json")
    repeat = build("-O1")
    assert all(not v["changed"] for v in repeat["stages"].values()), repeat
    assert repeat["modules"]["Leaf"]["reason"] == "unchanged inputs, no artifact cache"
    leaf.write_text(original.replace("42", "43"))
    edit = build("-O1", expected=b"43\n")
    assert edit["modules"]["Leaf"]["changed"] == ["source"], edit["modules"]
    assert edit["modules"]["Main"]["changed"] == ["import_bodies"]
    assert edit["stages"]["optimize"]["id"] != first["stages"]["optimize"]["id"]
    leaf.write_text(original)
    reverted = build("-O1")
    assert all(v["id"] == first["stages"][k]["id"] for k, v in reverted["stages"].items())
    optimized = build("-O2")
    assert optimized["stages"]["optimize"]["changed"] == ["passes"]
    assert not optimized["stages"]["elaborate"]["changed"]
    linked = build("-O2", "--backend-opt", "0")
    assert linked["stages"]["link"]["changed"] == ["backend_opt"]
    assert not linked["stages"]["emit"]["changed"]
    general = build("-O2", "--general")
    assert general["stages"]["lower"]["changed"] == ["convention"]
    saved = build("-O2", "--general", "--save-temps")
    assert "save_temps" in saved["request_changes"]
    assert all(not v["changed"] for v in saved["stages"].values())
    native = build("-O2", "--general", "--backend", "native-stack")
    assert not native["stages"]["lower"]["changed"]
    scan = build("-O2", "--general", "--backend", "native-scan")
    assert scan["stages"]["emit"]["changed"] == ["backend"]
    split = build("-O2", "--general", "--backend", "native-scan", "--reuse-objects", root / "objects")
    assert split["stages"]["emit"]["changed"] == ["object_policy"]
    assert not split["stages"]["lower"]["changed"]
    wasm = build("--backend", "wasm", expected=None)
    assert "link" not in wasm["stages"]
    assert wasm["stages"]["lower"]["inputs"]["convention"] == "bounded"

    if cross_runtime:
        host = build()
        triple = "x86_64-linux-gnu"
        foreign = build("--target", triple, expected=None, PRISM_RUNTIME=str(cross_runtime))
        assert (root / "program").read_bytes()[:4] == b"\x7fELF"
        assert host["stages"]["emit"]["id"] == foreign["stages"]["emit"]["id"]
        link = foreign["stages"]["link"]["inputs"]
        assert link["target"] == triple and link["runtime"] and link["libm"]
        assert link["driver_flags"][:2] == ["cc", "-target"]

    before = history.read_bytes()
    isolated = build("--no-compiler-cache")
    assert isolated["modules"]["Leaf"]["reason"] == "first observation"
    assert history.read_bytes() == before
    leaf.write_text("fn broken(\n")
    failed = subprocess.run([driver, "build", "--explain-cache", "Main.pr"],
                            cwd=root, env=env, capture_output=True, timeout=120)
    assert failed.returncode and history.read_bytes() == before
    leaf.write_text(original)
    history.write_bytes(b"\xff")
    assert build()["modules"]["Leaf"]["reason"] == "first observation"

    program = main.read_text()
    main.write_text("fn main() = println(42)\n")
    assert build()["removed_modules"] == ["Leaf"]
    main.write_text(program)

    # An imported manifest helper can change without touching prism.pr.
    helper = root / "Metadata.pr"
    helper.write_text('pub fn label() = "app"\n')
    (root / "prism.pr").write_text("import Metadata (label)\n" +
                                   (MANIFEST % "").replace('"app"', 'label()'))
    packaged = build()
    assert packaged["stages"]["resolve"]["inputs"]["packages"]
    helper.write_text('pub fn label() = "app2"\n')
    assert "packages" in build()["stages"]["resolve"]["changed"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("--cross-runtime", type=Path,
                        help="also test a runtime directory containing x86_64-linux-gnu")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exercise(args.image.resolve(), Path(tmp), args.cross_runtime and args.cross_runtime.resolve())
    print("Build inputs and isolated history passed")
