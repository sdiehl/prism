"""Move an offline installation between two real images and recover the old one."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import os
import shutil
import subprocess


def exercise(previous, successor, work, against=None):
    tools = work / "tools"
    tools.mkdir()
    for name in ("clang", "ld", "as", "xcrun", "dsymutil", "ar", "llvm-ar"):
        if path := shutil.which(name):
            (tools / name).symlink_to(path)
    env = dict(HOME=str(work), TMPDIR=str(work), PATH=str(tools), LC_ALL="C", TZ="UTC")
    active = work / "current"
    old, new = work / "previous", work / "successor"
    for src, dest in ((previous, old), (successor, new)):
        if src.is_file():
            (dest / "bin").mkdir(parents=True)
            shutil.copy2(src, dest / "bin/prism")
        else:
            shutil.copytree(src, dest)
    source = work / "Main.pr"
    source.write_text("fn main() = println(42)\n")

    def promote(image):
        link = work / ".candidate"
        link.symlink_to(image.name)
        link.replace(active)

    def run(*args, fail=False):
        result = subprocess.run([active / "bin/prism", *args], env=env, cwd=work,
                                capture_output=True, timeout=180)
        if not (0 < result.returncode < 126 if fail else result.returncode == 0):
            raise AssertionError((args, result.returncode, result.stderr[-500:]))
        return result.stdout

    def smoke(image):
        promote(image)
        assert active.resolve() == image
        assert run("--version") == subprocess.check_output([image / "bin/prism", "--version"], env=env)
        exe = work / "probe"
        exe.unlink(missing_ok=True)
        run("build", source.name, "-o", exe.name)
        assert subprocess.check_output([exe], cwd=work, env=env) == b"42\n"
        if image == new:
            sample = work / "Format.pr"
            sample.write_text("fn classify(x : Float) : Int =\n  match x of\n    1e999 => 1\n    _ => 0\n"
                              + 'fn tuple() = ("' + 'long string ' * 10 + '",)\n')
            run("fmt", sample.name)
            run("fmt", "--check", sample.name)
            assert "1e999" in sample.read_text() and ",," not in sample.read_text()
        artifact = image / "bin/compiler"
        if not artifact.is_file():
            artifact = image / "bin/prism"
        return hashlib.sha256(artifact.read_bytes()).hexdigest()

    original = smoke(old)
    current = smoke(new)
    # The published executable selects its worker role by argv[0]. Only
    # expose that role for scheme comparison, never for the install probes.
    worker = old / "bin/frontend"
    unified = not worker.exists()
    if unified:
        worker.symlink_to("prism")
    for peer in [old] + ([against] if against else []):
        report = json.loads(run("bootstrap", "check", source.name, "--against", peer, "--json"))
        assert report["ok"] and "matching inferred declarations" in report["checked"]

    # The peer checks a valid program with a different answer type. Require
    # a real disagreement rather than counting a process failure as detection.
    changed = work / "altered/Main.pr"
    changed.parent.mkdir()
    changed.write_text("fn main() = let _ = println(42) in 42\n")
    peer = work / "different/bin/frontend"
    peer.parent.mkdir(parents=True)
    peer.write_text('#!/bin/sh\nexec "$PEER" schemes --lib "$3" altered/Main.pr\n')
    peer.chmod(0o755)
    result = subprocess.run([active / "bin/prism", "bootstrap", "check", source.name,
                             "--against", peer.parent.parent, "--json"], cwd=work,
                            env=env | {"PEER": str(worker)},
                            capture_output=True, timeout=180)
    assert result.returncode == 1 and b"inferred declarations disagree" in result.stderr, result
    if unified:
        worker.unlink()
    # Keep the damaged release unavailable until the predecessor has rebuilt
    # the probe. A missing single binary must never fall back to PATH.
    component = new / ("bin/prism" if successor.is_file() else "bin/frontend")
    backup = component.with_suffix(".backup")
    component.rename(backup)
    if successor.is_file():
        try:
            run("check", "--no-cache", source.name)
        except FileNotFoundError as error:
            assert Path(error.filename) == active / "bin/prism"
        else:
            raise AssertionError("missing executable unexpectedly ran")
    else:
        run("check", "--no-cache", source.name, fail=True)
    assert smoke(old) == original
    backup.rename(component)
    assert smoke(new) == current
    print("offline install, upgrade, interrupted image recovery and rollback passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path)
    parser.add_argument("successor", type=Path)
    parser.add_argument("--against", type=Path, help="independent split image for declaration parity")
    args = parser.parse_args()
    with TemporaryDirectory() as scratch:
        exercise(args.previous.resolve(), args.successor.resolve(), Path(scratch).resolve(),
                 args.against.resolve() if args.against else None)
