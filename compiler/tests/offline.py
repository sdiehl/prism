"""Exercise an installed image twice outside the checkout with only native tools."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def trial(work, source, image, full):
    work.mkdir()
    subprocess.run(["tar", "-xzf", source, "-C", work], check=True)
    project = work / "prism-in-prism"
    tools = work / "tools"
    tools.mkdir()
    for name in ("clang", "ld", "as", "xcrun", "dsymutil"):
        path = shutil.which(name)
        if path:
            (tools / name).symlink_to(path)
    env = dict(HOME=str(work), TMPDIR=str(work), PATH=str(tools), LC_ALL="C", TZ="UTC")

    def run(*args, reject=False, timeout=1500):
        result = subprocess.run([image / "bin/prism", *args], cwd=project, env=env,
                                capture_output=True, timeout=timeout)
        print(*args, result.returncode, result.stderr.decode(errors="replace")[-900:], flush=True)
        if bool(result.returncode) != reject:
            raise AssertionError((args, result.stdout[-500:], result.stderr[-1000:]))
        return result

    if full:
        # Apply the same per-module stress budgets and case inventory as
        # the installed runner gate. Only native tools are on the child PATH.
        subprocess.run([sys.executable, "scripts/successor_tests.py",
                        image / "bin/prism", "1", "1", "--batch-size", "12"],
                       cwd=project, env=env, check=True, timeout=1500)
        stamp = project / "src/Stage0.pr"
        original = stamp.read_bytes()
        for value in (b'"offline-edit"', b"unknown_offline_name", None):
            stamp.write_bytes(original if value is None else
                              original.rsplit(b"=", 1)[0] + b"= " + value + b"\n")
            exe = work / ("edited" if value else "restored")
            if exe.exists():
                exe.unlink()
            result = run("build", "src/Compiler.pr", "--backend-opt", "0", "-o", exe,
                         reject=value == b"unknown_offline_name")
            if result.returncode:
                assert b"unknown_offline_name" in result.stderr and not exe.exists()
            else:
                expected = b"offline-edit" if value else (project / "compiler-version").read_bytes().strip()
                assert subprocess.check_output([exe, "--version"], env=env).strip() == b"prism " + expected
    # Allow one build budget per compiler generation on shared runners.
    run("bootstrap", timeout=2 * 1500)
    stage, = (project / "target").glob("prism-bootstrap.*/stage3")
    return {name + suffix: hashlib.sha256((stage / (name + suffix)).read_bytes()).hexdigest()
            for name in ("frontend", "compiler") for suffix in (".core", ".lowered", ".ll", "")}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("image", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        a, b = [trial(Path(tmp) / name, args.archive.resolve(), args.image.resolve(), name == "a")
                for name in ("a", "b")]
        for artifact in a:
            print(artifact, a[artifact], flush=True)
            if a[artifact] != b[artifact]:
                raise SystemExit(f"cross-directory mismatch in {artifact}: {b[artifact]}")
