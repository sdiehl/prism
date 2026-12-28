"""Check that the native backend reproduces the compiler byte for byte.

The working tree is copied first and everything is built from the copy, so
edits made while the check runs cannot make two generations disagree. The
stage-zero compiler or a supplied installation builds both tools from the copy. That toolchain builds
both tools through the native backend, the result builds them again, and the
objects and executables of the two generations must be identical.
"""

import argparse
import hashlib
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
TOOLS = (("Main", "frontend"), ("Compiler", "compiler"))
SKIPPED = shutil.ignore_patterns(".git", "target", "__pycache__")
DIGEST_WIDTH = 16


def toolchain(tree, prefix, seed):
    """Always compile stage one from the frozen sources, even with an installed seed."""
    if seed:
        driver = seed.resolve() / "bin/prism"
        built = prefix.parent / "primed"
        built.mkdir()
        for entry, name in TOOLS:
            subprocess.run([driver, "build", "--backend", "llvm", "--backend-opt", "0",
                            f"src/{entry}.pr", "-o", built / name], cwd=tree, check=True)
        successor(seed, built, prefix)
        return
    subprocess.run([sys.executable, tree / "scripts/distribution.py", prefix],
                   cwd=tree, check=True)


def generation(prefix, tree, out, backend):
    """Build both tools natively and keep each object beside its executable."""
    out.mkdir()
    for entry, name in TOOLS:
        subprocess.run([prefix / "bin/prism", "build", "--backend", backend,
                        "--save-temps", f"src/{entry}.pr", "-o", out / name],
                       cwd=tree, check=True)


def successor(prefix, built, target):
    """Copy a toolchain and replace its tools with freshly built ones."""
    shutil.copytree(prefix, target)
    for _, name in TOOLS:
        shutil.copy2(built / name, target / "bin" / name)


def check(work, args):
    tree = work / "tree"
    shutil.copytree(ROOT, tree, ignore=SKIPPED)
    toolchain(tree, work / "stage1", args.seed)
    generation(work / "stage1", tree, work / "first", args.backend)
    successor(work / "stage1", work / "first", work / "stage2")
    generation(work / "stage2", tree, work / "second", args.backend)
    same = True
    for _, name in TOOLS:
        for artifact in (f"{name}.o", name):
            first = (work / "first" / artifact).read_bytes()
            second = (work / "second" / artifact).read_bytes()
            verdict = "identical" if first == second else "DIFFERENT"
            same = same and first == second
            print(f"{artifact}: {verdict} "
                  f"{hashlib.sha256(first).hexdigest()[:DIGEST_WIDTH]} "
                  f"{hashlib.sha256(second).hexdigest()[:DIGEST_WIDTH]}")
    return same


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path,
                        help="a new directory to leave the copy and both generations in")
    parser.add_argument("--seed", type=Path,
                        help="use an installed Prism toolchain to build stage one")
    parser.add_argument("--backend", choices=("native", "native-scan", "native-stack"), default="native")
    args = parser.parse_args()
    if (platform.system(), platform.machine()) not in (
            ("Darwin", "arm64"), ("Linux", "aarch64"), ("Linux", "arm64"), ("Linux", "x86_64")):
        print("skipped: the native route requires macOS arm64 or Linux arm64/x86-64")
        return 0
    if not args.seed and "PRISM" not in os.environ:
        raise SystemExit("set PRISM to the stage-zero compiler")
    if args.keep:
        work = args.keep.resolve()
        work.mkdir(parents=True)
        same = check(work, args)
    else:
        with TemporaryDirectory() as tmp:
            same = check(Path(tmp), args)
    print("fixed point" if same else "the generations differ")
    return 0 if same else 1


if __name__ == "__main__":
    sys.exit(main())
