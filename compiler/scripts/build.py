"""Build the frontend and the native driver with the reference compiler."""
from pathlib import Path
import seed
import legacy_solver
import os
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
RUST = ROOT.parent / "prism"
OUT = ROOT / "target/native"
DRIVER = OUT / "driver"
FRONT = ROOT / "target/prism-in-prism"
COMPILER = Path(shutil.which(os.environ.get("PRISM", "prism")) or "prism").resolve()


def stage(src):
    """Copy the compiler sources and the pinned packages into one directory."""
    shutil.copytree(ROOT / "src", src, dirs_exist_ok=True)
    seed.packages(src)


def stage_reference(src):
    stage(src)
    # v39 predates EDefinitionScope. Keep the AST and its exhaustive consumers
    # together as local modules for the reference compiler.
    with TemporaryDirectory(dir=src.parent) as folder:
        lib = Path(folder) / "lib"
        seed.sources("lib", lib, release=True)
        shutil.copytree(lib / "std/Syntax", src / "Syntax", dirs_exist_ok=True)
        shutil.copytree(lib / "std/Project", src / "Project", dirs_exist_ok=True)
        shutil.copyfile(lib / "std/Project.pr", src / "Project.pr")
        # The reference library predates these compiler-facing helpers.
        for module in ("Data/Dataflow.pr", "Data/List/Traversal.pr"):
            (src / module).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(lib / "std" / module, src / module)


def build():
    """Compile both units against the same staged inputs."""
    seed.verify(COMPILER)
    OUT.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=OUT) as folder:
        src = Path(folder) / "src"
        stage_reference(src)
        legacy_solver.stage(src)
        units = [("Driver.pr", DRIVER), ("Main.pr", FRONT)]
        # v39's selective effect lowering exhausts its 64 MiB entry stack
        # during Core verification. Only the reference build uses this route.
        env = {**os.environ, "PRISM_SCC_BACKEND": "1", "PRISM_EFFECT_ROUTE": "cells"}
        for source, output in units:
            subprocess.run([COMPILER, src / source, "-o", Path(folder) / output.name],
                           cwd=OUT, env=env, check=True)
        # Keep the previous matching pair intact if either compilation fails.
        for _, output in units:
            (Path(folder) / output.name).replace(output)


if __name__ == "__main__":
    build()
