"""Assemble a relocatable, offline Prism toolchain using the stage-zero compiler."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from build import COMPILER, ROOT
import seed
from runtime import libraries, install_tools


def assemble(prefix):
    seed.verify(COMPILER)
    if prefix.exists():
        raise SystemExit(f"choose a new installation directory: {prefix}")
    prefix.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=prefix.parent) as tmp:
        work = Path(tmp)
        project = work / "project"
        src = project / "src"
        shutil.copytree(ROOT / "src", src)
        for name in ("prism.pr", "prism.lock"):
            shutil.copyfile(ROOT / name, project / name)
        shutil.copytree(ROOT / "vendor", project / "vendor")
        image = work / "image"
        tools = image / "bin"
        tools.mkdir(parents=True)
        shutil.copy2(ROOT / "scripts/prism", tools / "prism")
        seed.sources("lib", image / "lib")
        seed.packages(image / "lib/packages")
        shutil.copy2(src / "Stage0.pr", image / "lib/packages")
        libraries(image / "runtime")
        env = dict(os.environ, PRISM_SCC_BACKEND="1")
        for entry, name in (("Main", "frontend"), ("Compiler", "compiler")):
            subprocess.run([COMPILER, src / f"{entry}.pr", "-o", work / name],
                           cwd=work, env=env, check=True)
            (work / name).rename(tools / name)
        install_tools(image, src, env)
        image.rename(prefix)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    args = parser.parse_args()
    assemble(args.prefix.resolve())
