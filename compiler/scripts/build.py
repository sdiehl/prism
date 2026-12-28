"""Build the frontend and the native driver with the reference compiler."""
from pathlib import Path
import seed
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


def build():
    """Build each unit where it stands: the manifest names what it imports."""
    seed.verify(COMPILER)
    OUT.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=OUT) as folder:
        units = [("Driver.pr", DRIVER), ("Main.pr", FRONT)]
        for source, output in units:
            subprocess.run([COMPILER, ROOT / "src" / source, "-o", Path(folder) / output.name],
                           cwd=OUT, env={**os.environ, "PRISM_SCC_BACKEND": "1"}, check=True)
        # Keep the previous matching pair intact if either compilation fails.
        for _, output in units:
            (Path(folder) / output.name).replace(output)


if __name__ == "__main__":
    build()
