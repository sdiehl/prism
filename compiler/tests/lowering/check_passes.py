"""Run focused lowering tests with the compiler modules in scope."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "scripts"))
from build import COMPILER, ROOT


def check():
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "src"
        shutil.copytree(ROOT / "src", src)
        for test in sorted(HERE.glob("*.pr")):
            entry = src / "PassTest.pr"
            shutil.copyfile(test, entry)
            subprocess.run([COMPILER, "run", entry], check=True)


if __name__ == "__main__":
    check()
