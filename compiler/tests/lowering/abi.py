"""Differential check only. No reference tables are written into the compiler."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "scripts"))
from build import COMPILER, ROOT


def compare(expected, actual, path=""):
    if isinstance(expected, dict) and isinstance(actual, dict):
        for key in sorted(expected.keys() | actual.keys()):
            if key not in expected or key not in actual:
                raise ValueError(f"{path}/{key}: missing or unexpected entry")
            compare(expected[key], actual[key], f"{path}/{key}")
    elif type(expected) is not type(actual) or expected != actual:
        raise ValueError(f"{path}: Rust {expected!r}, Prism {actual!r}")


def check():
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        shutil.copytree(ROOT / "src", work, dirs_exist_ok=True)
        shutil.copyfile(ROOT / "tests/backend/CheckABI.pr", work / "CheckABI.pr")
        stub = work / "Empty.pr"
        stub.write_text("fn main() = ()\n")
        raw = json.loads(subprocess.check_output(
            [COMPILER, "dump", "post-effect-json", stub, "-O", "0"]))
        probe = work / "check"
        subprocess.run([COMPILER, work / "CheckABI.pr", "-o", probe], check=True)
        actual = json.loads(subprocess.check_output([probe]))
        compare({k: raw[k] for k in ("abi", "math", "builtins")}, actual)
        print(f"ABI matched {len(actual['abi']['runtime'])} symbols, "
              f"{len(actual['builtins'])} builtins and {len(actual['math'])} math mappings")


if __name__ == "__main__":
    check()
