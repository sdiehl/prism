"""Differential check only. No reference tables are written into the compiler."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "scripts"))
from build import COMPILER, ROOT, stage_reference


def compare(expected, actual, path=""):
    if isinstance(expected, dict) and isinstance(actual, dict):
        for key in sorted(expected.keys() | actual.keys()):
            if key not in expected or key not in actual:
                raise ValueError(f"{path}/{key}: missing or unexpected entry")
            compare(expected[key], actual[key], f"{path}/{key}")
    elif type(expected) is not type(actual) or expected != actual:
        raise ValueError(f"{path}: Rust {expected!r}, Prism {actual!r}")


# The legacy emitter accepts v39 program bodies but the current layout.
# Pin BOTH complete tables before adapting a capture. v45 changed word
# narrowing and ownership, and added runtime calls. Never infer a new ABI
# from whichever differences happen to be present in the current build.
REFERENCE = "6628fa51c178f6e36cc309d3365adbe912ba918878297b75a103da86c199b0be"
CURRENT = "c32c8950d4949823e5fb31d37603daa764bee79244eae870b73c93c9bf7fe9fa"


def layout(document):
    return {k: document[k] for k in ("abi", "math", "builtins")}


def require_layout(table, expected):
    digest = sha256(json.dumps(table, sort_keys=True).encode()).hexdigest()
    if digest != expected:
        raise ValueError(f"unreviewed ABI {digest}, expected {expected}")


def adapt(data, current):
    doc = json.loads(data)
    require_layout(layout(doc), REFERENCE)
    require_layout(current, CURRENT)
    doc.update(current)
    return json.dumps(doc, separators=(",", ":")).encode()


def check():
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        stage_reference(work)
        shutil.copyfile(ROOT / "tests/backend/CheckABI.pr", work / "CheckABI.pr")
        stub = work / "Empty.pr"
        stub.write_text("fn main() = ()\n")
        raw = json.loads(subprocess.check_output(
            [COMPILER, "dump", "post-effect-json", stub, "-O", "0"]))
        probe = work / "check"
        subprocess.run([COMPILER, work / "CheckABI.pr", "-o", probe], check=True)
        actual = json.loads(subprocess.check_output([probe]))
        require_layout(layout(raw), REFERENCE)
        require_layout(actual, CURRENT)
        compare(raw["math"], actual["math"])
        compare({k: v for k, v in raw["abi"].items() if k != "runtime"},
                {k: v for k, v in actual["abi"].items() if k != "runtime"})
        for name in raw["abi"]["runtime"].keys() & actual["abi"]["runtime"].keys():
            compare(raw["abi"]["runtime"][name], actual["abi"]["runtime"][name], name)
        print(f"Verified v39 and current layouts. Current ABI has {len(actual['abi']['runtime'])} symbols, "
              f"{len(actual['builtins'])} builtins and {len(actual['math'])} math mappings")
        return actual


if __name__ == "__main__":
    check()
