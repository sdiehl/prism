"""Build from a changed offline library, then reproduce its root with the successor."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def exercise(previous, distribution, work):
    source = work / "source"
    for name in ("lib", "runtime", "packages"):
        shutil.copytree(distribution / name, source / name)
    shutil.copyfile(distribution / "LICENSE", source / "LICENSE")
    with (source / "lib/prelude.pr").open("a") as prelude:
        prelude.write("\nfn seed_probe(n : Int) = n + 23\n")

    # No lock, old bundles, seed archive or unaddressed groups in the checkout.
    checkout = work / "compiler"
    for name in ("scripts", "src", "terminal", "vendor/linenoise"):
        shutil.copytree(ROOT / name, checkout / name, ignore=shutil.ignore_patterns("__pycache__"))
    for name in ("prism.pr", "prism-version", "compiler-version"):
        shutil.copyfile(ROOT / name, checkout / name)
    for name in ("vendor/int_to_float.inc", "vendor/prism_runtime.wasm"):
        shutil.copyfile(ROOT / name, checkout / name)
    image = work / "image"
    subprocess.run([sys.executable, "scripts/successor.py", "build", previous,
                    image, "--source", source], cwd=checkout, check=True)
    verify(image, source, work)


def verify(image, source, work):
    receipt = json.loads((image / "build.json").read_text())
    assert receipt["library"] == "prism.checked-library/2" and "groups" not in receipt
    driver = image / "bin/prism"
    program = work / "Example.pr"
    program.write_text("fn main() = println(seed_probe(19))\n")
    subprocess.run([driver, "build", program, "-o", work / "example"], cwd=work, check=True)
    assert subprocess.check_output([work / "example"], cwd=work) == b"42\n"
    refusal = subprocess.run([driver, "store", "namespace", program], cwd=work, capture_output=True)
    assert refusal.returncode and b"unsupported semantic prelude" in refusal.stderr + refusal.stdout
    produced = subprocess.check_output([driver, "store", "produce", work / "objects", program],
                                       cwd=work, text=True).strip()
    assert (Path(produced) / "VERSION").read_text() == "prism.core-store/1\n"
    migration = (image / "library.migration").read_bytes()
    assert sha256(migration).hexdigest() == receipt["migration"]
    header, *rows = migration.decode().splitlines()
    assert header.split("\t")[-1] == receipt["abi"]
    assert len(rows) == 302 and all(r.endswith("\tsame-scheme") for r in rows)
    rebuilt = work / "regenerated"
    subprocess.run([sys.executable, ROOT / "scripts/inputs.py", driver, source,
                    rebuilt, "--independent"], cwd=work, check=True)
    for name in ("library.abi", "library.index", "library.migration"):
        assert (rebuilt / name).read_bytes() == (image / name).read_bytes(), name
    assert sha256((rebuilt / "prism.lock").read_bytes()).hexdigest() == receipt["lock"]
    assert sorted(sha256(p.read_bytes()).hexdigest() for p in rebuilt.glob("*.bundle")) == sorted(
        receipt["packages"].values())
    print("Reproduced changed library and package pins from installed successor")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path)
    parser.add_argument("distribution", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exercise(args.previous.resolve(), args.distribution.resolve(), Path(tmp))
