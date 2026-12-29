"""Compare an installed candidate or recover one offline from a pinned release."""
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
from time import monotonic

from rebuild import digest, tree_digest
from successor import predecessor_driver

ROOT = Path(__file__).resolve().parents[1]


def pin(file, wanted):
    found = digest(file)
    if found != wanted:
        raise ValueError(f"unexpected SHA-256 for {file}: {found}")
    return found


def candidate_id(image):
    driver, unified = predecessor_driver(image)
    return digest(driver) if unified else tree_digest(image)


def qualify(root, sha256, out, candidate=None):
    driver, unified = predecessor_driver(root)
    if not unified:
        raise ValueError("use the approved single executable for recovery")
    pin(driver, sha256)
    out.mkdir(parents=True)
    previous = out / "previous"
    (previous / "bin").mkdir(parents=True)
    binary = previous / "bin/prism"
    shutil.copy2(driver, binary)
    pin(binary, sha256)
    env = {k: v for k, v in os.environ.items()
           if not k.startswith("PRISM_") or k == "PRISM_CC"}
    env.update(HOME=str(out), PYTHONDONTWRITEBYTECODE="1", PYTHONOPTIMIZE="", PYTHONUNBUFFERED="1")
    receipt = dict(schema="prism.reuse-qualification/1", host=f"{platform.system()}-{platform.machine()}-{platform.release()}",
                   root=sha256, mode="comparison" if candidate else "recovery",
                   status="incomplete", checks=[])

    def save():
        tmp = out / "receipt.tmp"
        tmp.write_text(json.dumps(receipt, indent=2) + "\n")
        tmp.replace(out / "receipt.json")

    def run(name, *args, cwd=ROOT):
        row = dict(name=name, command=list(map(str, args)), cwd=str(cwd))
        receipt["checks"].append(row)
        save()
        log = out / f"{name}.log"
        print(name, flush=True)
        start = monotonic()
        with log.open("wb") as output:
            proc = subprocess.run(args, cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT)
        row.update(status=proc.returncode, seconds=monotonic() - start, log=digest(log))
        save()
        if proc.returncode:
            raise SystemExit(f"{name} failed, see {log}")

    image = candidate or out / "image"
    if not candidate:
        archive = out / "compiler.tar.gz"
        run("archive", "scripts/release-source.sh", archive)
        receipt["archive"] = digest(archive)
        run("recover", "scripts/offline-build.sh", archive, previous, image)
        build = json.loads((image / "build.json").read_text())
        if build["previous"] != tree_digest(previous) or build["tools"] != tree_digest(image / "bin"):
            raise ValueError("recovered toolchain does not match the build receipt")
    receipt["candidate"] = candidate_id(image)
    tests = ["cache_safety", "checked_import", "native_objects", "owned_groups", "invalidation"]
    receipt["oracles"] = {t: digest(ROOT / "tests" / f"{t}.py") for t in tests}
    py = sys.executable
    run("safety", py, "tests/cache_safety.py", image)
    run("imports", py, "tests/checked_import.py", image)
    run("objects", py, "tests/native_objects.py", image)
    run("groups", py, "tests/owned_groups.py", image)
    run("histories", py, "tests/invalidation.py", image, "--output", out / "witnesses",
        "--compare", previous)
    if not candidate:
        frozen = out / "frozen"
        with tarfile.open(archive) as tar:
            tar.extractall(frozen, filter="data")
        run("fixed", py, "scripts/qualify_successor.py", image, out / "stages",
            cwd=frozen / "prism-in-prism")
        run("offline", py, "tests/offline.py", archive, image)
        pin(archive, receipt["archive"])
    pin(binary, sha256)
    if candidate_id(image) != receipt["candidate"]:
        raise ValueError("candidate changed during qualification")
    for name, expected in receipt["oracles"].items():
        pin(ROOT / "tests" / f"{name}.py", expected)
    receipt["status"] = "passed"
    save()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("sha256", help="approved SHA-256 of the previous release executable")
    parser.add_argument("output", type=Path)
    parser.add_argument("--candidate", type=Path, help="comparison only, skip recovery and fixed points")
    args = parser.parse_args()
    qualify(args.root.resolve(), args.sha256, args.output.resolve(),
            args.candidate.resolve() if args.candidate else None)
