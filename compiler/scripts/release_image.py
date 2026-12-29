"""Stage a stripped, relocatable image from a verified LLVM fixed point."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import single_binary
import semantic_prelude
from seed import RELEASE, RELEASE_ROOT, checked

from frozen_stage import seat
from qualify_successor import verify
from rebuild import digest, tree_digest


def symbols(path):
    lines = subprocess.check_output(["nm", "-g", path], text=True).splitlines()
    return {parts[-1].lstrip("_") for line in lines if len(parts := line.split()) == 3
            and parts[-1].lstrip("_").startswith("prism_")}


def check_link(stage, cc, work):
    """Link the actual fixture again without section GC as a negative control."""
    full, trimmed = work / "untrimmed", stage / "choice"
    runtime = stage / "runtime"
    subprocess.run([cc, "-Wno-override-module", "-O2", stage / "choice.ll",
                    runtime / "libprism_rt.a", runtime / "libprism_libm.a",
                    "-lm", "-pthread", "-o", full], check=True)
    for exe in (full, trimmed):
        if subprocess.check_output([exe], timeout=30) != b"[2, 1]\n":
            raise ValueError("link control changed multishot execution")
    removed = symbols(full) - symbols(trimmed)
    if not removed or trimmed.stat().st_size >= full.stat().st_size:
        raise ValueError("no evidence of dead section elimination")
    return dict(full=full.stat().st_size, linked=trimmed.stat().st_size,
                removed_symbols=sorted(removed))


def inputs(root):
    report = json.loads((root / "qualification.json").read_text())
    if report["backend_opt"] != 2 or "sha256" not in report["levels"].get("2", {}):
        raise ValueError("need a passing O2 LLVM qualification at backend O2")
    for name in ("image", "inputs"):
        if tree_digest(root / name) != report[name]:
            raise ValueError(f"changed qualification {name}")
    work = root / "O2"
    log = work / "bootstrap.log"
    hashes = verify(work / "project", log, 0)
    if hashes != report["levels"]["2"]["sha256"]:
        raise ValueError("fixed point changed after qualification")
    directory, = [line.removeprefix("bootstrap artifacts ") for line in log.read_text().splitlines()
                  if line.startswith("bootstrap artifacts ")]
    return report, [seat(Path(directory) / name) for name in ("stage2", "stage3")]


def release(root, output):
    report, stages = inputs(root)
    if output.exists() or output.is_relative_to(root):
        raise ValueError("use a fresh destination outside the qualification")
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=output.parent) as tmp:
        work = Path(tmp)
        result = work / "release"
        image = result / "image"
        tools = image / "bin"
        tools.mkdir(parents=True)
        archive = result / "symbols"
        archive.mkdir()
        links = check_link(stages[0], report["cc"], work)
        # Use the qualified split compiler to seed the single-file fixed point.
        seed = work / "seed"
        shutil.copytree(root / "image", seed)
        semantic_prelude.require_library(seed / "lib", release=True)
        checked(seed / "lib/compiler.lock", RELEASE["prism.lock"])
        for name in ("frontend", "compiler"):
            shutil.copy2(stages[0] / name, seed / "bin" / name)
        previous = seed / "bin/prism"
        # A copied unified predecessor would ignore the qualified pair next
        # to it. Drive that pair through the frozen bootstrap launcher.
        launcher = root / "inputs/scripts/prism"
        if launcher.is_file():
            shutil.copy2(launcher, previous)
        binaries = []
        for stage in ("unified1", "stage-two", "independent-third-stage"):
            previous = single_binary.build(root / "inputs", seed, work / stage,
                                           previous, report["cc"])
            binaries.append(previous)
        second, third = binaries[1:]
        if digest(second) != digest(third):
            raise ValueError("unified executable diverged before stripping")
        shutil.copy2(second, archive / "prism")
        for binary in (second, third):
            single_binary.strip(binary)
        if digest(second) != digest(third):
            raise ValueError("unified executable diverged after stripping")
        shutil.copy2(second, tools / "prism")
        sizes = dict(prism=dict(unstripped=(archive / "prism").stat().st_size,
                                unstripped_sha256=digest(archive / "prism"),
                                stripped=second.stat().st_size, sha256=digest(second)))
        env = dict(PATH=os.environ["PATH"], HOME=str(work), PRISM_CC=report["cc"])
        driver = tools / "prism"
        version = subprocess.check_output([driver, "--version"], text=True, env=env)
        if version != f"prism {report['version']}\n":
            raise ValueError(version)
        smoke = work / "smoke"
        shutil.copytree(root / "inputs", smoke)
        subprocess.run([driver, "bootstrap", "--smoke", "--backend", "llvm",
                        "--opt", "2", "--backend-opt", "2"], check=True,
                       cwd=smoke, env=env, timeout=180)
        receipt = dict(compiler=report["version"], stdlib=RELEASE_ROOT, core_opt=2, backend_opt=2, backend="llvm",
                       inputs=report["inputs"], predecessor=report["image"], tools=tree_digest(tools),
                       fixed_point=report["levels"]["2"]["sha256"], sections=links, sizes=sizes)
        (image / "build.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        result.rename(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("qualification", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    release(args.qualification.resolve(strict=True), args.output.resolve())
