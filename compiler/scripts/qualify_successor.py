"""Qualify an installed predecessor against frozen sources at each Core level."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess

from frozen_stage import seat
from native_bootstrap import CC, PHASES, ROOT, environment, link_tools
from rebuild import digest, tree_digest
from successor import stamp, predecessor_driver, pinned_resources

CHOICE = Path("tests/lowering/cases/BoxedChoice.pr")


def verify(project, log, status):
    lines = log.read_text().splitlines()
    prefix = "bootstrap artifacts "
    paths = [Path(line[len(prefix):]) for line in lines if line.startswith(prefix)]
    if status or len(paths) != 1 or lines[-1:] != ["native fixed point passed"]:
        raise ValueError(f"bootstrap failed, see {log}")
    root, = paths
    if (not root.is_absolute() or root.resolve().parent != project.resolve() / "target"
            or root.is_symlink() or not root.name.startswith("prism-bootstrap.")):
        raise ValueError("unexpected bootstrap directory")
    stages = [seat(root / name) for name in ("stage2", "stage3")]
    hashes = {}
    for unit in ("choice", "frontend", "compiler"):
        for suffix, _ in PHASES:
            key = unit + suffix
            pair = [stage / key for stage in stages]
            for path, name in zip(pair, ("stage2", "stage3")):
                if (not path.resolve().is_relative_to(root.resolve() / name)
                        or not path.is_file() or not path.stat().st_size):
                    raise ValueError(f"missing or invalid {path}")
            first = digest(pair[0])
            if pair[0].samefile(pair[1]) or first != digest(pair[1]):
                raise ValueError(f"fixed point failed for {key}")
            hashes[key] = first
    return hashes


def freeze(project):
    for name in ("src", "vendor", "terminal", "single"):
        shutil.copytree(ROOT / name, project / name)
    for name in ("prism.pr", "prism.lock", "scripts/prism", CHOICE):
        (project / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, project / name)
    return stamp(project / "src/Stage0.pr")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--levels", nargs="+", type=int, choices=range(3), default=[0, 1, 2])
    parser.add_argument("--backend-opt", type=int, choices=range(4), default=0)
    args = parser.parse_args()
    out = args.output.resolve()
    previous = args.previous.resolve(strict=True)
    cc = shutil.which(CC)
    sources = (previous, ROOT / "src", ROOT / "vendor", ROOT / "terminal", ROOT / "single")
    if not cc or any(out.is_relative_to(path) for path in sources):
        parser.error("need a C compiler and a fresh output outside copied inputs")
    driver, unified = predecessor_driver(previous)
    out.mkdir(parents=True)
    image = out / "image"
    frozen = out / "inputs"
    version = freeze(frozen)
    if unified:
        # The bootstrap command uses embedded data. Keep a separate frozen
        # copy of the pinned inputs for the subsequent release link.
        (image / "bin").mkdir(parents=True)
        shutil.copy2(driver, image / "bin/prism")
        pinned_resources(image, frozen)
    else:
        shutil.copytree(previous, image)
    tools = link_tools(out)
    rows = {}
    report = dict(version=version, image=tree_digest(image), inputs=tree_digest(frozen),
                  cc=cc, backend_opt=args.backend_opt, levels=rows)
    for level in dict.fromkeys(args.levels):
        work = out / f"O{level}"
        project = work / "project"
        shutil.copytree(frozen, project)
        if tree_digest(project) != report["inputs"]:
            raise ValueError("frozen source copy changed")
        env = environment(work, tools)
        del env["PRISM_FRONTEND"]
        env["PRISM_CC"] = str(Path(cc).absolute())
        log = work / "bootstrap.log"
        with log.open("wb") as stream:
            proc = subprocess.run([image / "bin/prism", "bootstrap", "--opt", str(level),
                                   "--backend-opt", str(args.backend_opt)], cwd=project,
                                  env=env, stdout=stream, stderr=subprocess.STDOUT)
        try:
            hashes = verify(project, log, proc.returncode)
            if tree_digest(image) != report["image"]:
                raise ValueError("predecessor changed")
            rows[level] = dict(sha256=hashes)
        except (OSError, ValueError) as error:
            rows[level] = dict(error=str(error))
        (out / "qualification.json").write_text(json.dumps(report, indent=2) + "\n")
    if any("error" in row for row in rows.values()):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
