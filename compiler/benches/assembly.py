"""Measure the two compiler units from identical sources with either pinned seed.

The clock excludes common runtime preparation and the installed smoke test.
Keep both logs and validate the resulting tool pair before comparing costs.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
from tempfile import TemporaryDirectory

from scoreboard import COMPILER, ROOT, digest, files, measure, phase_times, prepare, verify
from successor import source_version, stamp


def exercise(image, env, work, version):
    driver = image / "bin/prism"

    def run(*args):
        return subprocess.check_output(args, cwd=work, env=env, timeout=120)

    if run(driver, "--version") != f"prism {version}\n".encode():
        raise ValueError("unexpected assembled version")
    probe = work / "smoke"
    shutil.copytree(ROOT / "benches/small", probe)
    run(driver, "build", probe / "src/Main.pr", "-O", "1", "--backend-opt", "0",
        "-o", probe / "app")
    if run(probe / "app") != b"23998977\n":
        raise ValueError("wrong answer from assembled compiler")


def trial(seed, previous, image, project, dest, flags, version):
    dest.mkdir()
    driver = previous / "bin/prism" if seed == "prism" else COMPILER
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        shutil.copytree(project, work / "project")
        installed = work / "image"
        for folder in ("lib", "runtime"):
            shutil.copytree(image / folder, installed / folder)
        tools = installed / "bin"
        tools.mkdir()
        shutil.copy2(ROOT / "scripts/prism", tools)
        env = dict(HOME=tmp, TMPDIR=tmp, LC_ALL="C", TZ="UTC", PATH=os.environ["PATH"],
                   PRISM_CC=shutil.which(os.environ.get("PRISM_CC", "clang")))
        cold = dict(env, PRISM_COMPILER_CACHE="0", PRISM_SCC_BACKEND="1", PRISM_TIME_COMPILE="1")
        rows = {}
        for name, unit in (("frontend", "Main"), ("compiler", "Compiler")):
            out = tools / name
            argv = [driver, *(["build"] if seed == "prism" else []),
                    f"src/{unit}.pr", *flags, "-o", out]
            row = measure(argv, work / "project", cold, dest, name, timeout=2400)
            rows[name] = dict(row, size=out.stat().st_size, digest=digest(out))
            if seed == "rust":
                rows[name]["phases_ms"] = phase_times(dest / f"{name}.err")
            print(seed, name, row["seconds"], flush=True)
        exercise(installed, env, work, version)
        return dict(units=rows, seconds=sum(r["seconds"] for r in rows.values()),
                    cpu=sum(r["cpu"] for r in rows.values()), rss=max(r["rss"] for r in rows.values()),
                    smoke=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous", type=Path)
    cli.add_argument("image", type=Path, help="matching runtime and library payload")
    cli.add_argument("output", type=Path)
    cli.add_argument("--seed", choices=["rust", "prism"], help="time just one half")
    cli.add_argument("--runs", type=int, default=1)
    args = cli.parse_args()
    if args.runs < 1:
        cli.error("expected a positive run count")
    verify(COMPILER)
    previous, image = args.previous.resolve(), args.image.resolve()
    expected = (ROOT / "prism-version").read_text().strip()
    if subprocess.check_output([previous / "bin/prism", "--version"], text=True,
                               env={"PATH": os.environ["PATH"]}).strip() != f"prism {expected}":
        cli.error("unexpected predecessor version")
    version = source_version()
    args.output.mkdir(parents=True)
    flags = ["-O", "1", "--backend-opt", "0"]
    with TemporaryDirectory() as tmp:
        project = Path(tmp)
        prepare("compiler", project)
        stamp(project / "src/Stage0.pr")
        if (project / "src/Stage0.pr").read_bytes() != (image / "lib/packages/Stage0.pr").read_bytes():
            cli.error("image and source version stamps differ")
        report = dict(host=platform.platform(), flags=flags, reference=digest(COMPILER),
                      predecessor=files(previous), payload=files(image), source=files(project),
                      provisional=args.runs < 5 or bool(args.seed), trials=[])
        for i in range(args.runs):
            pair = {}
            report["trials"].append(pair)
            for seed in (("rust", "prism") if i % 2 == 0 else ("prism", "rust")):
                if args.seed and seed != args.seed:
                    continue
                pair[seed] = trial(seed, previous, image, project, args.output / f"{i}-{seed}",
                                   flags, version)
                (args.output / "report.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
