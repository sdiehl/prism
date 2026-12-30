"""Replay only the two public group proposals, preserving the sandbox and oracle."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile
from time import monotonic

from build_inputs import BUNDLE, MODES, capture, pins, tree_digest
import group_search as search
from candidate import Check, execute, write


def proposals():
    ordered = [search.enumeration()[0], *json.loads((BUNDLE / "proposals.json").read_text())]
    if ordered != [[0, 0, 0], [0, 0, 1]]:
        raise ValueError("unexpected Sugarplum proposal sequence")
    return ordered


def trial(driver, cc, dest, labels, mode, work):
    dest.mkdir(parents=True)
    wrapper = capture(work / "capture", cc)
    env = dict(PATH=os.environ["PATH"], HOME=str(work), TMPDIR=str(work),
               PRISM_CC=str(wrapper), CC_REPORT=str(work / "clang.csv"))
    pinned = {}
    deadline = monotonic() + search.SECONDS
    for edit, expected in search.edits(work / "src"):
        source = tree_digest(work / "src")
        for i, files in enumerate(search.groups(labels)):
            directory = dest / f"{edit}-{i}"
            directory.mkdir()
            cache = "cache" if mode != "clean" else f"cache-{edit}-{i}"
            (work / "files").write_text("".join(f"{f}\n" for f in files))
            args = ("/usr/bin/sandbox-exec", "-D", f"WORK={work}", "-p", search.SANDBOX,
                    str(driver), "test", "--show-output", "--batch-size", str(len(files)),
                    "--files-from", "files", "--reuse-tests", cache)
            log = directory / "test.log"
            result = execute(Check(edit, args), work, env, log, deadline - monotonic(),
                             memory_limit=search.MEMORY)
            hit = mode != "clean" and (
                edit == "repeat" or edit in ("private", "revert") and files == ["src/Pair.pr"]
                or edit == "coordinated" and "src/Pair.pr" not in files)
            text = log.read_text()
            if result["status"] != "pass" or not search.check_output(text, files, expected, hit):
                raise ValueError((directory, text))
            key, = [line.split()[3] for line in text.splitlines() if line.startswith("test executable ")]
            captured = work / "input.ll"
            if hit:
                if captured.exists() or key not in pinned:
                    raise ValueError("test executable and retained IR disagree")
                os.link(pinned[key], directory / "input.ll")
            else:
                pinned[key] = directory / "input.ll"
                shutil.move(captured, pinned[key])
            write(directory / "result.json", dict(mode=mode, edit=edit, files=files, source=source,
                  ok=True, stdout=[expected[search.MODULES.index(Path(f).stem)] for f in files],
                  receipt="hit" if hit else "miss", seconds=result["seconds"]))


def run(driver, output, cc):
    output.mkdir()
    inputs = pins(driver, cc)
    names = []
    for labels in proposals():
        name = "group-" + "".join(map(str, labels))
        names.append(name)
        for mode in MODES:
            print(name, mode, flush=True)
            with tempfile.TemporaryDirectory() as tmp:
                trial(driver, cc, output / name / mode, labels, mode, Path(tmp).resolve())
    if inputs != pins(driver, cc):
        raise ValueError("changed build inputs")
    write(output / "pins.json", dict(inputs=inputs, names=names))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cc", default=shutil.which("clang"), type=Path)
    args = parser.parse_args()
    run(args.driver.resolve(), args.output.resolve(), args.cc.resolve())
