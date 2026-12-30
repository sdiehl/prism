"""Capture actual LLVM from Sugarplum builds before replaying the analysis."""
import argparse
import json
from pathlib import Path
import shlex
import shutil
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[3]
BENCH = ROOT / "compiler/benches"
sys.path.insert(0, str(BENCH))
import edit_loop as edits
from rebuild import digest, tree_digest

BUNDLE = ROOT / "plans/evidence/sugarplum-replay"
MODES = ("clean", "incremental", "specialized")


def capture(path, cc):
    # Keep the compiler's exact IR. Do not recompile with different flags
    # to obtain the input of the analysis.
    path.write_text("""#!/bin/sh
set -eu
case " $* " in
  *" -x ir - "*)
    dst=$(dirname "$CC_REPORT")/input.ll
    test ! -e "$dst"
    cat > "$dst"
    exec < "$dst"
    ;;
esac
exec """ + shlex.quote(str(cc)) + ' "$@"\n')
    path.chmod(0o755)
    return path


def pins(driver, cc):
    return {str(f.name): digest(f) for f in
            [driver, cc, BENCH / "edit_loop.py", Path(__file__)]}


def sequence(driver, source, output, cc, name, mode):
    case = edits.CASES[name]
    base = output / name / mode
    base.mkdir(parents=True)
    compiler = capture(base / "capture", cc)
    warm = mode != "clean"
    for edit in edits.EDITS:
        directory = base / edit
        directory.mkdir()
        home = base / ("shared" if warm else "cold-" + edit)
        project = home / "project"
        if not warm or edit == "initial":
            home.mkdir()
            original = edits.prepare(case, source, project)
        path = project / case.edited
        if edit != "repeat":
            path.write_text(original.replace(case.before, case.after) if edit == "private" else original)
        print(name, mode, edit, flush=True)
        start = monotonic()
        row = edits.trial(case, edit, driver, home, directory, warm, compiler, reuse_core=warm)
        row.update(seconds=monotonic() - start, source=digest(path), mode=mode, edit=edit)
        edits.write_json(directory / "result.json", row)
        if not row["ok"] or not (directory / "input.ll").is_file():
            raise RuntimeError(f"invalid trial: {directory}")
        print(round(row["seconds"], 3), flush=True)


def run(driver, source, output, cc, names):
    output.mkdir()
    original = json.loads((BUNDLE / "edits.json").read_text())["pins"]
    for field, path in (("source", "src"), ("vendor", "vendor"), ("manifest", "prism.pr"),
                        ("lock", "prism.lock")):
        if tree_digest(source / path) != original[field]:
            raise ValueError(f"wrong frozen {field}")
    inputs = pins(driver, cc)
    for name in names:
        for mode in MODES:
            sequence(driver, source, output, cc, name, mode)
            if inputs != pins(driver, cc):
                raise ValueError("changed build inputs")
    edits.write_json(output / "pins.json", dict(inputs=inputs, names=names))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cc", default=shutil.which("clang"), type=Path)
    parser.add_argument("--cases", nargs="+", choices=edits.CASES, default=list(edits.CASES))
    args = parser.parse_args()
    run(args.driver.resolve(), args.source.resolve(), args.output.resolve(), args.cc.resolve(), args.cases)
