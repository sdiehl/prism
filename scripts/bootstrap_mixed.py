"""Build a syntax worker with its own lexer and layout, under Rust verification."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

import bootstrap_shadow as shadow
import lexperf as lex

ROOT = Path("target/bootstrap-mixed")
RECEIPT = ROOT / "build.json"
RESULT = ROOT / "comparison.json"
FIRST = ROOT / "initial"
REBUILT = ROOT / "rebuilt"
LLVM = ROOT / "worker.ll"


def inputs():
    return dict(
        compiler=lex.file_identity(shadow.CLI),
        sources=list(map(lex.file_identity, shadow.SELF)),
        stdlib=lex.bytes_identity(shadow.dump("stdlib-hash", shadow.SOURCE), "stdlib"),
        schemas=[
            json.loads(shadow.dump(phase, shadow.SOURCE))["schema"]
            for phase in shadow.PHASES
        ],
    )


def exercise(binary, schemas, *, capture=False):
    with tempfile.TemporaryDirectory() as tmp:
        return shadow.session(
            binary,
            lex.file_identity(binary),
            shadow.SELF if capture else reversed(shadow.SELF),
            schemas,
            Path(tmp),
            streams=ROOT if capture else None,
        )


def artifacts():
    return [lex.file_identity(path) for path in (FIRST, REBUILT, LLVM)]


def build():
    ROOT.mkdir(parents=True, exist_ok=True)
    RECEIPT.unlink(missing_ok=True)
    RESULT.unlink(missing_ok=True)
    pinned = inputs()
    subprocess.run([shadow.CLI, shadow.SOURCE, "-o", FIRST], check=True)
    first = exercise(FIRST, pinned["schemas"], capture=True)
    for path in (LLVM, REBUILT):
        path.unlink(missing_ok=True)
    subprocess.run(
        [
            "cargo",
            "test",
            "--release",
            "-p",
            "prism-compiler",
            "--lib",
            "rebuild_syntax_worker",
            "--",
            "--ignored",
        ],
        env={**os.environ, "RUST_MIN_STACK": str(64 * 1024 * 1024)},
        check=True,
    )
    if inputs() != pinned:
        raise ValueError("build inputs changed")
    receipt = dict(inputs=pinned, artifacts=artifacts(), initial=first)
    RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n")
    print("Verified mixed LLVM and rebuilt the syntax worker.")


def compare():
    RESULT.unlink(missing_ok=True)
    receipt = json.loads(RECEIPT.read_text())
    if receipt["inputs"] != inputs() or receipt["artifacts"] != artifacts():
        raise ValueError("stale mixed build, rerun just bootstrap-build")
    rebuilt = exercise(REBUILT, receipt["inputs"]["schemas"])

    def identities(run):
        return sorted(
            (r["source"]["path"], r["phase"], r["artifact"]["sha256"])
            for r in run["rows"]
        )

    if identities(receipt["initial"]) != identities(rebuilt):
        raise ValueError("different syntax after rebuilding")
    RESULT.write_text(json.dumps(dict(**receipt, rebuilt=rebuilt), indent=2) + "\n")
    print("Both workers agree with Rust on", len(rebuilt["rows"]), "artifacts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "compare"))
    os.chdir(lex.ROOT)
    os.environ["PRISM_COMPILER_CACHE"] = "0"
    if parser.parse_args().action == "build":
        build()
    else:
        compare()
