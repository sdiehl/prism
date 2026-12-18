"""Build the compiler components with a pinned previous release in a clean directory."""

import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

import lexperf as lex

VERSION = "0.28.0"
REVISION = "4a59fd572eea6224347f375c9171fd22554ee61d"
TARGET = lex.ROOT / "target/bootstrap-previous"
REPORT = TARGET / "compatibility.json"
COMPONENTS = ("syntax_worker", "Bootstrap", "coreprobe")
SOURCES = (
    Path("benches/syntax_worker.pr"),
    Path("benches/coreprobe.pr"),
    Path("benches/compat/ProbeWord.pr"),
    Path("packages/tc/src/Bootstrap.pr"),
    Path("packages/tc/src/Tc.pr"),
)
BUILD_TIMEOUT = 900


def run(command, cwd):
    result = subprocess.run(
        command, cwd=cwd, capture_output=True, timeout=BUILD_TIMEOUT
    )
    if result.returncode:
        raise SystemExit(
            result.stderr.decode(errors="replace")
            or result.stdout.decode(errors="replace")
        )
    return result.stdout


def compiler(tmp):
    tag = f"refs/tags/v{VERSION}^{{commit}}"
    if (
        run(["git", "show", "-s", "--format=%H", tag], lex.ROOT).decode().strip()
        != REVISION
    ):
        raise SystemExit("previous compiler tag does not match the pinned commit")
    archive = tmp / "release.tar"
    run(["git", "archive", "-o", archive, REVISION], lex.ROOT)
    root = tmp / "release"
    root.mkdir()
    run(["tar", "-xf", archive, "-C", root], tmp)
    print("Building pinned Prism", VERSION, flush=True)
    run(
        [
            "cargo",
            "build",
            "--locked",
            "--release",
            "--bin",
            "prism",
            "--target-dir",
            TARGET,
        ],
        root,
    )
    cli = TARGET / "release/prism"
    if run([cli, "--version"], root).decode().strip() != f"prism {VERSION}":
        raise ValueError("wrong compiler version")
    return cli


def check():
    os.chdir(lex.ROOT)
    for key in list(os.environ):
        if key.startswith("PRISM_"):
            del os.environ[key]
    os.environ["PRISM_COMPILER_CACHE"] = "0"
    TARGET.mkdir(parents=True, exist_ok=True)
    REPORT.unlink(missing_ok=True)
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        cli = compiler(tmp)
        src = tmp / "src"
        src.mkdir()
        syntax = Path("lib/std/Syntax")
        paths = [*SOURCES, *sorted(syntax.rglob("*.pr"))]
        inputs = list(map(lex.file_identity, paths))
        for path in paths:
            dest = src / (
                path.relative_to(syntax.parent) if syntax in path.parents else path.name
            )
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest)
        library = run([cli, "dump", "stdlib-hash", "syntax_worker.pr"], src)
        outputs = {}
        for component in COMPONENTS:
            print("Compiling", component, flush=True)
            entry = component + ".pr"
            graph = run([cli, "dump", "module-graph", entry], src)
            binary = tmp / component
            run([cli, entry, "-o", binary], src)
            outputs[component] = dict(
                modules=json.loads(graph),
                executable=lex.bytes_identity(binary.read_bytes(), component),
            )
        # A little-endian use index above 255 distinguishes the byte order.
        frame = tmp / "frame"
        used = 256
        frame.write_bytes(
            struct.pack("<II", 1, used + 1)
            + bytes([1])
            + bytes(used - 1)
            + bytes([1])
            + struct.pack("<I", used)
        )
        if run([tmp / "coreprobe", frame, "rewrite", "1"], src) != b"0\nok\n":
            raise ValueError("portable Core reader produced different edits")
        if inputs != list(map(lex.file_identity, paths)):
            raise ValueError("sources changed during compatibility build")
        receipt = dict(
            version=VERSION,
            revision=REVISION,
            compiler=lex.file_identity(cli),
            library=lex.bytes_identity(library, "stdlib"),
            sources=inputs,
            components=outputs,
            frame=lex.file_identity(frame) | {"path": "frame"},
        )
        REPORT.write_text(json.dumps(receipt, indent=2) + "\n")
    print("Previous-release build passed.", REPORT)


if __name__ == "__main__":
    check()
