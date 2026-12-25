"""Build the compiler components with a pinned previous release in a clean directory."""

import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

import lexperf as lex

VERSION = "0.31.0"
REVISION = "e23401d14c84b6bb045319727e0a8debf8703dfc"
TARGET = lex.ROOT / "target/bootstrap-previous"
REPORT = TARGET / "compatibility.json"
COMPONENTS = ("syntax_worker", "Bootstrap", "coreprobe")
SOLVER = Path("packages/tc/src/Tc.pr")
# Only the pinned prelude lacks traverse_children.
PLATE_ADAPTER = Path("benches/compat/PlateTraverse.pr.in")
ADAPTER_MODULE = PLATE_ADAPTER.with_suffix("")
SOURCES = (
    Path("benches/syntax_worker.pr"),
    Path("benches/coreprobe.pr"),
    Path("benches/compat/ProbeWord.pr"),
    Path("packages/tc/src/Bootstrap.pr"),
    SOLVER,
    PLATE_ADAPTER,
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
    # The pinned build script embeds its extraction directory with env!.
    # Archive mtimes let Cargo reuse a script pointing at a deleted checkout.
    (root / "crates/prism-compiler/build.rs").touch()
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


def adapt_solver(path):
    """Keep the solver body intact and supply its visitor through v0.31 Plate."""
    source = path.read_text()
    clause = "  deriving (Eq, Show, Traverse)"
    if source.count(clause) != 1:
        raise ValueError("review the VTy derivation for the pinned compiler")
    adapted = source.replace(clause, "  deriving (Eq, Show, Plate)")
    adapter = f"import {ADAPTER_MODULE.stem} (traverse_children)"
    path.write_text(f"{adapter}\n{adapted}")
    return lex.bytes_identity(path.read_bytes(), path.name)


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
        # The pinned Data.Char predates the stack certificates used by Syntax.Lex.
        char = syntax.parent / "Data/Char.pr"
        paths = [*SOURCES, char, *sorted(syntax.rglob("*.pr"))]
        inputs = list(map(lex.file_identity, paths))
        for path in paths:
            dest = src / (
                path.relative_to(syntax.parent) if syntax.parent in path.parents else path.name
            )
            if path == PLATE_ADAPTER:
                dest = src / ADAPTER_MODULE.name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest)
        print("Using the Plate adapter for VTy in the temporary solver", flush=True)
        solver = adapt_solver(src / SOLVER.name)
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
            compatibility=dict(adapter=str(PLATE_ADAPTER), solver=solver),
            components=outputs,
            frame=lex.file_identity(frame) | {"path": "frame"},
        )
        REPORT.write_text(json.dumps(receipt, indent=2) + "\n")
    print("Previous-release build passed.", REPORT)


if __name__ == "__main__":
    check()
