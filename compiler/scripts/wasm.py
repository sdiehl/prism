"""Build the wasm64 runtime, or check that the vendored copy is current."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from build import ROOT
from runtime import stage_units
import seed

SOURCE = ROOT / "src/Runtime/wasm"
CC = os.environ.get("PRISM_WASM_CC", "clang")
LD = os.environ.get("PRISM_WASM_LD", "wasm-ld")
# Units that need processes, sockets, a file system or a terminal.
HOSTED = {"prism_fs", "prism_net", "prism_proc", "prism_store"}
HEADERS = ("ctype errno fcntl features fenv math pthread stdio stdlib "
           "string sys/wait time unistd").split()
STACK = 1 << 20


def runtime(dest):
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        root = work / "runtime"
        seed.sources("runtime", root, release=True)
        stage_units(root)
        include = work / "include"
        include.mkdir()
        for name in HEADERS:
            header = include / f"{name}.h"
            header.parent.mkdir(exist_ok=True)
            header.write_text('#include "libc.h"\n')
        units = [SOURCE / "libc.c", *(u for u in root.glob("prism_*.c") if u.stem not in HOSTED)]
        math = list((root / "libm").glob("*.c"))

        def compile_unit(unit):
            obj = work / f"{unit.stem}.o"
            rename = ["-include", root / "prism_libm_rename.h"] if unit in math else []
            quiet = ["-fno-builtin"] if unit.stem == "libc" else []
            subprocess.run([CC, "--target=wasm64", "-O2", "-ffp-contract=off", "-ffreestanding",
                            "-nostdlibinc", "-ffile-prefix-map=" + tmp + "=.", "-mbulk-memory",
                            "-mnontrapping-fptoint", *quiet, *rename, "-I", include, "-I", SOURCE,
                            "-I", root, "-c", unit, "-o", obj], check=True)
            return obj

        with ThreadPoolExecutor(4) as pool:
            objects = list(pool.map(compile_unit, sorted([*units, *math])))
        nm = Path(shutil.which(CC)).resolve().with_name("llvm-nm")
        symbols = subprocess.check_output([nm, "--defined-only", "--extern-only", "-P", *objects],
                                          text=True).splitlines()
        exports = sorted({row.split()[0] for row in symbols
                          if row.startswith("prism_") and " T " in row})
        allowed = work / "imports"
        allowed.write_text("prismfn_main\n")
        subprocess.run([LD, "-mwasm64", "--no-entry", "--gc-sections", "--strip-all",
                        "--stack-first", "-z", f"stack-size={STACK}",
                        f"--allow-undefined-file={allowed}", "--export=malloc",
                        *(f"--export={name}" for name in exports), *objects, "-o", dest], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the vendored copy")
    parser.add_argument("output", type=Path, nargs="?", default=ROOT / "vendor" / seed.WASM_RUNTIME)
    options = parser.parse_args()
    if options.check:
        with TemporaryDirectory() as tmp:
            built = Path(tmp) / "runtime.wasm"
            runtime(built)
            if built.read_bytes() != options.output.read_bytes():
                raise SystemExit(f"{options.output} is out of date: run scripts/wasm.py and "
                                 "update its digest in scripts/seed.py")
    else:
        runtime(options.output)
