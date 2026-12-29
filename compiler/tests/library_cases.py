"""Exercise the installed toolchain, with optional source-level runtime probes."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from runtime import CC, libraries

CASES = ROOT / "tests/library"


def exercise(image, tmp, *, source_tree=False):
    driver = image / "bin/prism"
    env = dict(PATH=os.environ["PATH"], PRISM_CC=CC, HOME=str(tmp), TMPDIR=str(tmp))
    if source_tree:
        overrides(tmp, driver, env)
    contracts(tmp, driver, env)
    if source_tree:
        short_read(tmp, tmp / "runtime")


def overrides(tmp, driver, env):
    image = driver.parent.parent
    tools = tmp / "bin"
    tools.mkdir()
    for name in ("frontend", "compiler"):
        old = image / "bin" / name
        (tools / name).symlink_to(old if old.is_file() else driver)
    lib = ROOT.parent / "lib"
    runtime = tmp / "runtime"
    libraries(runtime, source=ROOT.parent / "runtime")
    env.update(PRISM_HOME=str(tmp), PRISM_LIB=str(lib))


def contracts(tmp, driver, env):
    def run(case, expected, *, stdin=b"", error=None):
        source = tmp / (case + ".pr")
        shutil.copyfile(CASES / source.name, source)
        subprocess.run([driver, "build", source.name, "--backend-opt", "0", "-o", case],
                       env=env, check=True, cwd=tmp, timeout=180)
        result = subprocess.run([tmp / case], cwd=tmp, env=env, capture_output=True,
                                input=stdin, timeout=20)
        if error is None:
            assert (result.returncode, result.stdout, result.stderr) == (0, expected, b""), result
        else:
            assert result.returncode == 1 and error in result.stderr, result

    run("Contracts", b"true\n" * 10)
    run("Branch", b"47\n47\n")
    run("Handles", b"42\n", stdin=b"42\n")
    locked = tmp / "locked"
    locked.mkdir()
    (locked / "child").touch()
    run("Delete", b"", error=b"cannot remove locked")
    locked.chmod(0o444)
    try:
        if not os.access(locked, os.X_OK):
            run("Directory", b"refused\n")
    finally:
        locked.chmod(0o755)



def short_read(tmp, runtime):
    # Force a short read after a successful size query, without racing a truncation.
    probe = tmp / "short.c"
    probe.write_text("""#include <stdio.h>
#define fread(dst, size, n, file) ((size_t)0)
#include "prism_io.c"
long prismfn_main(void) { return prism_prim_read_file(prism_str_lit("short.c", 7)); }
""")
    subprocess.run([CC, "-I", ROOT.parent / "runtime", probe, runtime / "libprism_rt.a",
                    runtime / "libprism_libm.a", "-lm", "-pthread", "-o", "short"],
                   cwd=tmp, check=True)
    short = subprocess.run([tmp / "short"], cwd=tmp, capture_output=True, timeout=20)
    assert short.returncode == 1 and b"incomplete read" in short.stderr, short


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("--source", action="store_true", help="also test the development sources")
    args = parser.parse_args()
    for source in ([False, True] if args.source else [False]):
        with TemporaryDirectory() as folder:
            exercise(args.image.resolve(), Path(folder), source_tree=source)
        print(("Source" if source else "Installed") + " library and runtime contracts passed")
