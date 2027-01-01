"""Cross-compile on macOS arm64 and run the x86-64 programs under Rosetta."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from runtime import CC, CROSS, cross_libraries

MACOS = "x86_64-apple-macosx13"
LINUX = [triple for triple in CROSS if triple != MACOS]
# Offset, layout and value of the machine field in each executable header.
HEADERS = {
    MACOS: (0, "<II", (0xFEEDFACF, 0x01000007)),
    "x86_64-linux-gnu": (16, "<HH", (2, 62)),
    "aarch64-linux-gnu": (16, "<HH", (2, 183)),
    "riscv64-linux-gnu": (16, "<HH", (2, 243)),
}

# Runs on the destination with nothing but a POSIX shell.
REPLAY = """#!/bin/sh
cd "$(dirname "$0")" || exit 1
bin="$(uname -m)-linux-gnu" total=0 failed=0
out=$(mktemp) err=$(mktemp)
trap 'rm -f "$out" "$err"' EXIT
for want in expected/*.status; do
    name=$(basename "$want" .status) total=$((total + 1))
    "$bin/$name" </dev/null >"$out" 2>"$err"
    if [ $? != "$(cat "$want")" ] || ! cmp "$out" "expected/$name.out" ||
        ! cmp "$err" "expected/$name.err"; then
        echo "FAIL $name" >&2
        failed=$((failed + 1))
    fi
done
echo "$((total - failed))/$total programs matched on $bin"
[ "$total" -gt 0 ] && [ "$failed" = 0 ]
"""


def run(*command, **options):
    result = subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True,
                            timeout=120, **options)
    return result.returncode, result.stdout, result.stderr


def build(*command, **options):
    code, _, err = run(*command, **options)
    if code:
        detail = err.decode(errors="replace")[-2000:]
        raise RuntimeError(f"{' '.join(map(str, command))} exited {code}: {detail}")


def cross(driver, work, env, source, triple):
    exe = work / triple / source.parent.name / source.stem
    exe.parent.mkdir(parents=True, exist_ok=True)
    backend = "native" if triple == "riscv64-linux-gnu" else "llvm"
    build(driver, "build", source, "--target", triple, "--backend", backend, "-o", exe,
          env=dict(env, PRISM_RUNTIME=str(work / "runtime")))
    offset, layout, header = HEADERS[triple]
    if struct.unpack_from(layout, exe.read_bytes(), offset) != header:
        raise RuntimeError(f"{source.name}: {triple} produced a foreign executable")
    return exe


def retain(keep, name, programs, expected):
    for target in LINUX:
        shutil.copy2(programs[target], keep / target / name)
    code, out, err = expected
    (keep / f"expected/{name}.out").write_bytes(out)
    (keep / f"expected/{name}.err").write_bytes(err)
    (keep / f"expected/{name}.status").write_text(f"{code}\n")


def check(driver, work, env, keep, source):
    name = f"{source.parent.name}-{source.stem}"
    native = work / name
    build(driver, "build", source, "-o", native, env=env)
    programs = {target: cross(driver, work, env, source, target) for target in CROSS}
    expected, actual = (run(exe, cwd=work, env=env) for exe in (native, programs[MACOS]))
    if expected != actual:
        raise RuntimeError(f"{name}: arm64 {expected}, x86-64 {actual}")
    if keep:
        retain(keep, name, programs, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("cases", nargs="*", type=Path)
    parser.add_argument("--keep", type=Path,
                        help="a new directory for the Linux programs, expected output and run.sh")
    args = parser.parse_args()
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        sys.exit("cross-check requires macOS arm64")
    if not shutil.which("zig"):
        sys.exit("cross-check requires zig for the Linux sysroots")
    if subprocess.run(["/usr/bin/arch", "-x86_64", "/usr/bin/true"],
                      stderr=subprocess.DEVNULL).returncode:
        sys.exit("cross-check requires Rosetta")
    driver = (args.image / "bin/prism").resolve(strict=True)
    cases = [p.resolve(strict=True) for p in args.cases] or sorted(
        (ROOT / "tests/lowering/cases").glob("*.pr"))
    if args.keep:
        for name in ("expected", *LINUX):
            (args.keep / name).mkdir(parents=True)
        (args.keep / "run.sh").write_text(REPLAY)
        (args.keep / "run.sh").chmod(0o755)
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(4) as pool:
        work = Path(tmp).resolve()
        env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
        env.update(HOME=tmp, TMPDIR=tmp, PRISM_CC=CC)
        list(pool.map(lambda triple: cross_libraries(work / "runtime", triple), CROSS))
        # The store adapter is a host tool, so only its compilation is checked.
        for triple, (cc, _) in CROSS.items():
            build(*cc, "-Os", "-c", ROOT / "src/Runtime/store_host.c",
                  "-o", work / f"store-{triple}.o")
        failures = 0
        for source, job in [(p, pool.submit(check, driver, work, env, args.keep, p)) for p in cases]:
            try:
                job.result()
            except (RuntimeError, subprocess.TimeoutExpired) as error:
                failures += 1
                print(f"{source.name}: {error}", file=sys.stderr)
    print(f"{len(cases) - failures}/{len(cases)} programs linked for {len(CROSS)} targets "
          "and matched under Rosetta")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
