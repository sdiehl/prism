"""Check the guest resumption law against independently compiled programs."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).parent / "traces/Console.pr"
INPUT = b"40\n2\n"
# Two visits print their distinct resume arguments, then the two reads sum to 42.
EXPECTED = b"1242\n"


def check(tool, route, level, root):
    env = dict(PATH=os.environ["PATH"], HOME=str(root), TMPDIR=str(root), LC_ALL="C", TZ="UTC")
    flags = ["Input.pr", f"-O{level}"]
    if route == "interpreter":
        cmd = [tool, "run", *flags]
    else:
        if route in ("auto", "cells"):
            env["PRISM_EFFECT_ROUTE"] = route
            args = []
        else:
            args = ["build", *(["--general"] if route == "general" else [])]
        cmd = [tool, *args, *flags, "--backend-opt", "2", "-o", "program"]
        subprocess.run(cmd, cwd=root, env=env, stdin=subprocess.DEVNULL, check=True, timeout=120)
        cmd = ["./program"]
        env["PRISM_CHECK_LEAKS"] = "1"
    p = subprocess.run(cmd, input=INPUT, cwd=root, env=env, capture_output=True, timeout=60)
    expected = ((EXPECTED + b"=> ()\n", b"") if route == "interpreter"
                else (EXPECTED, b"prism: 0 cells leaked\n"))
    if p.returncode or (p.stdout, p.stderr) != expected:
        raise ValueError((route, level, p.returncode, p.stdout, p.stderr))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("installed", type=Path)
    args = parser.parse_args()
    reference, installed = args.reference.resolve(), args.installed.resolve()
    for level in range(3):
        for route in ("interpreter", "auto", "cells", "fast", "general"):
            with TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "Input.pr").write_bytes(SOURCE.read_bytes())
                check(installed if route in ("fast", "general") else reference, route, level, root)
    print("15 console observations agreed")


if __name__ == "__main__":
    main()
