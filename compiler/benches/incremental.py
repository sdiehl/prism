"""Measure installed checks on a disposable compiler source archive."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter


def measure(image, archive, work):
    subprocess.run(["tar", "-xzf", archive, "-C", work], check=True)
    root = work / "prism-in-prism"
    env = dict(HOME=str(work), PATH=os.environ["PATH"], LC_ALL="C", TZ="UTC")
    exe = image / "bin/prism"

    def run(option):
        start = perf_counter()
        result = subprocess.run([exe, "check", option, "src/Main.pr"], cwd=root,
                                env=env, capture_output=True, timeout=300)
        return result, perf_counter() - start

    def compare(label, expected=None):
        warm, elapsed = run("--stats")
        clean, baseline = run("--no-cache")
        assert warm.returncode == clean.returncode and warm.stdout == clean.stdout
        if expected is None:
            assert clean.returncode and warm.stderr == clean.stderr, (clean, warm)
        else:
            assert not clean.returncode and expected.encode() in warm.stderr, (clean, warm)
        print(f"{label:12} {elapsed:.3f}s vs {baseline:.3f}s clean  "
              f"{warm.stderr.decode().splitlines()[0]}", flush=True)

    resolve = root / "src/Frontend/Resolve.pr"
    text = resolve.read_text()
    compare("initial", "full cold")
    compare("repeat", "hit")
    edited = text.replace('"durable"', '"other_driver"', 1)
    assert edited != text
    resolve.write_text(edited)
    compare("private", "unchanged interfaces Frontend.Resolve")
    signature = edited.replace("pub fn intercepts_output(modules : List(ModuleSource)) : Bool",
                               "pub fn intercepts_output(modules : List(ModuleSource))")
    assert signature != edited
    resolve.write_text(signature)
    compare("signature", "environment changed")
    resolve.write_text(signature.replace("elem(d.name, drivers)", "bad_reference(d.name, drivers)"))
    compare("failure")
    resolve.write_text(signature)
    compare("restored", "hit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        measure(args.image.resolve(), args.archive.resolve(), Path(tmp))
