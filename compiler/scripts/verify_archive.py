"""Verify and stage exactly the compiler tarball produced by qualification."""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from archive import digest, TARGETS
from seed import RELEASE_ROOT


def verify(dist, stage, version, target):
    if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version):
        raise ValueError("invalid release version")
    if target != TARGETS[platform.system(), platform.machine()]:
        raise ValueError("wrong release host")
    receipt = json.loads((dist / "build.json").read_text())
    if (receipt["compiler"], receipt["backend"], receipt["core_opt"], receipt["backend_opt"]) != (
            version, "llvm", 2, 2):
        raise ValueError("wrong version or compiler settings")
    if receipt["stdlib"] != RELEASE_ROOT or not receipt["sections"]["removed_symbols"]:
        raise ValueError("wrong library or missing section elimination evidence")
    name = f"prism-{version}-{target}"
    archive = dist / f"{name}.tar.gz"
    expected = f"{digest(archive)}  {archive.name}\n"
    if archive.with_suffix(".gz.sha256").read_text() != expected:
        raise ValueError("incorrect archive checksum")
    sizes = receipt["sizes"]["prism"]
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        binary = work / "prism"
        with tarfile.open(archive, "r:gz") as tar:
            names = [f"{name}/{item}" for item in ("prism", "LICENSE", "README.md", "LICENSE.linenoise")]
            if tar.getnames() != names or not all(item.isfile() for item in tar):
                raise ValueError("unexpected release archive contents")
            entry = tar.getmember(names[0])
            if entry.mode != 0o755 or entry.size != sizes["stripped"]:
                raise ValueError("incorrect executable mode or size")
            with tar.extractfile(entry) as source, binary.open("wb") as out:
                shutil.copyfileobj(source, out)
        if digest(binary) != sizes["sha256"]:
            raise ValueError("release binary does not match qualification")
        binary.chmod(0o755)
        env = dict(PATH=os.environ["PATH"], HOME=tmp, TMPDIR=tmp)
        if os.environ.get("PRISM_CC"):
            env["PRISM_CC"] = os.environ["PRISM_CC"]

        def run(*args):
            return subprocess.check_output(args, env=env, cwd=work, timeout=90)

        if run(binary, "--version") != f"prism {version}\n".encode():
            raise ValueError("incorrect packaged compiler version")
        (work / "Main.pr").write_text("fn main() : Unit ! {IO} = println(42)\n")
        run(binary, "build", "Main.pr", "-o", "hello")
        if run(work / "hello") != b"42\n":
            raise ValueError("packaged compiler smoke test failed")
        if stage:
            stage.mkdir(parents=True, exist_ok=True)
            shutil.copy2(binary, stage / "prism")
            (stage / "stdlib-merkle-root.txt").write_text(RELEASE_ROOT + "\n")
    print(expected, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dist", type=Path)
    parser.add_argument("--version", default=(Path(__file__).resolve().parents[1] / "compiler-version").read_text().strip())
    parser.add_argument("--target", default=TARGETS[platform.system(), platform.machine()])
    parser.add_argument("--stage", type=Path)
    args = parser.parse_args()
    verify(args.dist, args.stage, args.version, args.target)
