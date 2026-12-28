"""Exercise a real standalone archive through the shell fallback with offline downloads."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def test(image, installer, work):
    receipt = json.loads((image / "build.json").read_text())
    version = receipt["compiler"]
    pack = Path(__file__).resolve().parents[1] / "scripts/archive.py"
    if (image / "bin/prism").is_file():
        manifest = subprocess.check_output([sys.executable, pack, image, work])
    else:
        archive, = image.glob("prism-*.tar.gz")
        (work / archive.name).symlink_to(archive)
        manifest = archive.with_suffix(".gz.sha256").read_bytes()
    (work / "SHA256SUMS").write_bytes(manifest)
    (work / "versions.txt").write_text(f"{version} self-hosted\n")
    curl = work / "curl"
    curl.write_text("""#!/bin/sh
set -eu
while [ "$1" != -o ]; do shift; done
cp "$HOME/${3##*/}" "$2"
""")
    curl.chmod(0o755)
    prefix = work / "custom bin"
    env = dict(HOME=str(work), PATH=f"{work}:/bin:/usr/bin", PRISM_INSTALL_DIR=str(prefix))
    subprocess.run(["sh", installer], env=env, check=True, timeout=30)
    path = prefix / "prism"
    assert path.is_file() and not path.is_symlink()
    assert hashlib.sha256(path.read_bytes()).hexdigest() == receipt["sizes"]["prism"]["sha256"]
    assert subprocess.check_output([path, "--version"], env=env) == f"prism {version}\n".encode()
    test_file = work / "Test.pr"
    test_file.write_text('fn main() = println("moved")\n')
    assert subprocess.check_output([path, "exec", "interpret", test_file],
                                   env=env, timeout=30) == b"moved\n"


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        test(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(tmp))
