"""Install the pinned release executable for this bootstrap host."""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

PIN = Path(__file__).resolve().parents[1] / "bootstrap.json"
TARGETS = {
    ("Darwin", "arm64"): "aarch64-apple-darwin",
    ("Linux", "aarch64"): "aarch64-unknown-linux-gnu",
    ("Linux", "x86_64"): "x86_64-unknown-linux-gnu",
}


def install(prefix, archive=None):
    pin = json.loads(PIN.read_text())
    version = pin["version"]
    target = TARGETS[platform.system(), platform.machine()]
    package = f"prism-{version}-{target}"
    if prefix.exists():
        raise FileExistsError(prefix)
    prefix.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=prefix.parent) as tmp:
        if archive is None:
            archive = Path(tmp) / f"{package}.tar.gz"
            url = f"https://github.com/sdiehl/prism/releases/download/v{version}/{archive.name}"
            subprocess.run(["curl", "--proto", "=https", "-fsSL", "--retry", "3",
                            "-o", archive, url], check=True)
        if hashlib.sha256(archive.read_bytes()).hexdigest() != pin["sha256"][target]:
            raise ValueError(f"checksum mismatch for {package}")
        stage = Path(tmp) / "image"
        binary = stage / "bin/prism"
        binary.parent.mkdir(parents=True)
        with tarfile.open(archive, "r:gz") as tar:
            matches = [m for m in tar if m.name == f"{package}/prism"]
            if len(matches) != 1 or not matches[0].isfile():
                raise ValueError(f"invalid executable in {package}")
            with tar.extractfile(matches[0]) as src, binary.open("wb") as dest:
                shutil.copyfileobj(src, dest)
        binary.chmod(0o755)
        if subprocess.check_output([binary, "--version"]) != f"prism {version}\n".encode():
            raise ValueError(f"wrong version in {package}")
        stage.rename(prefix)
        print(f"Verified {package}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("--archive", type=Path, help="use a local copy of the release archive")
    args = parser.parse_args()
    install(args.prefix, args.archive)
