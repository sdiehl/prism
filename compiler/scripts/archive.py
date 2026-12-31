"""Package the qualified single executable in the release installer's layout."""
import argparse
import gzip
import hashlib
import json
import platform
import re
import subprocess
import tarfile
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    ("Darwin", "arm64"): "aarch64-apple-darwin",
    ("Linux", "aarch64"): "aarch64-unknown-linux-gnu",
    ("Linux", "x86_64"): "x86_64-unknown-linux-gnu",
}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_archive(binary, output, version):
    if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version):
        raise ValueError("invalid compiler version")
    target = TARGETS[platform.system(), platform.machine()]
    name = f"prism-{version}-{target}"
    output.mkdir(parents=True, exist_ok=True)
    archive = output / f"{name}.tar.gz"
    # An unpacked standalone distribution carries the license beside its README.
    license_file = ROOT / "LICENSE"
    if not license_file.is_file():
        license_file = ROOT.parent / "LICENSE"
    files = {"prism": binary, "LICENSE": license_file, "README.md": ROOT / "README.md",
             "LICENSE.linenoise": ROOT / "vendor/linenoise/LICENSE"}
    with TemporaryDirectory(dir=output) as tmp:
        stage = Path(tmp) / archive.name
        with stage.open("wb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as stream:
            with tarfile.open(fileobj=stream, mode="w") as tar:
                for entry, path in files.items():
                    info = tarfile.TarInfo(f"{name}/{entry}")
                    info.size = path.stat().st_size
                    info.mode = 0o755 if entry == "prism" else 0o644
                    with path.open("rb") as data:
                        tar.addfile(info, data)
        line = f"{digest(stage)}  {archive.name}\n"
        stage.rename(archive)
        archive.with_suffix(".gz.sha256").write_text(line)
    return line


def package(image, output):
    receipt = json.loads((image / "build.json").read_text())
    version = receipt["compiler"]
    if (receipt.get("backend"), receipt.get("core_opt"), receipt.get("backend_opt")) != ("llvm", 2, 2):
        raise ValueError("expected a qualified LLVM O2 release image")
    binary = image / "bin/prism"
    sizes = receipt["sizes"]["prism"]
    if (binary.is_symlink() or not binary.is_file() or binary.stat().st_size != sizes["stripped"]
            or digest(binary) != sizes["sha256"]):
        raise ValueError("release executable changed since qualification")
    if subprocess.check_output([binary, "--version"]) != f"prism {version}\n".encode():
        raise ValueError("compiler version does not match build receipt")
    return write_archive(binary, output, version)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(package(args.image, args.output), end="")
