"""Exercise real release archives through prismup without changing a user's installation."""
import argparse
from functools import partial
import hashlib
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from threading import Thread

ROOT = Path(__file__).resolve().parent


def stage(web, archive):
    match = re.fullmatch(r"prism-(\d+\.\d+\.\d+)-(.+)\.tar\.gz", archive.name)
    if not match:
        raise ValueError(archive.name)
    version = match[1]
    folder = web / f"v{version}"
    folder.mkdir()
    target = folder / archive.name
    shutil.copyfile(archive, target)
    sidecar = target.with_suffix(".gz.sha256")
    with target.open("rb") as stream:
        checksum = hashlib.file_digest(stream, "sha256").hexdigest()
    line = f"{checksum}  {target.name}\n"
    if archive.with_suffix(".gz.sha256").read_text() != line:
        raise ValueError(f"incorrect checksum for {target.name}")
    sidecar.write_text(line)
    return version, sidecar


def build(work, base):
    # Redirect only the two endpoint constants in a throwaway build. No mirror
    # override or insecure transport switch is compiled into the shipped client.
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(ROOT / name, work / name)
    (work / "src").mkdir()
    source = (ROOT / "src/main.rs").read_text()
    for key, url in (("MANIFEST_URL", base + "/versions.txt"), ("DOWNLOAD_BASE", base)):
        source, n = re.subn(rf'const {key}: &str = "[^"]+";', f'const {key}: &str = "{url}";', source)
        assert n == 1, key
    (work / "src/main.rs").write_text(source)
    target = work / "target"
    subprocess.run(["cargo", "build", "--locked", "--offline", "--target-dir", target],
                   cwd=work, check=True)
    return target / "debug/prismup"


def exercise(work, old, candidate):
    web = work / "releases"
    web.mkdir()
    legacy, _ = stage(web, old)
    version, checksum = stage(web, candidate)
    (web / "versions.txt").write_text(f"{legacy}\n{version} self-hosted\n")
    handler = partial(SimpleHTTPRequestHandler, directory=str(web))
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        manager = build(work, f"http://127.0.0.1:{server.server_port}")
        Thread(target=server.serve_forever, daemon=True).start()

        def run(*args, ok=True):
            p = subprocess.run(args, cwd=home, env={"HOME": str(home), "PATH": os.environ["PATH"]},
                               capture_output=True, text=True, timeout=45)
            assert p.returncode == (0 if ok else 1), p
            return p

        def smoke(expected):
            prism = home / ".prismup/bin/prism"
            assert run(prism, "--version").stdout == f"prism {expected}\n"
            (home / "Main.pr").write_text("fn main() = println(42)\n")
            assert run(prism, "run", "Main.pr").stdout.splitlines()[0] == "42"

        home = work / "new user"
        home.mkdir()
        run(manager)
        smoke(version)
        home = work / "existing user"
        home.mkdir()
        assert "warning:" in run(manager, "-s", legacy, "--allow-legacy").stderr
        smoke(legacy)
        original = checksum.read_text()
        checksum.write_text("0" * 64 + original[64:])
        assert "SHA256 mismatch" in run(manager, "-u", ok=False).stderr
        smoke(legacy)
        checksum.write_text(original)
        run(manager, "--upgrade")
        smoke(version)
        assert "--allow-legacy" in run(manager, "-s", legacy, ok=False).stderr
        smoke(version)
        server.shutdown()
        run(manager, "-s", legacy, "--allow-legacy")
        smoke(legacy)
        run(manager, "--upgrade")
        smoke(version)
        print(f"prismup install, failed upgrade, upgrade and offline rollback passed ({legacy}, {version})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("legacy", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp), args.legacy, args.candidate)
