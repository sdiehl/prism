"""Pinned standard library, runtime and source bundles for offline builds."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import shutil
import subprocess
import tarfile

from release_pins import RELEASE, RELEASE_LIBRARY, RELEASE_ROOT

ROOT = Path(__file__).resolve().parents[1]
# The v2 standard-library ABI root is a compatibility input, separate from the source checksum.
STANDARD = "66386c40e7bccbe5838b68726b91afe2eb7416edb1d68ca76b3794b4c78e4a50"
SEED = "ebae2cbb7340946060d4ef9eb36d632ed9f8df243ce7aed705dfde85f2792e07"
PRE_PROMOTION_INT = "4881803774f6a261829944fe8596fa335c1417e77968a4bb75d348fe0c9a781c"
INT_FLOAT = "59fbb2c8393845b701fcb12805e10c71af2854f234e4aa37d6b0f3774b643744"
GROUPS = "2f9fb039001f4ca18ae00468658d818a1d1e0b92243310b4ae00ee0073e1ef29"
WASM_RUNTIME = "prism_runtime.wasm"
WASM = "655787a16ae98c319ca535074d5e6d8af5782c917343dcd39e594279ee54a0ca"
LINENOISE = {
    "LICENSE": "efe1692aa5b869edaa0ac88f95eb0276c1125304ffc636a299db3ebbab47f62b",
    "UPSTREAM": "c608b805fe0f71ed1cf9d1b7328c8ced81e1d3349b1c6d2d34ac853eeb4aec53",
    "linenoise.c": "4bc28faf2a46ccaea11d07aa056e21aa2e9a748b4dc6962346a3f658593103a8",
    "linenoise.h": "5f94c6295e3b62e0f8b4b62b0a2f351433d0b6b21029607aec0c9abbc60acff7",
}
BUNDLES = {
    "lint": "95f94cbdc6549bf68c2dd6a063867873b53fb96d6ebedd1db17712795bcd57a9",
    "terminal": "4f91fd6170205ae307c5709467ef874dd7196548672d80780f81d7379a5f69d9",
    "diagnostic": "bf2f12675f4c43dc8b6092c42df6ffb863248483aa4862c842148dafc0a47601",
    "compiler-explain": "d9dd79387a79e24185a559fc419420bd883fb4e079bed4baa8f3e10de62879ba",
    "llvm": "17d6b51c9e5bf547de688295d43ea27ca02ae571789858d2f87fa472bfb80348"
}
LOCK = "7e35d6dd352a563e8af2a7e7f37337795cda88b1a29210802b36433fa3f8593e"


def checked(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"offline input mismatch: {path}")
    return BytesIO(data)


def release_file(name):
    return checked(ROOT / "vendor/release" / name, RELEASE[name])


def sources(name, dest, *, release=False):
    data = release_file("seed.tar.gz") if release else checked(ROOT / "vendor/seed.tar.gz", SEED)
    extract_sources(data, name, dest)
    if name == "runtime":
        adapt_runtime(dest)


def extract_sources(data, name, dest):
    with tarfile.open(fileobj=data) as archive:
        for member in archive:
            if member.isfile() and member.name.startswith(name + "/"):
                target = dest / member.name.split("/", 1)[1]
                target.parent.mkdir(parents=True, exist_ok=True)
                with archive.extractfile(member) as src, target.open("wb") as out:
                    shutil.copyfileobj(src, out)


def adapt_runtime(dest):
    """Apply the promotion shim only to the exact published predecessor unit."""
    unit = dest / "prism_int.c"
    if sha256(unit.read_bytes()).hexdigest() != PRE_PROMOTION_INT:
        return None
    with unit.open("ab") as output:
        output.write(checked(ROOT / "vendor/int_to_float.inc", INT_FLOAT).read())
    return INT_FLOAT


def packages(dest=None):
    lock = checked(ROOT / "prism.lock", LOCK).read().decode().splitlines()
    _, scheme, std = lock[1].split()
    if std != STANDARD:
        raise ValueError("standard library ABI pin mismatch")
    for line in lock[2:]:
        name, _, digest, *_ = line.split()
        if f'"{scheme}:{digest}"' not in (ROOT / "prism.pr").read_text():
            raise ValueError(f"manifest does not match {name} lock")
        stream = checked(ROOT / "vendor" / (digest + ".bundle"), BUNDLES[name])
        if dest is not None:
            unpack(stream, dest)
    return scheme, std


def unpack(stream, dest):
    for _ in range(4):
        stream.readline()
    while header := stream.readline():
        size, length = map(int, header.split())
        name = stream.read(size).decode()
        target = dest.joinpath(*name.split(".")).with_suffix(".pr")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(stream.read(length))


def editor_sources():
    root = ROOT / "vendor/linenoise"
    for name, digest in LINENOISE.items():
        checked(root / name, digest)
    return root


def wasm_runtime():
    return checked(ROOT / "vendor" / WASM_RUNTIME, WASM).read()


def validate():
    editor_sources()
    wasm_runtime()
    # Historical regeneration is exercised only by the reference audit.
    if (ROOT / "vendor/prelude.groups").exists():
        checked(ROOT / "vendor/prelude.groups", GROUPS)
    checked(ROOT / "vendor/int_to_float.inc", INT_FLOAT)
    checked(ROOT / "vendor/seed.tar.gz", SEED)
    for name in RELEASE:
        release_file(name)
    return packages()


def verify(compiler):
    scheme, std = validate()
    output = subprocess.check_output([compiler, "dump", "stdlib-hash", ROOT / "src/Stage0.pr"],
                                     cwd=ROOT, text=True)
    fields = dict(row.split() for row in output.splitlines()[:3])
    version = (ROOT / "prism-version").read_text().strip()
    if fields != dict(scheme=scheme, version=version, root=std):
        raise ValueError(f"expected Prism {version} with {scheme}:{std}, got {fields}")


if __name__ == "__main__":
    import sys
    verify(sys.argv[1])
