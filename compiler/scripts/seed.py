"""Pinned standard library, runtime and source bundles for offline builds."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import shutil
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
# The v2 standard-library ABI root is a compatibility input, separate from the source checksum.
STANDARD = "66386c40e7bccbe5838b68726b91afe2eb7416edb1d68ca76b3794b4c78e4a50"
# The reference lock is retained for Rust comparisons. Installed successors
# use a separate source closure and packages rebuilt against that closure.
RELEASE_ROOT = "3c250d656409c628d59666418364a18d76af95d92a954c58c768996c442bca41"
RELEASE = {
    "1c95ede95cf180dbe7cbbd2926aa984cc2294b4d3bbd301223b85bbff3f31dca.bundle": "32d173645ca0afed8bc8880fceeaaec008d2b6944911848967884fa862d0d960",
    "79b72a57589921fb4759c8ada1b28d8b0726f5ca7d4ef8267f9a943726c04f39.bundle": "c52f1a01fa029903e54a9526fd190a44d1f092d72086262968d7a857803f919a",
    "9ec96b1908bfa1393712502ff3383d0c2cf826115c5d652bfb6b30c948099c21.bundle": "197f6481f8464fecbd8c99b51cf9b5ccc0dfb286660c64c9b2dbe4cbc097d5c0",
    "c3a505bd24beac5cca97f3810670853ecb236e98e71acd284917d2b4ea4f3944.bundle": "cccb92c66587e05d3e3f9b67f9d23e3ee9bded464697520a52d5d77d582a7e4b",
    "ff364c09b1bfe364495ee89de6d4975e583106c0368d9c8cf61677571a052c25.bundle": "94455236fd1d3004c322c16050e2907f02daf473328e17e8ec7fde5a1d51d53f",
    "library.index": "5c3164f71f2c94ff7b576b192f9e1537d0699ae049ee9ba7bedf18f2086700ea",
    "library.migration": "f08a9ccd7266916f087005f43a4b8b078f2924e8cb8a3ebe1c37f322830825c3",
    "prism.lock": "4304bd347eb20a883284eb63009fa2e5cb6764a1b9225aca094a0858c907a244",
    "seed.tar.gz": "4a35dbb17b0ee2f9e13b2884f7aa273596921b0414262ac3e44aa39e1538aead",
}
SEED = "ebae2cbb7340946060d4ef9eb36d632ed9f8df243ce7aed705dfde85f2792e07"
PRE_PROMOTION_INT = "4881803774f6a261829944fe8596fa335c1417e77968a4bb75d348fe0c9a781c"
INT_FLOAT = "59fbb2c8393845b701fcb12805e10c71af2854f234e4aa37d6b0f3774b643744"
GROUPS = "2f9fb039001f4ca18ae00468658d818a1d1e0b92243310b4ae00ee0073e1ef29"
WASM_RUNTIME = "prism_runtime.wasm"
WASM = "829674e6cfb6867f9c29710558807a85dadc8c2553a3c595d482ae6b3a2e30b1"
LINENOISE = {
    "LICENSE": "efe1692aa5b869edaa0ac88f95eb0276c1125304ffc636a299db3ebbab47f62b",
    "UPSTREAM": "c608b805fe0f71ed1cf9d1b7328c8ced81e1d3349b1c6d2d34ac853eeb4aec53",
    "linenoise.c": "4bc28faf2a46ccaea11d07aa056e21aa2e9a748b4dc6962346a3f658593103a8",
    "linenoise.h": "5f94c6295e3b62e0f8b4b62b0a2f351433d0b6b21029607aec0c9abbc60acff7",
}
BUNDLES = {
    "lint": "3289867c68a79d36512f5dcd713986f84047e0cc7278d51191898f1a2152928b",
    "terminal": "4f91fd6170205ae307c5709467ef874dd7196548672d80780f81d7379a5f69d9",
    "diagnostic": "b814373fe840e0bf160c01001b9f89f6ab52737d728827b0c74d254f58b70a92",
    "compiler-explain": "d9dd79387a79e24185a559fc419420bd883fb4e079bed4baa8f3e10de62879ba",
    "llvm": "1326bdb7df5a3635f6661bef5f33f221e9533a30f6b7830cdbb49dc71b51d83a"
}
LOCK = "1db8a2f1679b810ccfd2534a2b4f37298d5963e25961bd5bbf53c27fad5ff6d6"


def checked(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"offline input mismatch: {path}")
    return BytesIO(data)


def release_file(name):
    return checked(ROOT / "vendor/release" / name, RELEASE[name])


def sources(name, dest, *, release=False):
    data = release_file("seed.tar.gz") if release else checked(ROOT / "vendor/seed.tar.gz", SEED)
    with tarfile.open(fileobj=data) as archive:
        for member in archive:
            if member.isfile() and member.name.startswith(name + "/"):
                target = dest / member.name.split("/", 1)[1]
                target.parent.mkdir(parents=True, exist_ok=True)
                with archive.extractfile(member) as src, target.open("wb") as out:
                    shutil.copyfileobj(src, out)
    if name == "runtime":
        adapt_runtime(dest)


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
