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
RELEASE_ROOT = "c0893c40007fce8e5e02b326176cae1498b11d71de108af10383ddbc0bb02230"
RELEASE = {
    "0ff57204eb36b5b0b83252f516a077aa54aaf90cc911b2090b6f9bdbf7d26010.bundle": "21d43d4c0635173830cc5d7c0a66368fef214cbe34d85a08c4ebecd115311ab9",
    "29f268eb5f84867bcd667baa282a8f5ec22d83a87d52ac58d829292f270c4ba8.bundle": "90c8ed25bc406a45d2dd92028e0292123baa3005bfd04bc6a80ccc2a451e8eb9",
    "6f27a39bdaab3668d0be8626fb81184160e8c78b1e12fafd98fcecfed53c1da2.bundle": "119822e1feb660ee7dada9ff53250fae97f1120f5f2263cba6952d8ebe72b676",
    "884c6b00d8e2f33c4e0abb72fcf0ffcddddece58e1c3e2c3a5897746a020859d.bundle": "dbf133ca7ce05b7647980168ec05730bd55ff46b13e0fc75fc2d9953451d9de6",
    "b2d10408c2962e17ac213ebdb11bd411de520446ec1a0d379049c0523bad87be.bundle": "5d58567c5a853f9631629230b48a1ae7810f7a3ee11d3668ee23bf41578404a0",
    "library.index": "0f9e922bce233d0df826761819a6e1459ceae1eebbde11cd83c4762c1cfae21f",
    "library.migration": "5d7c02a5db68105217d18fc1c9ef10263baf3596afb5c0e09b2062914297a07c",
    "prism.lock": "0d5329d76e8c01804a15603453a2a6e309b49f2ea9f9281f712fdee1bc5de5da",
    "seed.tar.gz": "879f25edbba22816a9ef4997eab7768adb02ad486b0bcc07e007880b88098f8f",
}
SEED = "ebae2cbb7340946060d4ef9eb36d632ed9f8df243ce7aed705dfde85f2792e07"
PRE_PROMOTION_INT = "4881803774f6a261829944fe8596fa335c1417e77968a4bb75d348fe0c9a781c"
INT_FLOAT = "59fbb2c8393845b701fcb12805e10c71af2854f234e4aa37d6b0f3774b643744"
GROUPS = "2f9fb039001f4ca18ae00468658d818a1d1e0b92243310b4ae00ee0073e1ef29"
WASM_RUNTIME = "prism_runtime.wasm"
WASM = "33c62fdbb7bdc708d4e47c6878f2fc9242ebdbeb11f689ab5dfd5257dc7c06eb"
LINENOISE = {
    "LICENSE": "efe1692aa5b869edaa0ac88f95eb0276c1125304ffc636a299db3ebbab47f62b",
    "UPSTREAM": "c608b805fe0f71ed1cf9d1b7328c8ced81e1d3349b1c6d2d34ac853eeb4aec53",
    "linenoise.c": "4bc28faf2a46ccaea11d07aa056e21aa2e9a748b4dc6962346a3f658593103a8",
    "linenoise.h": "5f94c6295e3b62e0f8b4b62b0a2f351433d0b6b21029607aec0c9abbc60acff7",
}
BUNDLES = {
    "lint": "93a7af03040d4610c8792abcff4549322a13e660568d1476ffd95df5d2e4e360",
    "terminal": "4f91fd6170205ae307c5709467ef874dd7196548672d80780f81d7379a5f69d9",
    "diagnostic": "b814373fe840e0bf160c01001b9f89f6ab52737d728827b0c74d254f58b70a92",
    "compiler-explain": "d9dd79387a79e24185a559fc419420bd883fb4e079bed4baa8f3e10de62879ba",
    "llvm": "1326bdb7df5a3635f6661bef5f33f221e9533a30f6b7830cdbb49dc71b51d83a"
}
LOCK = "60fde96d2a199411c242983b2970214a3720efbda1c0f15bd027cd70f26e7fd8"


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
