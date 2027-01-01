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
RELEASE_ROOT = "f109bb7044af4f635d6ea015f1f59dfc237c4313ed1230d81b0c0df707d6f51c"
RELEASE = {
    "53d130acfccaa805d8a3756fed511dd788955e387195b1c9c5d65658e207726f.bundle": "3d7c1e316efb7803c45fdbda5be27ba62be1cf03cdacbb5a13edce553186d58c",
    "9daa4618b8c99e24c037d07d1153b0582c0190cee4ad3cb7d2d641b971f75038.bundle": "996399728cc59a83b45a190f71ea91d1b7edb387c71aabcd08d37725e44be623",
    "afe051d7a78ff417584f27f876576d168a9cff343e2998c5da3f05a1f8a726fc.bundle": "c8b979a979de70bad08ba995a8af3664a69e9cb3b3827b310d75e140c198b1fa",
    "2f7f071634daa067f1f082c240ed8555e63b272dd51a4b8b46cf438eade5516b.bundle": "5a6a12abe2d8dc367c0f04a202cb47243381e26d1c2b16ad5b91931324eaf63d",
    "d51492d4a904c7e67c6438b6472048bc32ec435fd517eb7144db18b71df86846.bundle": "e1f6c8de2167b5c2f2495e376660655ffa55f4b7cbcc37e50c9a695f79c5c96e",
    "library.index": "1e474db43e64d23685512016fde59685a30efc1d3d57e04fe46af5570f459d65",
    "library.migration": "90d511625d4fe8badd3abc1cc7bc99113e63cf843a6d020b5722557e0df54da8",
    "prism.lock": "988cac4ea21f9e37b4f17fdfde7ec2123193919e40deaf3127211e57fe80f4b8",
    "seed.tar.gz": "538266fa66e05990049dc715333e6288f7c3a3725ebdeee13f8c4692bfe08f55",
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
    "lint": "29c3ce1d5b7ec934ba551763c85ca42b2a52b426c9c6344ff288f092088d9669",
    "terminal": "4f91fd6170205ae307c5709467ef874dd7196548672d80780f81d7379a5f69d9",
    "diagnostic": "bf2f12675f4c43dc8b6092c42df6ffb863248483aa4862c842148dafc0a47601",
    "compiler-explain": "d9dd79387a79e24185a559fc419420bd883fb4e079bed4baa8f3e10de62879ba",
    "llvm": "17d6b51c9e5bf547de688295d43ea27ca02ae571789858d2f87fa472bfb80348"
}
LOCK = "5141eee6c57ee0815a4974fd5bc2949dd448aefcc52b09a409328d3fb965010a"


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
