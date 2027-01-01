"""Portable compiler graph packs. Store generations keep their native layout."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import shutil
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

TOOLS = {"Main.pr": "frontend", "Compiler.pr": "compiler"}
# Libraries without a main need a snapshot entry. Keep these separate from
# production entry points so their imports never change a shipped program.
PROBES = {
    # Incr enables intercepted output in the linked frontend. The ordinary
    # Main root checks the same artifact reporters with direct console IO.
    "SessionGraph.pr": ("Driver.Repl", "Incr"),
    "QueryGraph.pr": ("Execution.Protocol", "Optimize.Query", "Driver.CheckReplay"),
}
ENTRIES = (*TOOLS, "Browser.pr", "Driver.pr", "Emit.pr", *PROBES)
SCHEMA = "prism.compiler-pack/1"


def record(generation, name, kind):
    """Paths of one kind of row in a generation's root or projection record."""
    rows = (Path(generation) / "index" / name).read_text().splitlines()
    return [row.split("\t")[1] for row in rows if row.startswith(kind + "\t")]


def external_files(generation):
    for name in record(generation, "names", "external"):
        path = Path(name)
        if not path.is_relative_to("src") or ".." in path.parts or path.suffix == ".pr":
            raise ValueError(f"invalid external input {name!r}")
        yield path


def vendor_files(project):
    import seed

    # Follow the project lock, never arbitrary files in a developer's vendor directory.
    lock = seed.checked(project / "prism.lock", seed.LOCK).read().decode()
    for row in lock.splitlines()[2:]:
        package, _, pin, *_ = row.split()
        yield pin + ".bundle", seed.BUNDLES[package]
    for name, digest in seed.RELEASE.items():
        yield "release/" + name, digest
    for name, digest in seed.LINENOISE.items():
        yield "linenoise/" + name, digest
    yield "int_to_float.inc", seed.INT_FLOAT
    yield seed.WASM_RUNTIME, seed.WASM
    yield "seed.tar.gz", seed.SEED
    if (project / "vendor/prelude.groups").exists():
        yield "prelude.groups", seed.GROUPS


def check_library(library):
    import seed
    from semantic_prelude import require_library

    require_library(library, release=True)
    seed.checked(library / "compiler.lock", seed.RELEASE["prism.lock"])


def inputs(project, library, generations):
    import seed

    for name, digest in vendor_files(project):
        yield "vendor/" + name, seed.checked(project / "vendor" / name, digest).read()
    for name in sorted({p for root in generations.values() for p in external_files(root)}):
        yield name.as_posix(), (project / name).read_bytes()
    # Use the exact installed library used for snapshotting. It can differ
    # from both the reference lock and a moving checkout of the stdlib.
    for name in ("compiler.lock", "prelude.pr"):
        yield "lib/" + name, (library / name).read_bytes()
    for folder in ("std", "packages"):
        modules = sorted((library / folder).rglob("*.pr"))
        if not modules:
            raise ValueError(f"missing library modules in {library / folder}")
        for path in modules:
            yield "lib/" + path.relative_to(library).as_posix(), path.read_bytes()


def pack(archive, generations, project, library):
    """Write every shared build input once, with normalized metadata and order."""
    if set(generations) != set(ENTRIES):
        raise ValueError("incomplete compiler generations")
    files = dict(inputs(project, library, generations))
    manifest = {"schema": SCHEMA, "sha256": {k: sha256(v).hexdigest() for k, v in files.items()}}
    with tarfile.open(archive, "w", format=tarfile.USTAR_FORMAT) as out:
        def add(name, size, stream):
            member = tarfile.TarInfo(name)
            member.size = size
            member.mode = 0o644
            out.addfile(member, stream)

        data = json.dumps(manifest, sort_keys=True).encode()
        add("manifest.json", len(data), BytesIO(data))
        for name, data in sorted(files.items()):
            add("inputs/" + name, len(data), BytesIO(data))
        for entry in ENTRIES:
            generation = generations[entry]
            for path in sorted(p for p in generation.rglob("*") if p.is_file()):
                with path.open("rb") as stream:
                    add(f"{entry}/{path.relative_to(generation)}", path.stat().st_size, stream)


def unpack(archive, dest):
    dest.mkdir()
    with tarfile.open(archive, "r:") as source:
        items = iter(source)
        first = next(items, None)
        if not first or first.name != "manifest.json" or not first.isfile():
            raise ValueError("missing compiler pack manifest")
        manifest = json.load(source.extractfile(first))
        if manifest.get("schema") != SCHEMA:
            raise ValueError("unsupported compiler pack")
        expected = manifest["sha256"]
        for item in items:
            path = Path(item.name)
            if (not item.isfile() or not path.parts or path.parts[0] not in (*ENTRIES, "inputs")
                    or ".." in path.parts):
                raise ValueError(f"unexpected project member {item.name!r}")
            target = dest / path
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as out, source.extractfile(item) as data:
                if path.parts[0] == "inputs":
                    raw = data.read()
                    if sha256(raw).hexdigest() != expected.pop(path.relative_to("inputs").as_posix(), None):
                        raise ValueError(f"unexpected or corrupt input {path}")
                    out.write(raw)
                else:
                    shutil.copyfileobj(data, out)
        if expected:
            raise ValueError(f"missing compiler input {min(expected)}")
        for entry in ENTRIES:
            if not (dest / entry / "index/deps").is_file():
                raise ValueError(f"missing compiler generation {entry}")


def restore(run, packed, entry, directory):
    """The destination receives no files from the source checkout."""
    generation = packed / entry
    inputs = packed / "inputs"
    shutil.copytree(inputs / "vendor", directory / "vendor")
    for path in external_files(generation):
        (directory / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(inputs / path, directory / path)
    return run("store", "checkout", generation, directory, cwd=directory.parent).strip()
