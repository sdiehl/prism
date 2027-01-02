"""Rebuild the pinned input set from a source distribution, without Git or Cargo."""
import argparse
import gzip
import json
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

import seed
from native_bootstrap import environment, link_tools
from runtime import CC
from semantic_prelude import library_digest, migration, require_library, PUBLISHED_ROOT


def archive(source, target):
    """Normalize uid, permissions, order and timestamps across hosts."""
    with target.open("wb") as output, gzip.GzipFile(fileobj=output, filename="", mode="wb", mtime=0) as z:
        with tarfile.open(fileobj=z, mode="w", format=tarfile.USTAR_FORMAT) as tar:
            for name in ("LICENSE", "lib", "runtime"):
                root = source / name
                for path in ([root] if root.is_file() else sorted(root.rglob("*"))):
                    if path.is_symlink():
                        raise ValueError(f"symlink in bootstrap inputs: {path}")
                    if path.is_file():
                        info = tarfile.TarInfo(path.relative_to(source).as_posix())
                        info.size = path.stat().st_size
                        with path.open("rb") as stream:
                            tar.addfile(info, stream)


def check_formatter(std):
    """The compiler vendors the closed formatter imports until the seed catches up."""
    if not (std / "Syntax/Format/Inferred.pr").exists():
        return  # The published predecessor predates the corrected formatter.
    for path in sorted((seed.ROOT / "src/Syntax").rglob("*.pr")):
        module = path.relative_to(seed.ROOT / "src")
        if not (std / module).is_file() or (std / module).read_bytes() != path.read_bytes():
            raise ValueError(f"refresh compiler formatter from {std / module}")


def prepare(source, work):
    tree = work / "inputs"
    shutil.copytree(source / "lib", tree / "lib")
    modules = re.findall(r"^import ([\w.]+) ", (tree / "lib/prelude.pr").read_text(), re.M)
    (tree / "imports").write_text("\n".join(sorted(modules)))
    std = tree / "lib/std"
    check_formatter(std)
    files = sorted(".".join(p.relative_to(std).with_suffix("").parts)
                   for p in std.rglob("*.pr"))
    if not files or len(files) != len(set(files)):
        raise ValueError("invalid standard library module inventory")
    (tree / "modules").write_text("\n".join(files))
    (work / "Library.pr").write_text("".join(f"import {m}\n" for m in files) + "fn main() = ()\n")
    for name in sorted(seed.BUNDLES):
        package = source / "packages" / name
        dest = tree / "packages" / name
        shutil.copytree(package / "src", dest / "src")
        shutil.copyfile(package / "prism.toml", dest / "prism.toml")
        names = sorted(".".join(p.relative_to(dest / "src").with_suffix("").parts)
                       for p in (dest / "src").rglob("*.pr"))
        (dest / "modules").write_text("\n".join(names))
    (tree / "packages/list").write_text("\n".join(sorted(seed.BUNDLES)))
    return tree


def regenerate(driver, source, out, *, independent=False):
    if not independent:
        require_library(source / "lib")
    out.mkdir()
    archive(source, out / "seed.tar.gz")
    with TemporaryDirectory() as folder:
        work = Path(folder)
        tree = prepare(source, work)
        env = environment(work, link_tools(work))
        del env["PRISM_FRONTEND"]
        env["PRISM_CC"] = str(Path(shutil.which(CC)).absolute())
        with driver.open("rb") as executable:
            split = executable.read(2) == b"#!"
        if split:
            frontend = driver.with_name("frontend")
        else:
            frontend = work / "bin/frontend"
            frontend.parent.mkdir()
            frontend.symlink_to(driver.resolve())
        with (out / "library.schemes").open("wb") as stream:
            subprocess.run([frontend, "schemes", "--lib", tree / "lib", "Library.pr"],
                           stdout=stream, check=True, cwd=work, env=env)
        shutil.copyfile(Path(__file__).with_name("BootstrapInputs.pr"), work / "Inputs.pr")
        subprocess.run([driver, "build", "Inputs.pr", "-o", "inputs-tool", "--backend-opt", "0"],
                       check=True, cwd=work, env=env)
        subprocess.run([work / "inputs-tool", tree, out, "" if independent else seed.STANDARD],
                       check=True, cwd=work, env=env)
    schema, current = (out / "library.index").read_text().splitlines()[0].split("\t")
    if schema != "prism.checked-library/2" or (not independent and current != PUBLISHED_ROOT):
        raise ValueError("unexpected checked library identity")
    report = migration(seed.ROOT / "src/Semantic/Prelude.pr",
                       (out / "library.abi").read_text(), current)
    (out / "library.migration").write_text(report)
    for file in sorted(out.iterdir()):
        print(file.name, sha256(file.read_bytes()).hexdigest())


def stage_native(out, project, image):
    """Consume only the fresh generator output. Do not copy historical groups."""
    manifest = (seed.ROOT / "prism.pr").read_text()
    lock = (out / "prism.lock").read_text().splitlines()
    schema, root = (out / "library.index").read_text().splitlines()[0].split("\t")
    if schema != "prism.checked-library/2" or lock[1].split()[-1] != root:
        raise ValueError("library root differs from package lock")
    expected = migration(project / "src/Semantic/Prelude.pr",
                         (out / "library.abi").read_text(), root)
    if expected != (out / "library.migration").read_text():
        raise ValueError("library migration differs from checked signatures")
    vendor = project / "vendor"
    vendor.mkdir()
    packages = image / "lib/packages"
    packages.mkdir(parents=True)
    hashes = {}
    for row in lock[2:]:
        name, scheme, pin, *_ = row.split()
        pattern = r'(pinned_dependency\(\s*"' + re.escape(name) + r'",\s*")[^"]+(")'
        manifest, count = re.subn(pattern, lambda m: m[1] + scheme + ":" + pin + m[2], manifest)
        if count != 1 or name in hashes:
            raise ValueError(f"invalid compiler dependency {name}")
        bundle = out / (pin + ".bundle")
        hashes[name] = sha256(bundle.read_bytes()).hexdigest()
        shutil.copyfile(bundle, vendor / bundle.name)
        with bundle.open("rb") as stream:
            seed.unpack(stream, packages)
    if hashes.keys() != seed.BUNDLES.keys():
        raise ValueError("incomplete compiler dependencies")
    (project / "prism.pr").write_text(manifest)
    shutil.copyfile(out / "prism.lock", project / "prism.lock")
    shutil.copyfile(out / "prism.lock", image / "lib/compiler.lock")
    for name in ("library.abi", "library.index", "library.migration"):
        shutil.copyfile(out / name, image / name)
    return dict(library=schema, abi=root, packages=hashes,
                migration=sha256(expected.encode()).hexdigest(),
                lock=sha256((out / "prism.lock").read_bytes()).hexdigest(),
                seed=sha256((out / "seed.tar.gz").read_bytes()).hexdigest())


def release_metadata(out):
    """Only promote a complete, compatible set of independently built inputs."""
    rows = (out / "library.migration").read_text().splitlines()[1:]
    if not rows or any(not row.endswith("\tsame-scheme") for row in rows):
        raise ValueError("implicit signatures require migration")
    root = (out / "library.index").read_text().splitlines()[0].split("\t")[1]
    pin = (out / "pin").read_text()
    lock = (out / "prism.lock").read_text().splitlines()
    packages = [line.split() for line in lock[2:]]
    if lock[1].split()[-1] != root or sorted(p[0] for p in packages) != sorted(seed.BUNDLES):
        raise ValueError("release library or packages differ from lock")
    if not all(re.fullmatch("[0-9a-f]{64}", key) for key in [root, pin, *(p[2] for p in packages)]):
        raise ValueError("invalid release digest")
    names = [p[2] + ".bundle" for p in packages]
    names.extend(["library.index", "library.migration", "prism.lock", "seed.tar.gz"])
    return root, pin, names


def refresh_release(source, out):
    """Update the offline bundles and both consumers of their identities together."""
    root, pin, names = release_metadata(out)
    vendor = seed.ROOT / "vendor/release"
    module = seed.ROOT / "src/Semantic/Pin.pr"
    text = module.read_text()
    for name, key in (("library_root", root), ("library_pin", pin)):
        pattern = rf'(pub let {name} =\s*")[0-9a-f]{{64}}"'
        text, count = re.subn(pattern, lambda m: m[1] + key + '"', text)
        if count != 1:
            raise ValueError(f"missing or ambiguous {name}")
    files = {name: (out / name).read_bytes() for name in names}
    # Keep the existing compression when two zlib versions encode the same tar.
    old = (vendor / "seed.tar.gz").read_bytes()
    if gzip.decompress(old) == gzip.decompress(files["seed.tar.gz"]):
        files["seed.tar.gz"] = old
    hashes = {name: sha256(data).hexdigest() for name, data in files.items()}
    with TemporaryDirectory() as tmp:
        seed.extract_sources(BytesIO(files["seed.tar.gz"]), "lib", Path(tmp))
        digest = library_digest(Path(tmp))
    if digest != library_digest(source / "lib"):
        raise ValueError("library changed during release input generation")
    obsolete = [name for name in seed.RELEASE.keys() - hashes.keys() if name.endswith(".bundle")]
    for name in obsolete:
        seed.release_file(name)
    metadata = ('# Generated by scripts/inputs.py --refresh-release.\n'
                f'RELEASE_LIBRARY = "{digest}"\n'
                f'RELEASE_ROOT = "{root}"\n'
                f'RELEASE = {json.dumps(hashes, indent=4)}\n')
    for name, data in files.items():
        (vendor / name).write_bytes(data)
    module.write_text(text)
    (seed.ROOT / "scripts/release_pins.py").write_text(metadata)
    for name in obsolete:
        (vendor / name).unlink()


def verify_release(out):
    """Match the shipped source closure without depending on the gzip version."""
    root, closure, names = release_metadata(out)
    if root != seed.RELEASE_ROOT or set(names) != seed.RELEASE.keys():
        raise ValueError("release inventory differs")
    for name in names:
        pinned = seed.release_file(name).read()
        generated = (out / name).read_bytes()
        if name == "seed.tar.gz":
            pinned, generated = gzip.decompress(pinned), gzip.decompress(generated)
        if generated != pinned:
            raise ValueError(f"release input differs: {name}")
    pin = (seed.ROOT / "src/Semantic/Pin.pr").read_text()
    if any(f'"{key}"' not in pin for key in (root, closure)):
        raise ValueError("release pin differs")


def verify(out):
    seed.checked(out / "prism.lock", seed.LOCK)
    pin = (seed.ROOT / "src/Semantic/Pin.pr").read_text()
    if f'"{(out / "pin").read_text()}"' not in pin:
        raise ValueError("ambient source pin differs")
    for line in (out / "prism.lock").read_text().splitlines()[2:]:
        name, _, digest, *_ = line.split()
        seed.checked(out / (digest + ".bundle"), seed.BUNDLES[name])
    # Compressed bytes can vary with zlib. Compare the normalized tar stream.
    pinned = seed.checked(seed.ROOT / "vendor/seed.tar.gz", seed.SEED)
    if gzip.decompress(pinned.read()) != gzip.decompress((out / "seed.tar.gz").read_bytes()):
        raise ValueError("seed contents differ")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--refresh-release", action="store_true",
                      help="regenerate vendor/release, release_pins.py and Semantic.Pin together")
    mode.add_argument("--check-release", action="store_true")
    mode.add_argument("--independent", action="store_true",
                      help="use the checked source closure instead of the historical v2 ABI")
    args = parser.parse_args()
    if args.check_release:
        require_library(args.source / "lib", release=True)
    regenerate(args.driver.resolve(), args.source.resolve(), args.output.resolve(),
               independent=args.independent or args.check_release or args.refresh_release)
    if args.refresh_release:
        refresh_release(args.source, args.output)
    if args.check_release:
        verify_release(args.output)
    if args.check:
        verify(args.output)
