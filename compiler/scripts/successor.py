"""Build an installed toolchain from a trusted predecessor and pinned offline inputs."""
import argparse
import json
import tarfile
import re
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from build import ROOT
from native_bootstrap import link_tools, environment
from runtime import CC, libraries, install_tools
import seed
import single_binary
import inputs
import semantic_prelude
from rebuild import tree_digest


def version_file(name):
    version = (ROOT / name).read_text().strip()
    if not re.fullmatch(r"[0-9]+[.][0-9]+[.][0-9]+(?:-[a-z0-9]+(?:[.-][a-z0-9]+)*)?", version):
        raise ValueError(f"invalid {name}")
    return version


def source_version():
    # The lock pins library identity, not the version printed by the compiler.
    version_file("prism-version")
    version = version_file("compiler-version")
    seed.validate()
    return version


def stamp(path, *, independent=False):
    version = version_file("compiler-version") if independent else source_version()
    path.write_text("-- | Version of this compiler, independent of its builder.\n"
                    f'pub let compiler_version : String = "{version}"\n')
    return version


# Recovery releases remain usable after the development version changes.
# The current compiler must also be able to rebuild itself.
RECOVERY_VERSIONS = ("0.38.0", "0.39.0", "0.40.0", "0.41.0", "0.42.0", "0.43.0", "0.44.0")


def predecessor_version(stamp, current):
    for version in (*RECOVERY_VERSIONS, current):
        if stamp == f"prism {version}\n".encode():
            return version
    raise ValueError(f"unsupported predecessor {stamp!r}")


def predecessor_driver(previous):
    """Accept a copied executable or an installation, including split stages."""
    driver = previous if previous.is_file() else previous / "bin/prism"
    if not driver.is_file():
        raise ValueError(f"missing predecessor tool {driver}")
    with driver.open("rb") as stream:
        magic = stream.read(4)
    if magic in (b"\x7fELF", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe"):
        return driver, True
    if previous.is_file() or not magic.startswith(b"#!"):
        raise ValueError("expected a native Prism executable or split installation")
    for name in ("compiler", "frontend"):
        if not (previous / "bin" / name).is_file():
            raise ValueError(f"missing predecessor tool {name}")
    return driver, False


def pinned_resources(image, project):
    seed.sources("lib", image / "lib", release=True)
    semantic_prelude.require_library(image / "lib", release=True)
    lock = seed.release_file("prism.lock").read()
    rows = lock.decode().splitlines()
    if rows[1].split()[-1] != seed.RELEASE_ROOT:
        raise ValueError("release library differs from package lock")
    packages = {}
    for row in rows[2:]:
        name, _, pin, *_ = row.split()
        bundle = pin + ".bundle"
        seed.unpack(seed.release_file(bundle), image / "lib/packages")
        packages[name] = seed.RELEASE[bundle]
    if packages.keys() != seed.BUNDLES.keys():
        raise ValueError("incomplete release packages")
    shim = libraries(image / "runtime")
    shutil.copyfile(project / "src/Stage0.pr", image / "lib/packages/Stage0.pr")
    (image / "lib/compiler.lock").write_bytes(lock)
    shutil.copytree(ROOT / "terminal/System", image / "lib/packages/System", dirs_exist_ok=True)
    return dict(library="prism.checked-library/2", seed=seed.RELEASE["seed.tar.gz"],
                migration=seed.RELEASE["library.migration"], lock=seed.RELEASE["prism.lock"],
                packages=packages, abi=seed.RELEASE_ROOT, int_float=shim)


def assemble(previous, prefix, *, source=None, single=False, split=False):
    if prefix.exists():
        raise ValueError(f"choose a new installation directory: {prefix}")
    driver, unified = predecessor_driver(previous)
    single = single or (unified and source is None and not split)
    if single and source is not None:
        raise ValueError("the single executable requires pinned runtime inputs")
    cc = shutil.which(CC)
    if not cc:
        raise ValueError(f"missing compiler {CC}")
    prefix.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=prefix.parent) as tmp:
        work = Path(tmp)
        project = work / "project"
        shutil.copytree(ROOT / "src", project / "src")
        image = work / "image"
        tools = image / "bin"
        tools.mkdir(parents=True)
        resources = work / "resources" if single else image
        version = stamp(project / "src/Stage0.pr", independent=source is not None)
        # Never inherit a development worker, library, or runtime override.
        env = environment(work, link_tools(work))
        env.pop("PRISM_FRONTEND")
        env["PRISM_CC"] = str(Path(cc).absolute())

        def check_version(driver, version):
            expected = f"prism {version}\n".encode()
            if subprocess.check_output([driver, "--version"], cwd=project, env=env) != expected:
                raise ValueError(f"expected prism {version} from {driver}")

        # Accept the frozen recovery image and the next self-hosted seed.
        # Pin the actual version and tree digest in the build receipt.
        stamp_bytes = subprocess.check_output([driver, "--version"], cwd=project, env=env)
        predecessor = predecessor_version(stamp_bytes, version)
        if source is None:
            for name in ("prism.pr", "prism.lock"):
                shutil.copyfile(ROOT / name, project / name)
            shutil.copytree(ROOT / "vendor", project / "vendor")
            provenance = pinned_resources(resources, project)
        else:
            generated = work / "generated"
            inputs.regenerate(driver, source, generated, independent=True)
            frozen = work / "frozen"
            with tarfile.open(generated / "seed.tar.gz") as archive:
                archive.extractall(frozen, filter="data")
            (frozen / "lib").rename(image / "lib")
            provenance = inputs.stage_native(generated, project, image)
            provenance["int_float"] = libraries(image / "runtime", source=frozen / "runtime")
        semantic_prelude.compatibility(project / "src/Semantic/Prelude.pr")
        provenance["legacy_rows"] = semantic_prelude.ROWS
        if single:
            for directory in ("terminal", "single"):
                shutil.copytree(ROOT / directory, project / directory)
            binary = single_binary.build(project, resources, work / "unified", driver, cc)
            single_binary.strip(binary)
            binary.rename(tools / "prism")
        else:
            shutil.copy2(ROOT / "scripts/prism", tools / "prism")
            shutil.copyfile(project / "src/Stage0.pr", image / "lib/packages/Stage0.pr")
            # The evaluator runs primitives in its own process. Link it and the
            # driver against the same runtime they will use for user programs.
            build_env = dict(env, PRISM_LIB=str(image / "lib"),
                             PRISM_RUNTIME=str(image / "runtime"))
            for unit, name in (("Main", "frontend"), ("Compiler", "compiler")):
                subprocess.run([driver, "build", f"src/{unit}.pr", "--opt", "2",
                                "--backend-opt", "0", "-o", tools / name],
                               cwd=project, env=build_env, check=True)
            install_tools(image, project / "src", env)
        # Both layouts must carry the lock belonging to the installed packages.
        seed.checked(resources / "lib/compiler.lock", provenance["lock"])
        check_version(tools / "prism", version)
        subprocess.run([tools / "prism", "check", "--no-cache", "src/Stage0.pr"],
                       cwd=project, env=env, check=True)
        receipt = dict(predecessor=predecessor, compiler=version, **provenance,
                       source=tree_digest(project / "src"), previous=tree_digest(previous),
                       tools=tree_digest(tools), core_opt=2, backend_opt=2 if single else 0)
        if single:
            receipt.update(layout="single", resources=tree_digest(resources),
                           terminal=tree_digest(project / "terminal"),
                           adapters=tree_digest(project / "single"))
        (image / "build.json").write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
        image.rename(prefix)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    source = sub.add_parser("stamp")
    source.add_argument("path", type=Path)
    build = sub.add_parser("build")
    build.add_argument("previous", type=Path)
    build.add_argument("prefix", type=Path)
    layout = build.add_mutually_exclusive_group()
    layout.add_argument("--split", action="store_true",
                        help="build separate tools even with a unified predecessor")
    layout.add_argument("--single", action="store_true",
                       help="produce bin/prism alone from a split predecessor")
    build.add_argument("--source", type=Path,
                       help="derive a new native library root from an offline source distribution")
    options = parser.parse_args()
    if options.action == "stamp":
        stamp(options.path)
    else:
        assemble(options.previous.resolve(strict=True), options.prefix.resolve(),
                 single=options.single, split=options.split, source=options.source.resolve(strict=True) if options.source else None)
