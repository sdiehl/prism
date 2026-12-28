"""Locate and copy the two installed bootstrap layouts without live ancestors."""
import shutil

MANIFESTS = ("prism.pr", "prism.toml")
PACKAGE = "prism-in-prism"


def seat(stage):
    stage = stage.resolve()
    nested = stage / PACKAGE
    if (nested / "compiler").is_file():
        return nested
    return stage


def packaged(stage):
    return any((stage / name).is_file() for name in MANIFESTS)


def check_ancestors(path):
    for ancestor in (path, *path.parents):
        if packaged(ancestor):
            raise ValueError(f"unpackaged input would inherit {ancestor}")


def inputs(stage):
    """Map frozen paths to paths relative to the stage, excluding build products."""
    paths = [stage / name for name in ("src", "lib", "runtime")]
    if packaged(stage):
        paths.extend(stage / name for name in MANIFESTS if (stage / name).is_file())
        # Pinned builds must resolve the frozen lock and bundles again, never
        # the unpacked sources below target/ from a previous build.
        paths.extend(stage / name for name in ("prism.lock", "vendor") if (stage / name).exists())
        if stage.name == PACKAGE and not (stage / "prism.lock").exists():
            dependency = stage.parent / "prism/packages/llvm"
            if not packaged(dependency) or not (dependency / "src").is_dir():
                raise ValueError(f"missing frozen LLVM package at {dependency}")
            paths.append(dependency)
            return stage.parent, paths
    return stage, paths


def copy_inputs(stage, dest):
    root, paths = inputs(stage)
    if not packaged(stage):
        check_ancestors(dest)
    for source in paths:
        target = dest / source.relative_to(root)
        if source.is_symlink():
            raise ValueError(f"unexpected input link {source}")
        if source.is_dir():
            shutil.copytree(source, target, symlinks=True)
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, target)
    for link in dest.rglob("*"):
        if link.is_symlink() and (link.readlink().is_absolute() or not link.resolve().is_relative_to(dest)):
            raise ValueError(f"link escapes frozen inputs: {link}")
    return dest / stage.relative_to(root)
