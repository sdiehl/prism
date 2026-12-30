"""Rebuild the two compiler tools from the published project pack."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from project_roundtrip import COMPILER, driver
from project_pack import TOOLS, restore, unpack


def rebuild(run, restored_run, project, packed, work, entry, level, backend_opt):
    tool = TOOLS[entry]
    source = work / "source"
    restored = work / "restored"
    # Build in two fresh directories. The restored side gets no Prism
    # source, manifest, lock or previous build output from the checkout.
    shutil.copytree(project / "src", source / "src")
    for name in ("prism.pr", "prism.lock"):
        shutil.copyfile(project / name, source / name)
    shutil.copytree(project / "vendor", source / "vendor")
    restore(restored_run, packed, entry, restored)

    def build(run, root):
        run("build", f"src/{entry}", "--backend", "llvm", "--opt", level,
            "--backend-opt", backend_opt, "-o", tool, cwd=root)
        return (root / tool).read_bytes()

    with ThreadPoolExecutor(max_workers=2) as pool:
        original, recovered = pool.map(build, [run, restored_run], [source, restored])
    if original != recovered:
        raise AssertionError(f"{tool} differs: {sha256(original).hexdigest()} vs "
                             f"{sha256(recovered).hexdigest()}")
    print(f"{tool} byte-identical {sha256(original).hexdigest()}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--project", type=Path, default=COMPILER)
    parser.add_argument("--opt", default="2")
    parser.add_argument("--backend-opt", default="2")
    args = parser.parse_args()
    image = args.image.resolve(strict=True)
    run = driver(image)
    with TemporaryDirectory() as temp:
        work = Path(temp)
        packed = work / "packed"
        unpack(args.archive, packed)
        restored_run = driver(image, packed / "inputs/lib")
        for entry in TOOLS:
            print(f"Rebuilding {entry} from source and pack", flush=True)
            rebuild(run, restored_run, args.project.resolve(), packed, work / entry, entry,
                    args.opt, args.backend_opt)


if __name__ == "__main__":
    main()
