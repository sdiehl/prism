"""Link a self-hosted compiler, session and embedded resources into one executable."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import seed

ROOT = Path(__file__).resolve().parents[1]


def assets(image, dest):
    # Fixed-width escapes keep arbitrary bytes independent of the host charset.
    escapes = [f"\\{i:03o}" for i in range(256)]
    with dest.open("w", encoding="ascii", newline="\n") as out:
        out.write("static const unsigned char data[] =\n")
        digest = sha256()
        offset = 0
        entries = []
        for name in ("lib", "runtime"):
            for path in sorted((image / name).rglob("*")):
                if path.is_symlink() or not (path.is_file() or path.is_dir()):
                    raise ValueError(f"unsafe resource {path}")
                if path.is_dir():
                    continue
                content = path.read_bytes()
                key = json.dumps(path.relative_to(image).as_posix())
                digest.update(key.encode() + len(content).to_bytes(8, "big") + content)
                entries.append(f"    {{{key}, {offset}, {len(content)}}},\n")
                offset += len(content)
                for start in range(0, len(content), 128):
                    out.write('"' + ''.join(escapes[b] for b in content[start:start+128]) + '"\n')
        out.write(";\nstatic const struct asset files[] = {\n")
        out.writelines(entries)
        out.write("    {NULL, 0, 0}\n};\n")
        out.write(f'static const char asset_id[] = "{digest.hexdigest()}";\n')


def link(source, image, work, cc, backend_opt, *, extra_objects=()):
    runtime = image / "runtime"
    assets(image, work / "assets.inc")
    # Supply the runtime's normal argv and stack setup under a private name.
    # This replaces prism_io.o from the archive for the compiler only.
    seed.sources("runtime", work / "rt", release=True)
    darwin = sys.platform == "darwin"
    gc = "-Wl,-dead_strip" if darwin else "-Wl,--gc-sections"
    objects = []
    for unit, flags in [
        ("prism.ll", ["-Wno-override-module", f"-O{backend_opt}"]),
        ("rt/prism_io.c", ["-O2", "-Dmain=prism_runtime_main"]),
        (source / "src/Runtime/store_host.c", ["-O2", "-Dmain=prism_store_main"]),
        (source / "single/entry.c", ["-O2", "-I."]),
    ]:
        obj = Path(unit).stem + ".o"
        subprocess.run([cc, *flags, "-ffp-contract=off", "-ffunction-sections",
                        "-fdata-sections", "-c", unit, "-o", obj], cwd=work, check=True)
        objects.append(obj)
    subprocess.run([cc, *objects, *extra_objects, runtime / "libprism_rt.a", runtime / "libprism_libm.a",
                    "-lm", "-pthread", gc, "-o", "prism"], cwd=work, check=True)
    return work / "prism"


def first_edit(previous, work, env):
    """Use a blocking first edit only while bootstrapping the new terminal ABI."""
    with previous.open("rb") as f:
        split = f.read(2) == b"#!"
    if split:
        worker = previous.with_name("frontend")
    else:
        worker = work / "bin/frontend"
        worker.parent.mkdir()
        worker.symlink_to(previous.resolve())
    packet = subprocess.check_output([worker, "--primitives"], cwd=work, env=env, text=True)
    names = {line.split("\t")[1] for line in packet.splitlines() if line.startswith("value\t")}
    if {"prim_terminal_begin", "prim_terminal_finish"} <= names:
        return "FirstEdit.pr"
    if "prim_terminal_read" not in names:
        raise ValueError("predecessor lacks terminal input")
    return "Blocking.pr"


def build(source, image, work, previous, cc, opt=2, backend_opt=2):
    emit(source, image, work, previous, cc, opt)
    return link(source, image, work, cc, backend_opt)


def emit(source, image, work, previous, cc, opt):
    work.mkdir()
    shutil.copytree(source / "src", work / "src")
    for name in ("Local.pr", "Session.pr"):
        shutil.copyfile(source / "single" / name, work / "src/Driver" / name)
    shutil.copyfile(source / "single/Unified.pr", work / "src/Unified.pr")
    shutil.copyfile(source / "terminal/Interactive.pr", work / "src/Interactive.pr")
    manifest = (source / "terminal/prism.pr").read_text()
    (work / "prism.pr").write_text(manifest.replace("src/Interactive.pr", "src/Unified.pr"))
    env = dict(PATH=os.environ["PATH"], HOME=str(work), PRISM_CC=cc,
               PRISM_LIB=str(image / "lib"))
    adapter = first_edit(previous, work, env)
    shutil.copyfile(source / "terminal" / adapter, work / "src/FirstEdit.pr")
    with (work / "prism.ll").open("wb") as out:
        subprocess.run([previous, "dump", "--opt", str(opt), "llvm", "src/Unified.pr"],
                       cwd=work, env=env, stdout=out, check=True)


def strip(path):
    flags = [] if sys.platform == "darwin" else ["--strip-unneeded"]
    subprocess.run(["strip", *flags, path], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--opt", type=int, default=2)
    parser.add_argument("--backend-opt", type=int, default=2)
    args = parser.parse_args()
    image = args.image.resolve(strict=True)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=args.output.parent.resolve()) as tmp:
        binary = build(ROOT, image, Path(tmp) / "build", image / "bin/prism",
                       os.environ.get("PRISM_CC") or "clang", args.opt, args.backend_opt)
        strip(binary)
        binary.replace(args.output)
