"""Build just the C libraries, without invoking Cargo or the Rust compiler."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import sys
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from build import OUT, ROOT
import seed

RUNTIME = OUT / "runtime-libs"
CC = os.environ.get("PRISM_CC", "clang")
# The targets of `prism build --target`: C driver and platform.
CROSS = {
    "x86_64-linux-gnu": (("zig", "cc", "-target", "x86_64-linux-gnu.2.39"), "linux"),
    "aarch64-linux-gnu": (("zig", "cc", "-target", "aarch64-linux-gnu.2.39"), "linux"),
    "riscv64-linux-gnu": (("zig", "cc", "-target", "riscv64-linux-gnu.2.39"), "linux"),
    "x86_64-apple-macosx13": ((CC, "--target=x86_64-apple-macosx13"), "darwin"),
}


def stage_units(root):
    """Compile word adapters alongside the private runtime helpers they use."""
    sources = ROOT / "src/Runtime"
    (root / "prism_int.c").rename(root / "prism_int.inc")
    shutil.copyfile(sources / "int_word.c", root / "prism_int.c")
    (root / "prism_tbuf.c").rename(root / "prism_tbuf.inc")
    shutil.copyfile(sources / "tbuf_word.c", root / "prism_tbuf.c")
    shutil.copyfile(sources / "prism_mobile.c", root / "prism_mobile.c")


def libraries(dest=RUNTIME, *, source=None, cc=(CC,), system=sys.platform):
    shim = None
    dest.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=dest) as tmp:
        work = Path(tmp)
        root = work / "runtime"
        if source is None:
            seed.sources("runtime", root, release=True)
        else:
            shutil.copytree(source, root)
            shim = seed.adapt_runtime(root)

        def archive(name, units, flags, shared=()):
            def compile_unit(source):
                obj = work / (source.stem + ".o")
                sections = ["-ffunction-sections", "-fdata-sections"] if system == "linux" else []
                subprocess.run([*cc, "-O2", "-ffp-contract=off", *sections, *flags,
                                "-c", source, "-o", obj], check=True)
                return obj

            with ThreadPoolExecutor(4) as pool:
                objects = list(pool.map(compile_unit, sorted(units)))
            lib = work / name
            subprocess.run([shutil.which("llvm-ar") or "ar", "rcs", lib, *objects, *shared], check=True)
            lib.replace(dest / name)
            return objects

        stage_units(root)
        editor = seed.editor_sources()
        units = [*root.glob("prism_*.c"), ROOT / "src/Runtime/prism_terminal.c",
                 ROOT / "src/Runtime/prism_foreign.c", ROOT / "src/Runtime/prism_timer.c", editor / "linenoise.c"]
        objects = archive("libprism_rt.a", units, ["-I", root, "-I", editor])
        # A separate link surface keeps unsupported capabilities unresolved.
        # New host units require an explicit review before joining this list.
        replay = dest / "replay"
        replay.mkdir(exist_ok=True)
        shared = {"prism_" + name for name in (
            "arena", "array", "buffer", "effect", "int", "kont", "libm",
            "mem", "simd", "sort", "string", "tbuf")}
        archive("replay.a", [ROOT / "src/Runtime/replay.c", root / "prism_float.c"],
                ["-I", root, "-Dprism_print_float=live_print_float"],
                [obj for obj in objects if obj.stem in shared])
        (dest / "replay.a").replace(replay / "libprism_rt.a")
        shutil.copyfile(editor / "LICENSE", dest / "LICENSE.linenoise")
        archive("libprism_libm.a", (root / "libm").glob("*.c"),
                ["-include", root / "prism_libm_rename.h"])
        shutil.copyfile(dest / "libprism_libm.a", replay / "libprism_libm.a")
    (dest / seed.WASM_RUNTIME).write_bytes(seed.wasm_runtime())
    for loader in (ROOT / "src/Runtime/wasm").glob("*.mjs"):
        shutil.copy2(loader, dest)
    return shim


def cross_libraries(runtime, triple):
    """Add one target beside the host libraries, where `prism build --target` looks."""
    cc, system = CROSS[triple]
    dest = runtime / triple
    dest.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=runtime) as tmp:
        libraries(Path(tmp), cc=cc, system=system)
        for name in ("libprism_rt.a", "libprism_libm.a", "LICENSE.linenoise"):
            (Path(tmp) / name).replace(dest / name)


def install_tools(image, source, env):
    """Install the POSIX store adapter and build the REPL with the new compiler."""
    subprocess.run([CC, "-Os", ROOT / "src/Runtime/store_host.c",
                    "-o", image / "bin/store-host"], check=True)
    terminal = ROOT / "terminal"
    shutil.copytree(terminal / "System", image / "lib/packages/System", dirs_exist_ok=True)
    with TemporaryDirectory(dir=image.parent) as tmp:
        project = Path(tmp)
        shutil.copytree(source, project / "src")
        shutil.copyfile(terminal / "Interactive.pr", project / "src/Interactive.pr")
        shutil.copyfile(terminal / "FirstEdit.pr", project / "src/FirstEdit.pr")
        # Keep the temporary sources out of any enclosing development package.
        shutil.copyfile(terminal / "prism.pr", project / "prism.pr")
        tools = image / "bin"
        clean = {k: v for k, v in env.items() if k not in
                 ("PRISM_FRONTEND", "PRISM_HOME", "PRISM_LIB", "PRISM_RUNTIME")}
        subprocess.run([tools / "prism", "build", "src/Interactive.pr",
                        "--backend-opt", "z", "-o", tools / "repl"],
                       cwd=project, env=clean, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", action="append", choices=CROSS, default=[],
                        help="add this target to an existing runtime directory (repeatable)")
    parser.add_argument("runtime", nargs="?", type=Path, default=RUNTIME)
    args = parser.parse_args()
    for triple in args.target:
        cross_libraries(args.runtime, triple)
    if not args.target:
        libraries(args.runtime)
