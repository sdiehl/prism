"""Replay a sealed compiler generation experiment outside the working tree."""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import re
import shutil
import statistics
import subprocess
import tempfile
import zipfile

ROUTES = ("baseline", "improved", "second")
ORDER = ROUTES + ROUTES[::-1]
ARGS = ("machine", "--opt", "2", "--lib", "lib")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inventory(root):
    result = {}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), f"unexpected link {path}")
        if not path.is_dir() and path != root / "manifest.json":
            require(path.is_file(), f"unexpected entry {path}")
            result[path.relative_to(root).as_posix()] = digest(path)
    return result


def pack(root, output):
    """Seal a prepared experiment without modifying the evidence directory."""
    require(not output.resolve().is_relative_to(root.resolve()), "archive must be outside inputs")
    files = inventory(root)
    manifest = json.dumps(files, indent=2, sort_keys=True) + "\n"
    with zipfile.ZipFile(output, "x") as archive:
        def add(name, data):
            # No host metadata, absolute paths or executable permissions.
            entry = zipfile.ZipInfo("aurora/" + name)
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, compress_type=zipfile.ZIP_DEFLATED)
        for name, checksum in files.items():
            data = (root / name).read_bytes()
            require(hashlib.sha256(data).hexdigest() == checksum, f"changed while packing: {name}")
            add(name, data)
        add("manifest.json", manifest)
    print(digest(output), output)


def verify(root):
    manifest = json.loads((root / "manifest.json").read_bytes())
    actual = inventory(root)
    if actual != manifest:
        bad = sorted(k for k in actual.keys() | manifest.keys() if actual.get(k) != manifest.get(k))
        raise ValueError(f"changed bundle files: {bad}")


def timing(text):
    def field(pattern):
        value, = re.findall(pattern, text, re.M)
        return value
    return float(field(r"^\s*([0-9.]+) real ")), int(field(r"^\s*(\d+)  instructions retired"))


def counters(text):
    rows = {}
    for value, key in re.findall(r"^(?:prism: )?(\d+) (.+)$", text, re.M):
        require(key not in rows, f"duplicate counter {key}")
        rows[key] = int(value)
    require(rows.get("cells leaked") == 0, "missing leak check or nonzero leaks")
    return [rows[key] for key in ("cells allocated", "cell bytes allocated", "closures allocated")]


def report(records):
    files = sorted(records.glob("*.time"), key=lambda p: int(p.name.split(".")[1]))
    require(tuple(p.name.split(".")[0] for p in files) == ORDER, "wrong trial order")
    results = {}
    for name in ROUTES:
        samples = [timing(p.read_text()) for p in files if p.name.startswith(name + ".")]
        results[name] = [*(statistics.mean(x) for x in zip(*samples)),
                         *counters((records / (name + ".log")).read_text())]
    return dict(fields=["seconds", "instructions", "cells", "bytes", "closures"], means=results)


def compile_ir(root, work, name, probe):
    subprocess.run(["clang", "-O0", "-Wno-override-module", name + ".ll", root / probe,
                    root / "runtime/libprism_rt.a", root / "runtime/libprism_libm.a",
                    "-lm", "-pthread", "-o", name], cwd=work, check=True)


def instrument(root, work, name):
    source = (work / (name + ".ll")).read_bytes()
    require(b"@prism_alloc_closure(" in source, "no closure allocator")
    (work / "counted.ll").write_bytes(source.replace(b"@prism_alloc_closure(", b"@count_closure("))
    compile_ir(root, work, "counted", "count.c")


def measure(folder, exe, entry, measured):
    cmd = [exe, *ARGS, entry]
    settings = dict(PATH="/usr/bin:/bin", HOME=str(folder))
    if measured:
        cmd = ["/usr/bin/time", "-l", *cmd]
    else:
        settings.update(PRISM_CHECK_LEAKS="1", PRISM_ALLOC_STATS="1", PRISM_REUSE_STATS="1")
    out = folder / "compiler.ll"
    with out.open("wb") as stream:
        proc = subprocess.run(cmd, cwd=folder, env=settings, stdout=stream, stderr=subprocess.PIPE)
    text = proc.stderr.decode()
    require(proc.returncode == 0, f"{entry} failed with {exe} ({proc.returncode}): {text}")
    require(out.stat().st_size > 0, f"empty IR for {entry}")
    return digest(out), text


def proof_check(root, frontend=None, source=None):
    # Run the bundled checker as a separate process. Even on a read-only
    # extraction it must not generate bytecode inside the sealed inputs.
    import sys
    cmd = [sys.executable, "-B", "verify_scheduled.py"]
    if frontend:
        cmd += ["--frontend", frontend, "--source", source, "--lib", root / "lib"]
    else:
        cmd += ["--model-only"]
    subprocess.run(cmd, cwd=root / "proof", check=True, stdout=sys.stdout)


def replay(root, work, trials=False):
    require((platform.system(), platform.machine()) == ("Darwin", "arm64"),
            "the bundled seed and runtime require Apple Silicon macOS")
    records = root / "records"
    hashes = {name: sha for sha, name in (line.split() for line in
              (records / "expected").read_text().splitlines())}
    env = dict(PATH="/usr/bin:/bin", HOME=str(work))
    for part in ("src", "lib"):
        shutil.copytree(root / part, work / part)
    shutil.copyfile(root / "seed", work / "seed")
    (work / "seed").chmod(0o700)
    candidate = work / "candidate"
    shutil.copytree(work / "src", candidate / "src")
    shutil.copytree(root / "overlay", candidate / "src", dirs_exist_ok=True)
    shutil.copytree(work / "lib", candidate / "lib")

    def build(parent, key, folder, expected=None, link=True):
        print("Building", key, flush=True)
        ir = folder / (Path(key).name + ".ll")
        with ir.open("wb") as out:
            subprocess.run([parent, *ARGS, "src/Main.pr"], cwd=folder, env=env,
                           stdout=out, check=True)
        require(digest(ir) == hashes[(expected or key) + ".ll"], f"IR mismatch for {key}")
        if link:
            compile_ir(root, folder, ir.stem, "probe.c")
        return ir.with_suffix("")

    base = build(work / "seed", "baseline", work)
    first = build(base, "improved", work)
    build(first, "first-repeat", work, "improved", False)
    new = build(first, "candidate/stage1", candidate)
    build(new, "second", work)
    self_host = build(new, "candidate/stage2", candidate)
    proof_check(root, self_host, candidate / "src")
    build(self_host, "candidate/stage3", candidate, link=False)
    require(hashes["candidate/stage2.ll"] == hashes["candidate/stage3.ll"], "fixed point failed")

    def run(exe, measured):
        checksum, text = measure(work, work / exe, "src/Compiler.pr", measured)
        require(checksum == hashes["observed.out"], f"compiler output mismatch for {exe}")
        return text

    for name in ROUTES:
        print("Counting", name, flush=True)
        instrument(root, work, name)
        observed = run("counted", False)
        require(counters(observed) == counters((records / (name + ".log")).read_text()),
                f"counter mismatch for {name}: {observed}")
        print(observed, flush=True)
    if trials:
        for name in ORDER:
            seconds, instructions = timing(run(name, True))
            print(name, seconds, instructions, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--rebuild", action="store_true")
    parser.add_argument("--time", action="store_true", help="also run six uninstrumented builds")
    parser.add_argument("--proof", action="store_true")
    parser.add_argument("--pack", type=Path, help="seal a prepared evidence directory")
    args = parser.parse_args()
    root = args.folder.resolve()
    if args.pack:
        if args.proof or args.rebuild or args.time:
            parser.error("--pack cannot be combined with replay")
        pack(root, args.pack)
        return
    verify(root)
    print(json.dumps(report(root / "records"), indent=2), flush=True)
    if args.proof:
        proof_check(root)
    if args.rebuild or args.time:
        with tempfile.TemporaryDirectory() as tmp:
            replay(root, Path(tmp), args.time)
    verify(root)


if __name__ == "__main__":
    main()
