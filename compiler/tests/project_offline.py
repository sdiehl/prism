"""Freeze the build inputs that accompany a compiler graph, then rebuild offline.

The release pack remains target independent. A separate, trusted build digest
binds that pack to a host, predecessor and build recipe. Only the graph supplies
src/, the package configuration, vendor files and the installed library.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

from project_pack import ENTRIES, PROBES, restore, unpack

SCHEMA = "prism.compiler-build/1"
RECIPE = ["scripts/successor.py", "build", "{seed}", "{image}", "--split"]
ENV = {"LC_ALL": "C", "TZ": "UTC"}
SCRIPTS = ("build", "frozen_stage", "inputs", "native_bootstrap", "rebuild", "runtime",
           "seed", "semantic_prelude", "single_binary", "successor", "browser", "doc_examples")
SUPPORT = ("prism-version", "compiler-version", "scripts/prism", "terminal", "single",
           "browser", *("scripts/" + name + ".py" for name in SCRIPTS))
ENTRY_POINTS = {
    "src/Main.pr": "frontend", "src/Compiler.pr": "driver", "src/Browser.pr": "browser",
    "src/Emit.pr": "emitter", "src/Driver.pr": "bootstrap", "src/Infer.pr": "artifact reader",
    "single/Unified.pr": "unified driver", "terminal/Interactive.pr": "REPL",
}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def files(root):
    return {str(p.relative_to(root)): digest(p) for p in sorted(root.rglob("*")) if p.is_file()}


def compare(expected, actual, label):
    for name in sorted(expected.keys() | actual.keys()):
        if name not in actual:
            raise ValueError(f"missing {label} {name}")
        if name not in expected:
            raise ValueError(f"unexpected {label} {name}")
        if actual[name] != expected[name]:
            raise ValueError(f"different {label} {name}: {actual[name]} != {expected[name]}")


def tool_path():
    return os.pathsep.join(dict.fromkeys([str(Path(shutil.which("clang")).parent),
                                          "/usr/bin", "/bin"]))


def host():
    tools = {}
    for name in ("clang", "ld", "as", "llvm-ar", "ar", "xcrun", "dsymutil"):
        exe = shutil.which(name, path=tool_path())
        if exe:
            tools[name] = digest(Path(exe))
    if sys.platform == "darwin":
        tools["sdk"] = subprocess.check_output(["xcrun", "--show-sdk-version"], text=True).strip()
    return dict(system=platform.system(), machine=platform.machine(), python=platform.python_version(),
                target=subprocess.check_output(["clang", "-dumpmachine"], text=True).strip(),
                clang=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
                tools=tools, env=ENV, recipe=RECIPE, core_opt=2, backend_opt=0)


def inventory(project):
    # Resolve the shared Lean modules, whose source links are outside compiler/.
    paths = [project / "src", project / "prism.pr", project / "prism.lock"]
    paths += [project / name for name in SUPPORT]
    result = {}
    entries = set()
    for path in paths:
        for file in sorted(path.rglob("*")) if path.is_dir() else [path]:
            if file.is_dir():
                continue
            name = str(file.relative_to(project))
            result[name] = digest(file)
            if file.suffix == ".pr" and re.search(r"^(?:pub )?fn main\(", file.read_text(), re.M):
                entries.add(name)
    if entries != ENTRY_POINTS.keys():
        raise ValueError(f"unclassified compiler entry points: {sorted(entries ^ ENTRY_POINTS.keys())}")
    return result


def roots(graph):
    result = {}
    names = {entry + "/index/canonical" for entry in ENTRIES}
    with tarfile.open(graph, "r:") as archive:
        for item in archive:
            if item.name in names:
                entry = item.name.split("/")[0]
                version, root, projection = archive.extractfile(item).read().decode().splitlines()
                if version != "prism.project-store/2":
                    raise ValueError(f"{entry} has no stored Core bodies")
                result[entry] = dict(root=root.split("\t")[1], projection=projection.split("\t")[1])
    if result.keys() != set(ENTRIES):
        raise ValueError("incomplete graph root set")
    return result


def freeze(project, seed, graph, dest):
    sources = inventory(project)
    for name in ("bin/prism", "bin/compiler", "bin/frontend", "bin/store-host",
                 "runtime/libprism_rt.a", "lib/compiler.lock", "build.json"):
        if not (seed / name).is_file():
            raise ValueError(f"split seed required, missing {name}")
    dest.mkdir(parents=True)
    payload = dest / "payload"
    for name in sources:
        if not name.startswith("src/") and name not in ("prism.pr", "prism.lock"):
            target = payload / "project" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(project / name, target)
    for name in ("bin", "runtime"):
        shutil.copytree(seed / name, payload / "seed" / name)
    shutil.copyfile(seed / "build.json", payload / "seed/build.json")
    shutil.copyfile(graph, payload / "graph.tar")
    manifest = dict(schema=SCHEMA, host=host(), entries=ENTRY_POINTS, project=sources,
                    generations=roots(payload / "graph.tar"),
                    payload=files(payload), library=files(seed / "lib"))
    output = dest / "build.json"
    output.write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    return digest(output)


def object_path(generation, key):
    if not re.fullmatch("[0-9a-f]{64}", key):
        raise ValueError("invalid Core object address")
    return generation / "objects" / key[:2] / key[2:]


def core_bodies(generation):
    rows = (generation / "index/names").read_text().splitlines()
    key, = [row.split("\t")[2] for row in rows if row.startswith("core\t")]
    index = object_path(generation, key).read_text().splitlines()
    return {row.split("\t")[2] for row in index[1:]}


def check_bodies(generation):
    bodies = core_bodies(generation)
    if not bodies:
        raise ValueError("empty Core index")
    for key in sorted(bodies):
        if not object_path(generation, key).is_file():
            raise ValueError(f"missing Core body {key} in {generation.name}")
    return bodies


def missing_control(seed, packed, work):
    # Exercise the installed checkout implementation, independent of the
    # archive digest and the inventory reader. Remove a real indexed body.
    entry = "QueryGraph.pr"
    generation = packed / entry
    body = object_path(generation, min(check_bodies(generation)))
    saved = work / "withheld"
    body.rename(saved)
    dest = work / "incomplete"

    def refused(*args, cwd):
        proc = subprocess.run([seed / "bin/prism", *args], cwd=cwd, capture_output=True, text=True)
        if proc.returncode <= 0 or f"incomplete store: missing {body}" not in proc.stderr:
            raise AssertionError(f"wrong missing-body verdict: {proc.returncode} {proc.stderr}")
        if any(dest.rglob("*.pr")):
            raise AssertionError("incomplete checkout published source")
        print(f"Refused missing Core object {body.parent.name}{body.name}", flush=True)
        return ""

    try:
        restore(refused, packed, entry, dest)
    finally:
        saved.rename(body)


def materialize(work, payload, manifest):
    packed = work / "packed"
    unpack(payload / "graph.tar", packed)
    seed = work / "seed"
    shutil.copytree(payload / "seed", seed)
    shutil.copytree(packed / "inputs/lib", seed / "lib")
    compare(manifest["library"], files(seed / "lib"), "seed library input")
    for tool in (seed / "bin").iterdir():
        tool.chmod(0o755)
    project = work / "project"
    shutil.copytree(payload / "project", project)
    (project / "scripts/prism").chmod(0o755)

    def run(*args, cwd):
        return subprocess.check_output([seed / "bin/prism", *args], cwd=cwd, text=True, timeout=900)

    missing_control(seed, packed, work)
    reached = set()
    probes = {"src/" + p for p in PROBES}
    for entry in ENTRIES:
        generation = packed / entry
        bodies = check_bodies(generation)
        scratch = work / "trees" / entry
        restore(run, packed, entry, scratch)
        # A module shared by multiple roots has to agree in all of them.
        for name, value in files(scratch).items():
            if name.startswith("vendor/") or name in probes:
                continue
            if manifest["project"].get(name) != value:
                raise ValueError(f"source differs from build manifest: {entry}/{name}")
            if name not in reached:
                target = project / name
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(scratch / name, target)
                reached.add(name)
        print(f"{entry}: {len(bodies)} Core bodies", flush=True)
    compare(manifest["project"], files(project), "compiler input")
    shutil.copytree(packed / "inputs/vendor", project / "vendor")
    return project, seed


def load(bundle, expected):
    path = bundle / "build.json"
    if digest(path) != expected:
        raise ValueError("build manifest differs from requested root")
    manifest = json.loads(path.read_bytes())
    if manifest["schema"] != SCHEMA or manifest["host"] != host():
        raise ValueError("incompatible compiler build host or recipe")
    compare(manifest["payload"], files(bundle / "payload"), "build object")
    if roots(bundle / "payload/graph.tar") != manifest["generations"]:
        raise ValueError("graph roots differ from build manifest")
    return manifest


def build(project, seed, output, env=None):
    print("Building split installation", flush=True)
    command = [arg.format(seed=seed, image=output) for arg in RECIPE]
    subprocess.run([sys.executable, "-B", *command], cwd=project, check=True, env=env)
    receipt = json.loads((output / "build.json").read_bytes())
    settings = host()
    for key in ("core_opt", "backend_opt"):
        if receipt[key] != settings[key]:
            raise ValueError(f"unexpected build setting {key}")


def isolated(work, checkout):
    # Refuse to silently run connected on hosts without process isolation.
    if sys.platform == "darwin":
        return ["/usr/bin/sandbox-exec", "-D", f"CHECKOUT={checkout}", "-p",
                '(version 1)(allow default)(deny network*)'
                '(deny file-read* (subpath (param "CHECKOUT")))']
    if sys.platform == "linux":
        empty = work / "empty"
        empty.mkdir()
        return ["unshare", "--user", "--map-root-user", "--mount", "--net", "--",
                "/bin/sh", "-ec", 'mount --bind "$1" "$2"; shift 2; exec "$@"',
                "isolate", empty, checkout]
    raise ValueError("offline rebuild requires macOS or Linux")


def clean_env(work):
    home, tmp = work / "home", work / "tmp"
    home.mkdir()
    tmp.mkdir()
    return dict(ENV, PATH=tool_path(), HOME=str(home), TMPDIR=str(tmp))


def rebuild(bundle, expected, output):
    if output.exists() or output.is_symlink():
        raise ValueError(f"choose a new destination: {output}")
    here = Path(__file__).resolve().parent
    checkout = here.parents[1]
    with TemporaryDirectory() as folder:
        work = Path(folder).resolve()
        if work.is_relative_to(checkout):
            raise ValueError("TMPDIR must be outside the checkout")
        shutil.copytree(bundle, work / "bundle")
        for script in ("project_offline.py", "project_pack.py"):
            shutil.copyfile(here / script, work / script)
        command = isolated(work, checkout) + [
            sys.executable, "-B", "-s", "project_offline.py", "_restore", expected, here.parent]
        # Clang probes its diagnostic descriptor. It must not refer to a
        # log in the checkout, which is unreadable inside the sandbox.
        with subprocess.Popen(command, cwd=work, env=clean_env(work), stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True) as process:
            for line in process.stdout:
                print(line, end="", flush=True)
            if process.wait():
                raise SystemExit(process.returncode)
        output.parent.mkdir(parents=True, exist_ok=True)
        shutil.move(work / "image", output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    capture = commands.add_parser("freeze")
    capture.add_argument("seed", type=Path)
    capture.add_argument("graph", type=Path)
    capture.add_argument("bundle", type=Path)
    offline = commands.add_parser("rebuild")
    offline.add_argument("bundle", type=Path)
    offline.add_argument("root")
    offline.add_argument("output", type=Path)
    worker = commands.add_parser("_restore")
    worker.add_argument("root")
    worker.add_argument("checkout", type=Path)
    tracked = commands.add_parser("tracked")
    tracked.add_argument("seed", type=Path)
    tracked.add_argument("output", type=Path)
    gate = commands.add_parser("compare")
    gate.add_argument("tracked", type=Path)
    gate.add_argument("recovered", type=Path)
    args = parser.parse_args()
    if args.action == "freeze":
        print(freeze(Path(__file__).resolve().parents[1], args.seed, args.graph, args.bundle))
    elif args.action == "rebuild":
        rebuild(args.bundle, args.root, args.output)
    elif args.action == "tracked":
        with TemporaryDirectory() as tmp:
            build(Path(__file__).resolve().parents[1], args.seed.resolve(), args.output.resolve(),
                  clean_env(Path(tmp)))
    elif args.action == "compare":
        original = files(args.tracked)
        for name in ("prism", "compiler", "frontend", "repl", "store-host"):
            if not os.access(args.recovered / "bin" / name, os.X_OK):
                raise ValueError(f"missing executable {name}")
        compare(original, files(args.recovered), "installed artifact")
        print(f"{len(original)} byte-identical files")
    else:
        work = Path.cwd()
        if os.access(args.checkout / "compiler-version", os.R_OK):
            raise ValueError("live checkout is still readable")
        manifest = load(work / "bundle", args.root)
        project, seed = materialize(work, work / "bundle/payload", manifest)
        build(project, seed, work / "image")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        raise SystemExit(str(error)) from error
