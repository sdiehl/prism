"""Local projection store. Persist data only. Build executables in a private work tree."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from time import perf_counter_ns as clock

from build_inputs import digest, tree_digest
from projection import PACKAGE, observe

FLAGS = ["--backend", "llvm", "-O2", "--backend-opt", "2"]
HARNESS = PACKAGE / "tests/workload"
LAYOUT = (3, 8, "fresh")


def hash_parts(*parts):
    return hashlib.sha256(json.dumps(parts, separators=(",", ":")).encode()).hexdigest()


def inputs(driver, cc):
    image = driver.parents[1]
    # Single-file releases embed the library and runtime. Split images
    # additionally depend on the siblings of bin/.
    siblings = []
    if (image / "runtime/libprism_rt.a").is_file():
        siblings = [image / name for name in ("lib", "runtime", "bin")]
    tool = hash_parts(digest(driver), digest(cc), FLAGS)
    library = hash_parts(digest(driver), *(tree_digest(f) for f in siblings))
    specializer = hash_parts(tree_digest(PACKAGE / "src"), digest(PACKAGE / "examples/Blocks.pr"),
                             digest(HARNESS / "Blocks.pr.in"), digest(HARNESS / "Specialized.pr.in"))
    return (subprocess.check_output([cc, "-dumpmachine"], text=True).strip(), tool, library, specializer)


def checked_key(text):
    if not re.fullmatch("[0-9a-f]{64}", text):
        raise ValueError("invalid content address")
    return text


def publish(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        staged = Path(tmp) / "data"
        staged.write_bytes(data)
        try:
            os.link(staged, path)
        except FileExistsError:
            if path.read_bytes() != data:
                raise ValueError("inconsistent content at " + str(path))


def run_tool(driver, *args):
    subprocess.run([driver, *args], check=True, timeout=180)


def setup(driver, work):
    source = work / "src"
    shutil.copytree(PACKAGE / "src", source)
    shutil.copy(PACKAGE / "examples/Blocks.pr", source / "Blocks.pr")
    start = clock()
    run_tool(driver, "build", source / "Blocks.pr", *FLAGS, "-o", work / "generator")
    mid = clock()
    shutil.copy(HARNESS / "Interpreted.pr.in", source / "Engine.pr")
    shutil.copy(HARNESS / "Blocks.pr.in", source / "Run.pr")
    run_tool(driver, "build", source / "Run.pr", *FLAGS, "-o", work / "reference")
    return dict(generator_ns=mid-start, reference_ns=clock()-mid)


class Store:
    def __init__(self, driver, work, root):
        self.driver, self.work, self.root = driver, work, root
        self.loaded = {}
        self.answers = {}

    def answer(self, world, feed, evidence, layout=LAYOUT):
        # Revalidate static premises even for an exact answer hit. Only the
        # scalar can be shared. Owner, site counts and IR belong to this edit.
        binary, proof = self.obtain(world, layout)
        ready = clock()
        rows = digest(feed)
        if rows != evidence["rows"]:
            raise ValueError("changed block rows")
        key = (proof["content"], rows)
        hit = key in self.answers
        traversal = None
        if hit:
            peak = self.answers[key]
        else:
            peak, traversal = map(int, observe(binary, feed, timeout=180).split())
            if traversal < 0:
                raise ValueError("negative traversal time")
        if peak != evidence["peak"]:
            raise ValueError("block charge disagrees with site sum")
        self.answers[key] = peak
        proof.update(answer_hit=hit, answer_key=hash_parts(*key))
        return peak, traversal, proof, ready

    def why(self, world, content, layout=LAYOUT):
        path = self.root / "objects" / checked_key(content)
        return json.loads(observe(self.work / "generator", *map(str, layout), *world,
                                  "why", content, path))

    def obtain(self, world, layout=LAYOUT):
        start = clock()
        args = [self.work / "generator", *map(str, layout), *world]
        key = checked_key(observe(*args).decode())
        index = self.root / "inputs" / key
        hit = index.is_file()
        if hit:
            content = checked_key(index.read_text())
        else:
            found, address, packet = observe(*args, "emit").split(b"\n", 2)
            if found.decode() != key:
                raise ValueError("inconsistent static request")
            content = checked_key(address.decode())
            publish(self.root / "objects" / content, packet)
        path = self.root / "objects" / content
        # A hit still needs a valid derivation for this exact world.
        code = observe(*args, "restore", content, path)
        checked = clock()
        reused = content in self.loaded
        if not reused:
            dest = self.work / content
            dest.mkdir()
            generated = dest / "Generated.pr"
            generated.write_bytes(code)
            shutil.copy(HARNESS / "Specialized.pr.in", dest / "Engine.pr")
            shutil.copy(HARNESS / "Blocks.pr.in", dest / "Run.pr")
            run_tool(self.driver, "check", generated)
            run_tool(self.driver, "build", dest / "Run.pr", *FLAGS, "-o", dest / "run")
            self.loaded[content] = (dest / "run", digest(dest / "run"))
        binary, pinned = self.loaded[content]
        if digest(binary) != pinned:
            raise ValueError("changed worker")
        if not hit:
            publish(index, content.encode())
        return binary, dict(inputs=key, content=content, receipt_hit=hit, binary_hit=reused,
                            checked_ns=checked-start, worker_ns=clock()-checked,
                            receipt_bytes=path.stat().st_size, source_bytes=len(code),
                            worker_bytes=binary.stat().st_size)
