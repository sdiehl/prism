"""Small independent control-flow edits, receipt replay and invalidation probes."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from block_artifacts import LAYOUT, Store, inputs, setup
from block_sites import project
from projection import observe

TREE = """type Tree = Tip(Int) | Branch(Tree, Tree)

fn read_tree(t) =
  match t of
    Tip(n) => n
    Branch(l, r) => read_tree(l) + read_tree(r)

fn choose(n) = BODY

fn main() = println(read_tree(choose(7)))
"""
BRANCH = "if n == 0 then Tip(n) else Branch(Branch(Tip(n), Tip(1)), Branch(Tip(1), Tip(1)))"


def control(driver, store, world):
    folder = store.work
    source = folder / "Shape.pr"
    output = folder / "shape"
    feed = folder / "rows"
    results = []
    for body, expected in [("Tip(n)", b"7\n"), (BRANCH, b"10\n"), ("Tip(n)", b"7\n")]:
        source.write_text(TREE.replace("BODY", body))
        subprocess.run([driver, "build", "--save-temps", "-O0", "--backend-opt", "0",
                        source, "-o", output], check=True, timeout=120)
        if observe(output) != expected:
            raise ValueError("wrong tree traversal")
        with feed.open("wb") as out:
            evidence = project(output.with_suffix(".ll"), out, LAYOUT)
        answer, traversal, proof, _ = store.answer(world, feed, evidence)
        expected = observe(folder / "reference", feed, *map(str, LAYOUT))
        if int(expected.split()[0]) != answer or (traversal is None) != (len(results) == 2):
            raise ValueError("stale block analysis")
        results.append((evidence, proof))
    first, changed, reverted = [r[0] for r in results]
    if first != reverted or first["rows"] == changed["rows"] or first["peak"] >= changed["peak"]:
        raise ValueError("branch did not change the analysis")
    if len({p["content"] for _, p in results}) != 1 or [
        p["binary_hit"] for _, p in results
    ] != [False, True, True]:
        raise ValueError("expected one residual across edits")
    if [p["answer_hit"] for _, p in results] != [False, False, True]:
        raise ValueError("expected reuse only on revert")
    for stale in (dict(first, peak=-1), changed):
        try:
            store.answer(world, feed, stale)
        except ValueError as exc:
            if str(exc) not in ("changed block rows", "block charge disagrees with site sum"):
                raise
        else:
            raise ValueError("stale evidence accepted")
    other = (4, 8, "fresh")
    with feed.open("wb") as out:
        revised = project(output.with_suffix(".ll"), out, other)
    peak, _, proof, _ = store.answer(world, feed, revised, other)
    if (proof["answer_hit"] or revised["rows"] != first["rows"]
            or peak <= first["peak"] or proof["content"] == results[0][1]["content"]):
        raise ValueError("a different layout must not reuse the original answer")
    return results


def qualify(driver):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        setup(driver, folder)
        cc = Path(shutil.which(os.environ.get("PRISM_CC", "clang"))).resolve()
        world = inputs(driver, cc)
        store = Store(driver, folder, folder / "cache")
        results = control(driver, store, world)
        artifact = results[0][1]
        key = artifact["content"]
        packet = store.root / "objects" / key
        generator = folder / "generator"
        config = [*map(str, LAYOUT), *world]
        decisions = store.why(world, key)
        if [d["$"] for d in decisions] != ["Computed", "Selected"] or decisions[0]["_3"] != 24:
            raise ValueError(decisions)
        for i, reason in enumerate(["fixed inputs"] * 3 + ["target", "toolchain", "library", "specializer"]):
            args = config.copy()
            args[i] = ["4", "4", "reuse"][i] if i < 3 else "changed"
            result = subprocess.run([generator, *args, "restore", key, packet],
                                    capture_output=True, timeout=10)
            if result.returncode != 1 or result.stdout.decode().strip() != reason:
                raise ValueError((reason, result))
        # No process memory, binary, or original path is required for a hit.
        with TemporaryDirectory() as other:
            fresh = Path(other)
            shutil.copy(generator, fresh / "generator")
            _, recovered = Store(driver, fresh, store.root).obtain(world)
            if not recovered["receipt_hit"] or recovered["content"] != key:
                raise ValueError("cannot reopen persisted projection")
            rebuilt = observe(fresh / "generator", *config, "emit").split(b"\n", 2)
            if rebuilt != [artifact["inputs"].encode(), key.encode(), packet.read_bytes()]:
                raise ValueError("nondeterministic receipt")
        packet.write_bytes(packet.read_bytes() + b" ")
        try:
            store.obtain(world)
        except RuntimeError as exc:
            if b"content changed" not in exc.args[0][1].stdout:
                raise
        else:
            raise ValueError("corrupted artifact reached execution")
        print("Shared residual across edits:", [e["peak"] for e, _ in results], flush=True)


if __name__ == "__main__":
    import sys
    qualify(Path(sys.argv[1]).resolve())
