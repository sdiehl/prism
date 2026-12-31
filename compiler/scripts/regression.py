"""Run trusted compiler comparisons against a locally installed image."""
from concurrent.futures import ThreadPoolExecutor
import os
import shutil
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PRISM = ROOT.parent / "prism"
PACKAGE = PRISM / "packages/compiler-differential"
CORPUS = PRISM / "tests/fixtures/compiler-differential"
TARGET = ROOT / "target"

# The legacy fixtures put handled effects in the caller's residual row.
# Compare both compilers on the same corrected signature, with the original
# bodies intact. Each entry names the callback labels in parameter order.
HANDLED_ROWS = {
    "branch_forwarded_resume": ("Tick",),
    "foreign_choice": ("Tick",),
    "foreign_pair": ("Tick",),
    "reified_after_handle": ("Tick",),
    "reified_inside_handle": ("Tick", "Tick"),
    "reified_mixed_instantiations": ("Tick",),
    "reified_separate_handlers": ("Tick", "Tock"),
    "reified_stream_consumer": ("Gen",),
    "stored_resume_consumer": ("Feed",),
}


def handled_source(path, labels):
    if not labels:
        return path
    current = ROOT.parent / path.relative_to(PRISM)
    old, new = path.read_text(), current.read_text()
    if old == new:
        return path
    for label in labels:
        old = old.replace("! {| e}", f"! {{{label} | e}}", 1)
    if len(labels) == 2:
        # Only the two longer parameter lists wrap after formatting.
        new = new.replace("(\n  a :", "(a :", 1).replace(",\n  b :", ", b :", 1)
        new = new.replace("\n) : Int !", ") : Int !", 1)
    if old != new:
        raise ValueError(f"unexpected legacy fixture difference: {path.name}")
    return current


def execution_cases():
    # The entropy and Quickcheck fixtures print invariants, never random samples.
    tier = PRISM / "tests/fixtures/tier_cross"
    for path in sorted(tier.glob("*.pr")):
        yield handled_source(path, HANDLED_ROWS.get(path.stem))
    for name in ("num_int_div", "num_fixed_wrap", "num_float_ieee", "shadow_prelude",
                 "shadowed_field_binder", "fixed_ints", "str_view", "bytes_view",
                 "float_prec", "string_edges"):
        yield PRISM / "tests/cases/run" / (name + ".pr")


def executable_corpus():
    # Use exactly the tracked, non-filesystem programs. Reject stale rows and
    # additions until the corresponding corpus inventory has been reviewed.
    table = ROOT / "tests/differential/corpus.tsv"
    entries = [PRISM / line.split("\t")[0] for line in table.read_text().splitlines()
               if line.startswith("tests/cases/run/")]
    fixtures = PRISM / "tests/cases/run"
    # The execution-only teleport fixture is absent from the bridge inventory.
    entries.append(fixtures / "teleport.pr")
    excluded = {"fs.pr", "fs_bytes.pr", "read_bad_utf8.pr"}
    eligible = {p for p in fixtures.glob("*.pr") if p.name not in excluded}
    if not eligible or set(entries) != eligible or len(entries) != len(eligible):
        sys.exit("Executable corpus disagrees with tests/differential/corpus.tsv")
    return entries


def status(results):
    # A crashed runner must fail the job even if another probe succeeded.
    if 1 in results:
        return 1
    return 2 if any(results) else 0


def main():
    compiler, mode, *args = sys.argv[1:]
    left = Path(compiler).resolve(strict=True)
    right = Path(os.environ.get("PRISM_HOST", TARGET / "standalone/bin/prism")).absolute()
    if not right.is_file():
        sys.exit("Run just standalone first or set PRISM_HOST to the installed driver.")
    if not PACKAGE.is_dir():
        sys.exit("The sibling Prism checkout must include compiler-differential.")
    if mode == "dogfood":
        # v39 project manifests use string licenses. Compile the same tool
        # sources under both compilers without evaluating either manifest.
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            for tool in ("compiler-differential", "compiler-clones"):
                src = Path("packages") / tool / "src"
                shutil.copytree(PRISM / src, work / src)
            # The legacy clone scanner exhaustively matches its own syntax
            # tree. Both compilers must see the same historical constructors.
            shutil.copytree(PRISM / "lib/std/Syntax", work / "packages/compiler-clones/src/Syntax")
            script = work / "packages/compiler-differential/tests/dogfood.sh"
            script.parent.mkdir()
            shutil.copyfile(PACKAGE / "tests/dogfood.sh", script)
            (work / "tests").symlink_to(PRISM / "tests", target_is_directory=True)
            return subprocess.call(["sh", script, left, right, ROOT / "src"])
    TARGET.mkdir(exist_ok=True)
    runner = TARGET / "compare"
    subprocess.run([left, PACKAGE / "src/Main.pr", "-o", runner], check=True, stdout=sys.stderr)
    env = dict(os.environ, DIFF_CORPUS=str(TARGET / "regressions"))

    def trial(relation, *params):
        return subprocess.call([runner, relation, left, right, *params], env=env)

    if mode == "replay":
        return trial(mode, CORPUS)
    if mode in ("sweep", "routes", "effects"):
        cases = list(execution_cases()) if mode == "sweep" else executable_corpus()
        if mode == "sweep" and not any(p.parent.name == "tier_cross" for p in cases):
            sys.exit("Missing execution fixtures")
        with ThreadPoolExecutor(3) as pool:
            relation = "run" if mode == "sweep" else mode
            options = args if mode == "routes" else ["0"]

            def compare(path):
                # v39 truncated long decimals. The matrix checks the exact
                # source digest and both versions' output, including stderr.
                if mode == "sweep" and path == PRISM / "tests/cases/run/float_prec.pr":
                    with TemporaryDirectory(dir=TARGET) as work:
                        return subprocess.call([sys.executable, ROOT / "scripts/native_matrix.py",
                                                left, right, Path(work) / "matrix", path.stem, "--pairs-only"])
                return trial(relation, path, *options)

            results = list(pool.map(compare, cases))
        if 1 in results:
            # A reduced source can end without a newline.
            print(file=sys.stderr)
        for p, code in zip(cases, results):
            if code:
                print("disagreement" if code == 1 else "blocked", p, file=sys.stderr)
        print(f"{results.count(0)}/{len(cases)} execution cases matched")
        return status(results)
    if mode != "campaign":
        return trial(mode, *args)
    seed, count = args
    print(f"seed={seed} count={count}", flush=True)
    # These fixtures terminate for every integer replacement. Never pick arbitrary user code.
    results = [trial("generate", count, seed)]
    for source in ("Choice", "Abort", "Shadowed", "Cell"):
        print(f"mutating {source}", flush=True)
        results.append(trial("mutate", ROOT / "fixtures/core" / (source + ".pr")))
    return status(results)


if __name__ == "__main__":
    sys.exit(main())
