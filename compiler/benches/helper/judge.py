"""Judge an append proposal using a trusted split image and Lean kernel."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TOOLCHAIN = HERE.parents[2] / "models/lean-toolchain"
LIST = "642dea6092bf588ffb1925173feb42b58205052d378466e16462a98715168c0b"
REFERENCE = "36ae8cdb30b0118725a67eef4173dce369c382eaa7c079e34a6070a7572c6b41"
HEADER = "pub fn candidate(xs : List(a), ys : List(a)) : List(a) ="
LIMIT = 4096
SECONDS = 30
HEARTBEATS = 200000
CASES = [([], []), ([], [0]), ([0], []), ([2, 2, -7], [3, 2]), ([1, 0, 2], [-1, -1])]


def source(raw):
    if len(raw) > LIMIT:
        raise ValueError("proposal exceeds byte budget")
    lines = raw.decode().splitlines()
    if lines and lines[0].startswith("-- | "):
        lines = lines[1:]
    if (
        not lines
        or lines[0] != HEADER
        or any(line and not line.startswith("  ") for line in lines[1:])
    ):
        raise ValueError("expected a single indented append replacement")
    return "\n".join(lines) + "\n\nfn main() = println(candidate([1], [2]))\n"


def extract(image, work, name, symbol, text):
    (work / f"{name}.pr").write_text(text)
    path = work / f"{name}.lean"
    subprocess.run(
        [
            image / "bin/prism",
            "extract",
            "lean",
            f"{name}.pr",
            symbol,
            "--out",
            path.name,
        ],
        check=True,
        cwd=work,
        timeout=SECONDS,
        env={"HOME": str(work), "PATH": os.environ["PATH"]},
    )
    meta = json.loads(path.read_text().splitlines()[0].removeprefix("-- "))
    if (
        meta["schema"] != "prism.lean-extract/1"
        or meta["definitions"] != [symbol]
        or meta["axiomReplacements"] != []
    ):
        raise ValueError("unexpected extraction dependencies or assumptions")
    return meta


def lean(work, *args):
    return subprocess.run(
        ["lean", "-DwarningAsError=true", f"-T{HEARTBEATS}", *args],
        cwd=work,
        timeout=SECONDS,
        env=dict(os.environ, LEAN_PATH=str(work)),
        text=True,
        capture_output=True,
    )


def require(proc):
    if proc.returncode:
        raise ValueError(proc.stdout + proc.stderr)
    return proc.stdout.strip()


def example(work, xs, ys, relation):
    statement = f"PrismExtract.candidate (a0 := Int) {xs} {ys} {relation} {xs+ys}"
    (work / "Example.lean").write_text(
        f"import Proposal\nexample : {statement} := by decide +kernel\n"
    )
    return lean(work, "Example.lean")


def judge(image, raw):
    text = source(raw)
    if sha256((image / "lib/std/Data/List.pr").read_bytes()).hexdigest() != LIST:
        raise ValueError("reference library changed")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "lean-toolchain").write_bytes(TOOLCHAIN.read_bytes())
        proof = (HERE / "Proof.lean").read_bytes()
        (work / "Proof.lean").write_bytes(proof)
        baseline = extract(
            image,
            work,
            "Reference",
            "Data.List.append",
            "import Data.List (append)\nfn main() = println(append([1], [2]))\n",
        )
        if baseline["coreBlake3"] != REFERENCE:
            raise ValueError("reference Core changed")
        proposal = extract(image, work, "Proposal", "candidate", text)
        for name in ("Reference", "Proposal"):
            require(lean(work, "-o", name + ".olean", name + ".lean"))
        receipt = dict(
            referenceLibrary=LIST,
            reference=baseline,
            proposal=proposal,
            source=sha256(raw).hexdigest(),
            proof=sha256(proof).hexdigest(),
            checker=sha256(Path(__file__).read_bytes()).hexdigest(),
            lean=require(lean(work, "--version")),
            workloads=CASES,
            budget=dict(
                bytes=LIMIT, seconds_per_process=SECONDS, heartbeats=HEARTBEATS
            ),
        )
        for xs, ys in CASES:
            if example(work, xs, ys, "=").returncode:
                # A timeout or a stuck reduction is not a counterexample.
                require(example(work, xs, ys, "≠"))
                return dict(
                    receipt,
                    verdict="refuted",
                    witness=dict(left=xs, right=ys, expected=xs + ys),
                )
        audit = require(lean(work, "Proof.lean"))
        if audit != "'PrismExtract.equivalent' does not depend on any axioms":
            raise ValueError(f"unexpected axiom audit: {audit}")
        return dict(receipt, verdict="proved", audit=audit)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("proposal", type=Path)
    args = parser.parse_args()
    with args.proposal.open("rb") as stream:
        raw = stream.read(LIMIT + 1)
    try:
        result = judge(args.image.resolve(), raw)
    except (
        ValueError,
        subprocess.CalledProcessError,
        subprocess.TimeoutExpired,
    ) as error:
        raise SystemExit(f"no proof: {error}") from error
    print(json.dumps(result, indent=2))
    raise SystemExit(0 if result["verdict"] == "proved" else 1)
