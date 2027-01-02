"""Check the scheduling proof and detect drift in its reviewed implementation."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from proof_report import canonical, digest, kernel_dependencies, publish

HERE = Path(__file__).resolve().parent
THEOREMS = ("simulation", "cost", "preservation", "withNext", "replay")
FUNCTIONS = (
    "Lower.Reduce.allowed", "Lower.Reduce.scheduled", "Lower.Reduce.next", "Lower.Reduce.reduce",
    "Lower.Drive.instruction_word", "Lower.Drive.driver_entry", "Lower.Drive.again",
    "Lower.Steps.sequence_body", "Lower.Steps.resume_body",
)


def proof():
    text = (HERE / "Scheduled.lean").read_text()
    names = ["Scheduled." + n for n in THEOREMS]
    source = text + "\n" + "\n".join("#print axioms " + n for n in names)
    lean = ["lean", "-DwarningAsError=true", "-DautoImplicit=false", "--stdin"]
    result = subprocess.run(lean, input=source, text=True, cwd=HERE, stdout=subprocess.PIPE)
    if result.returncode:
        raise ValueError(result.stdout)
    dependencies = kernel_dependencies(result.stdout, names)
    # Swapping branches must fail at the simulation theorem.
    mutation = text.replace("(scheduled allow a) (scheduled allow b)", "(scheduled allow b) (scheduled allow a)")
    rejected = subprocess.run(lean, input=mutation, text=True, cwd=HERE, stdout=subprocess.PIPE)
    if not rejected.returncode or "error: Type mismatch" not in rejected.stdout:
        raise ValueError("the swapped-branch mutation was not rejected")
    return dict(lean=digest(text.encode()), dependencies=dependencies, swapped_branches="rejected")


def reviewed_core(document):
    # Ignore unrelated fresh local numbers, retaining every use and binder.
    result = {}
    for entry in document["functions"]:
        name, *tokens = entry["tokens"]
        if name not in FUNCTIONS:
            continue
        if name in result:
            raise ValueError(f"duplicate definition {name}")
        locals_seen = {}
        for index, token in enumerate(tokens):
            if isinstance(token, str) and re.fullmatch(r"local@\d+", token):
                tokens[index] = locals_seen.setdefault(token, f"local@{len(locals_seen)}")
        result[name] = digest(canonical(tokens))
    if set(result) != set(FUNCTIONS):
        raise ValueError("incomplete scheduling fragment")
    return result


def check_core(source, command):
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        # A scoped term carries provenance checked against typed Core.
        shutil.copytree(source, work, dirs_exist_ok=True)
        shutil.copyfile(HERE / "ScheduledProbe.pr", work / "ScheduledProbe.pr")
        doc = subprocess.check_output([*command, "ScheduledProbe.pr"], cwd=work)
    hashes = reviewed_core(json.loads(doc))
    pins = (HERE / "fixtures/scheduled.tsv").read_text().splitlines()
    expected = dict(line.split("\t") for line in pins)
    if hashes != expected:
        drift = sorted(name for name in FUNCTIONS if hashes[name] != expected.get(name))
        raise ValueError(f"review scheduling model against changed Core: {drift}")
    return hashes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prism", type=Path, nargs="?")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--frontend", type=Path)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--lib", type=Path)
    parser.add_argument("--model-only", action="store_true")
    args = parser.parse_args()
    if args.model_only:
        print(canonical(proof()).decode(), end="")
        return
    if args.frontend and args.source and args.lib:
        command = [args.frontend.resolve(), "core", "--opt", "0", "--lib", args.lib.resolve()]
        check_core(args.source, command)
        print("Rebuilt frontend matches all reviewed Core definitions")
        return
    if not args.prism or not args.report:
        parser.error("expected prism and --report, or --frontend, --source and --lib")
    command = [args.prism.resolve(), "dump", "core", "--json", "--opt", "0"]
    hashes = check_core(HERE.parent / "compiler/src", command)
    publish(args.report, canonical(dict(model=proof(), reviewed_core=hashes)))
    print("Scheduled: five theorems checked, swapped branches rejected, reviewed Core unchanged")


if __name__ == "__main__":
    main()
