"""Rehearse a coordinated edit in private stores using only the installed CLI."""
import argparse
from difflib import unified_diff
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

BASE = """fn leaf(x : Int) = x + 7

fn wrap(x : Int) = leaf(x) + 2

fn main() = println(wrap(1))
"""
EDITS = [("leaf", "fn leaf(x : Int) = x + 8"), ("wrap", "fn wrap(x : Int) = leaf(x) + 1")]
BAD = 'fn wrap(x : Int) = leaf("oops")'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def publish(path, before, after, interrupt=False):
    # Single writer in a private directory. No claim of a graph-wide transaction.
    staging = path.with_suffix(".pending")
    staging.write_bytes(after)
    if interrupt:
        raise InterruptedError
    require(path.read_bytes() == before, "overlapping hand edit")
    staging.replace(path)


def trial(driver, root, refusal):
    root.mkdir()
    env = dict(HOME=str(root), PATH=os.environ["PATH"], PRISM_COMPILER_CACHE="0")
    if "PRISM_CC" in os.environ:
        env["PRISM_CC"] = os.environ["PRISM_CC"]

    def run(*args, reject=None):
        p = subprocess.run([driver, *args], cwd=root, env=env, timeout=120,
                           capture_output=True, text=True)
        if reject:
            require(p.returncode == 1 and reject in p.stderr, (args, p))
        else:
            require(p.returncode == 0, (args, p))
        return p.stdout

    source = root / "Main.pr"
    source.write_text(BASE)
    live = root / "published.pr"
    original = source.read_bytes()
    live.write_bytes(original)
    store = root / "store"
    (store / "index").mkdir(parents=True)
    (store / "VERSION").write_text("prism-core-hash-v2\nprism-store-v1\n")
    run("check", "Main.pr")
    require(run("run", "Main.pr") == "10\n", "unexpected baseline")
    steps = []
    expected = BASE
    for name, replacement in EDITS:
        bad = refusal and name == "wrap"
        (root / "new.pr").write_text((BAD if bad else replacement) + "\n")
        raw = run("patch", "create-native", "Main.pr", name, "new.pr")
        proposal = json.loads(raw)
        if steps:
            require(proposal["base_namespace"] == steps[-1]["delta"]["result_namespace"],
                    "broken namespace chain")
        (root / "proposal").write_text(raw)
        apply = ("patch", "apply", "store", "Main.pr", "proposal")
        if bad:
            run(*apply, reject="expected Int, got String")
            require(source.read_text() == expected and live.read_bytes() == original,
                    "refusal leaked an edit")
            steps.append(dict(proposal=proposal, refusal="expected Int, got String"))
            break
        delta = json.loads(run(*apply))
        require(delta["patch"] == proposal["digest"] and delta["name"] == name
                and not delta["interface"]["changed"]
                and delta["effect_row_before"] == delta["effect_row_after"] == "{}"
                and delta["grade_before"] == delta["grade_after"]
                and {c["name"] for c in delta["importer_cone"]} ==
                ({"wrap", "main"} if name == "leaf" else {"main"}), delta)
        require(source.read_text() == expected, "apply published source")
        commit = json.loads(run("patch", "commit", "store", "Main.pr"))
        require(commit["report"] == delta, "committed a different delta")
        expected = expected.replace(next(line for line in expected.splitlines()
                                         if line.startswith("fn " + name + "(")), replacement)
        require(source.read_text() == expected, "unexpected source projection")
        steps.append(dict(proposal=proposal, delta=delta))
        if name == "leaf":
            run(*apply, reject="namespace")
            require(source.read_text() == expected, "stale proposal changed source")

    result = dict(steps=steps, verdict="refused" if refusal else "accepted")
    if not refusal:
        candidate = source.read_bytes()
        run("check", "Main.pr")
        require(run("run", "Main.pr") == "10\n", "changed observation")
        result.update(diff="".join(unified_diff(BASE.splitlines(True), expected.splitlines(True),
                                                "a/Main.pr", "b/Main.pr")),
                      output="10\n", source=digest(candidate))
        live.write_bytes(original + b"-- manual\n")
        try:
            publish(live, original, candidate)
        except ValueError:
            require(live.read_bytes() == original + b"-- manual\n", "lost manual edit")
        else:
            raise AssertionError("accepted overlap")
        live.write_bytes(original)
        try:
            publish(live, original, candidate, interrupt=True)
        except InterruptedError:
            require(live.read_bytes() == original, "partial publication")
        publish(live, original, candidate)
        publish(live, candidate, original)
    require(live.read_bytes() == original, "rollback failed")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=lambda p: Path(p).resolve(strict=True))
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--record", type=Path)
    group.add_argument("--replay", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = dict(schema="prism.edit-rehearsal/1", compiler=digest(args.driver.read_bytes()),
                      base=BASE, obligations=["unchanged interface, effects and grade",
                                             "recheck callers", "stdout 10", "restore source"],
                      trials=[trial(args.driver, Path(tmp) / str(i), bool(i)) for i in range(2)])
    if args.record:
        with args.record.open("x") as out:
            json.dump(report, out, indent=2, sort_keys=True)
    else:
        require(json.loads(args.replay.read_bytes()) == report, "offline verdict or inputs differ")
    print(report["trials"][0]["diff"])
    print("accepted, refused and rolled back")


if __name__ == "__main__":
    main()
