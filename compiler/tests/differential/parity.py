"""Measure independent boundaries. The bridge and the installed driver never share output."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import corpus

RUST = corpus.RUST
RUN = "tests/cases/run/"
# Witnesses, not a claim that a single program covers a specification section.
WITNESSES = {
    "lexical-structure": "examples/unicode.pr",
    "functions": RUN + "local_polymorphic_let.pr",
    "types-and-kinds": RUN + "fixed_ints.pr",
    "type-classes": RUN + "classes.pr",
    "effects-and-handlers": RUN + "handler_partial_forward.pr",
    "usage-and-resource-annotations": RUN + "once.pr",
    "expressions": RUN + "dot_records.pr",
    "patterns": RUN + "record_pattern_rest.pr",
    "declarations-and-programs": "examples/records_demo.pr",
    "modules": "examples/spectra-deck/src/Main.pr",
    "the-standard-prelude": RUN + "shadow_prelude.pr",
    "reflection": RUN + "reflect.pr",
}


def invoke(args, cwd, data=b"", env=None):
    return subprocess.run(args, cwd=cwd, input=data, env=env,
                          capture_output=True, timeout=corpus.DEADLINE_SECONDS)


def commands(tool, cwd, prefix=(), *, runner=invoke, pages=None):
    result = runner([tool, *prefix, "--help"], cwd)
    result.check_returncode()
    text = result.stdout.decode()
    if pages is not None:
        pages[" ".join(prefix)] = text
    section = text.partition("Commands:\n")[2].split("\n\n")[0]
    names = re.findall(r"^  ([a-z][\w-]*)\s", section, re.M)
    children = [n for n in names if n != "help"]
    if not children:
        if not prefix:
            raise ValueError(f"missing command inventory for {tool}")
        return {" ".join(prefix)}
    return set().union(*(commands(tool, cwd, (*prefix, n), runner=runner, pages=pages) for n in children))


def observe(exe, process=False):
    with TemporaryDirectory() as work:
        env = {"HOME": work, "TZ": "UTC", "LC_ALL": "C",
               "PATH": os.defpath if process else work}
        result = invoke([exe], work, env=env)
        if result.returncode < 0:
            raise RuntimeError(f"signal {-result.returncode}")
        return result.returncode, result.stdout, result.stderr


def measure(entry, reference, host, frontend, bridge):
    path = RUST / entry
    row = dict(entry=entry, checked=None, elaborated=None, bridge=None, native=None, errors={})
    with TemporaryDirectory() as tmp:
        root = Path(tmp)

        def attempt(key, args, data=b""):
            try:
                result = invoke(args, root, data)
                if result.returncode:
                    row["errors"][key] = result.stderr.decode(errors="replace")[-500:] or str(result.returncode)
                    return None
                return result.stdout
            except (OSError, subprocess.TimeoutExpired) as error:
                row["errors"][key] = str(error)
                return None

        def worker(command):
            return [frontend, command, "--lib", host.parent.parent / "lib", *corpus.roots(path), path]

        diagnostics = attempt("check", worker("check-json"))
        row["checked"] = diagnostics is not None and json.loads(diagnostics) == []
        if diagnostics and not row["checked"]:
            row["errors"]["check"] = diagnostics.decode()[:500]
        core = attempt("core", worker("core"))
        row["elaborated"] = bool(core)
        if attempt("reference", [reference, path, "-o", root / "reference"]) is None:
            return row
        proc = path.parent == RUST / "examples/fixtures/proc"
        try:
            expected = observe(root / "reference", proc)
        except (RuntimeError, subprocess.TimeoutExpired) as error:
            row["errors"]["reference"] = str(error)
            return row
        for key, args, data in (
            ("bridge", [bridge, root / "bridge"], core),
            ("native", [host, "build", path, "-o", root / "native"], b""),
        ):
            if data is None:
                continue
            row[key] = False
            if attempt(key, args, data) is not None:
                try:
                    actual = observe(root / key, proc)
                    row[key] = actual == expected
                    if not row[key]:
                        row["errors"][key] = [k for k, a, b in zip(
                            ("exit", "stdout", "stderr"), expected, actual) if a != b]
                except (RuntimeError, subprocess.TimeoutExpired) as error:
                    row["errors"][key] = str(error)
    return row


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--all", action="store_true", help="every runnable bridge fixture")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--output", type=Path, default=corpus.ROOT / "target/parity.json")
    args = parser.parse_args()
    reference = args.reference.resolve(strict=True)
    host = Path(os.environ.get("PRISM_HOST", corpus.ROOT / "target/standalone/bin/prism")).resolve(strict=True)
    frontend = host.with_name("frontend")
    bridge = RUST / "target/release/examples/core-native"
    headings = re.findall(r"^## .*?\{#([\w-]+)\}", (RUST / "docs/src/spec.md").read_text(), re.M)
    recorded = corpus.recorded()
    inventory = set(corpus.sources("lib")) | set(corpus.sources("examples"))
    inventory.update(corpus.labels("sentinel_corpus.txt"), corpus.labels("cost_manifest.txt"))
    if inventory != set(recorded):
        raise SystemExit(f"Refresh corpus inventory: {sorted(inventory ^ set(recorded))}")
    eligible = {e for e, (state, _) in recorded.items() if state == "matched"}
    if set(WITNESSES) - set(headings) or set(WITNESSES.values()) - eligible:
        raise SystemExit("Specification or corpus drift. Review witnesses.")
    with TemporaryDirectory() as tmp:
        left, right = commands(reference, tmp), commands(host, tmp)
    report = {"inventory": Counter(status for status, _ in recorded.values()),
              "spec": {h: WITNESSES.get(h) for h in headings},
              "commands": {"shared": sorted(left & right), "rust_only": sorted(left - right),
                           "prism_only": sorted(right - left)}, "fixtures": []}
    entries = sorted(eligible if args.all else WITNESSES.values())
    report["expected"] = len(entries)
    print(f"{len(left & right)}/{len(left)} Rust command paths shared, {len(entries)} programs", flush=True)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        for row in pool.map(lambda e: measure(e, reference, host, frontend, bridge), entries):
            report["fixtures"].append(row)
            args.output.write_text(json.dumps(report, indent=2) + "\n")
            if row["errors"]:
                print(row["entry"], list(row["errors"]), flush=True)
    failed = False
    for key in ("checked", "elaborated", "bridge", "native"):
        counts = Counter(r[key] for r in report["fixtures"])
        print(key, counts[True], "passed,", counts[False], "failed,", counts[None], "blocked")
        failed |= counts[True] != len(entries)
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
