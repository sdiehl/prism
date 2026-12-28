"""Compare everyday CLI workflows in independent disposable projects.

Run with REFERENCE INSTALLED RECEIPT. Use --gate for behavior, --require for exact parity.
cli_pages.py separately checks the complete public explanation catalog.
"""
import argparse
from dataclasses import dataclass
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from retirement import MANIFEST, TIMEOUT, digest, identity, observation, run

SOURCE = "-- | Double a number.\npub fn twice(n : Int) = n + n\n\nfn main() = println(twice(21))\n"
RAW = "fn main()=println(42)\n"
BAD = 'fn main() = 1 + "text"\n'
LINT = "fn main() = println(123456)\n"


@dataclass(frozen=True)
class Case:
    label: str
    argv: str
    source: str = SOURCE
    fails: bool = False
    stdin: bytes = b""

    @property
    def command(self):
        return self.argv.split()[0]


CASES = (
    Case("write", "fmt src/Main.pr", RAW),
    Case("stdout", "fmt --stdout src/Main.pr", RAW),
    Case("check", "fmt --check src/Main.pr", RAW, True),
    Case("stdin", "fmt -", stdin=RAW.encode()),
    Case("directory", "fmt src", RAW),
    Case("default", "fmt", RAW),
    Case("multiple", "fmt src/Main.pr src/Other.pr", RAW),
    Case("invalid", "fmt src/Main.pr", "fn main( =\n", True),
    Case("code", "explain E1001"),
    Case("alias", "explain 1001"),
    Case("unknown", "explain E0000", fails=True),
    Case("strict", "lint src/Main.pr", LINT, True),
    Case("json", "lint --json --advisory src/Main.pr", LINT),
    Case("directory", "lint --advisory src", LINT),
    Case("empty", "clean"),
    Case("nested", "clean src"),
    Case("write", "docs src/Main.pr -o api"),
    Case("absent", "docs src/Main.pr -o api --check", fails=True),
    Case("current", "docs src/Main.pr -o api --check"),
    Case("stale", "docs src/Main.pr -o api --check", fails=True),
    Case("program", "report src/Main.pr"),
    Case("error", "report src/Main.pr", BAD),
)
COMMANDS = sorted({c.command for c in CASES})


def snapshot(root):
    result = {}
    for path in sorted(root.rglob("*")):
        name = str(path.relative_to(root))
        if path.is_symlink():
            result[name] = ["link", os.readlink(path)]
        elif path.is_dir():
            result[name] = ["directory"]
        else:
            result[name] = ["file", digest(path.read_bytes()), path.stat().st_mode & 0o777]
    return result


def phases(output):
    # LLVM and intermediate representations are diagnostic. Require the
    # complete sequence of populated sections and compare the run exactly.
    parts = re.split(rb"^== (.+?) ==\n", output, flags=re.M)
    result = []
    for key, body in zip(parts[1::2], parts[2::2]):
        observable = key == b"run" or re.search(rb"\[E\d{4}\]", body[:80])
        result.append((key, body if observable else bool(body.strip())))
    return result


def execute(tool, case, reference):
    with TemporaryDirectory() as tmp:
        base = Path(tmp).resolve()
        root = base / "project"
        (root / "src").mkdir(parents=True)
        if case.command == "clean":
            (root / "prism.pr").write_text(MANIFEST)
        (root / "src/Main.pr").write_text(case.source)
        if case.label in ("directory", "multiple", "default"):
            (root / "src/Other.pr").write_text("pub fn other()=()\n")
        if case.command == "clean" and case.label == "nested":
            (root / "target/sub").mkdir(parents=True)
            (root / "target/sub/file").write_text("cache")
            (root / "src/target").mkdir()
            (root / "src/target/keep").write_text("source")
        if case.command == "docs" and case.label in ("current", "stale"):
            run([reference, "docs", "src/Main.pr", "-o", "api"], root).check_returncode()
            if case.label == "stale":
                (root / "api/main.md").write_text("stale\n")
        before = snapshot(root)
        env = dict(PATH=os.environ["PATH"], LC_ALL="C", TZ="UTC", HOME=tmp, TMPDIR=tmp)
        p = subprocess.run([tool, *case.argv.split()], cwd=root, env=env,
                           input=case.stdin, capture_output=True, timeout=TIMEOUT)
        result = observation(p, root)
        after = snapshot(root)
        result["changes"] = {k: after.get(k) for k in sorted(before.keys() | after.keys())
                             if before.get(k) != after.get(k)}
        if case.command == "report" and not p.returncode:
            result["phase_digest"] = result["stdout"]
            sections = phases(p.stdout)
            result["sections"] = [k.decode(errors="replace") for k, _ in sections]
            result["last"] = str(sections[-1][1])[:180] if sections else ""
            result["stdout"] = digest(repr(sections).encode())
        if case.command == "lint" and "--json" in case.argv and not p.returncode:
            result["stdout"] = digest(json.dumps(json.loads(p.stdout), sort_keys=True).encode())
        return result


def valid(case, record):
    if case.command == "lint" and "L0108" not in record["stdout_preview"]:
        return False
    if case.fails:
        return 0 < record["status"] < 126 and record["stderr"] != digest(b"") and not record["changes"]
    if record["status"]:
        return False
    changed = record["changes"]
    if case.command == "clean" and case.label == "nested":
        return set(changed) == {"target", "target/sub", "target/sub/file"} and all(
            v is None for v in changed.values())
    if case.command == "fmt" and case.label in ("stdin", "stdout"):
        return record["stdout"] == digest(b"fn main() = println(42)\n") and not changed
    if case.command == "explain":
        return record["stdout_preview"].startswith("E1001: ") and not changed
    if case.command == "docs" and case.label == "write":
        return {"api/main.md", "api/index.md", "api/docs.prl"} <= changed.keys()
    if case.command == "fmt" and case.label in ("directory", "default", "multiple", "write"):
        expected = {"src/Main.pr"} if case.label == "write" else {"src/Main.pr", "src/Other.pr"}
        return set(changed) == expected and changed["src/Main.pr"][1] == digest(b"fn main() = println(42)\n")
    if case.command == "report":
        # The reference prints type errors inside the report and exits zero.
        if case.label == "error":
            return (record["sections"] == ["tokens", "ast", "types"]
                    and "E1022" in record["last"] and not changed)
        return (record["sections"] == ["tokens", "ast", "types", "core (cbpv)",
                                       "fbip (rc)", "llvm", "run"]
                and "output: [42]" in record["last"] and not changed)
    return not changed


def compatible(case, left, right):
    if not valid(case, right) or left["status"] != right["status"]:
        return False
    if case.command == "docs" and case.label == "write":
        # Compiler identity changes the manifest. All other edits must match.
        def pages(record):
            return {k: v for k, v in record["changes"].items() if k != "api/docs.prl"}
        return pages(left) == pages(right) and left["stdout"] == right["stdout"]
    if left["changes"] != right["changes"]:
        return False
    if case.fails:
        code = {"docs": "E7401", "fmt": "E7100"}.get(case.command)
        if code and code in left["stderr_preview"] and code not in right["stderr_preview"]:
            return False
    if case.command == "report" and case.label == "error":
        return True  # valid() checks the exact failed phase and diagnostic code.
    return left["stdout"] == right["stdout"]


def layouts():
    for line in Path(__file__).with_name("format.jsonl").read_text().splitlines():
        row = json.loads(line)
        yield row["case"], row["source"], row["formatted"]
    # Generate the Cartesian product instead of shipping 288 repetitive rows.
    prefixes = product(("", "pub "), ("", "test "), ("", "total ", "assume total "),
                       ("", "replayable "), ("", "fip ", "fbip "))
    for prefix, claim in product(prefixes, ("", " @ noalloc", " @ bounded_stack", " @ linear")):
        source = "".join(prefix) + f"fn f(x : Int) : Int{claim} = x\n"
        yield "fmt_modifiers::every_modifier_combination_round_trips#" + source.strip(), source, source


def formatter_snapshots(tool):
    """Check bytes and idempotence in two invocations for the entire corpus."""
    rows = list(layouts())
    if len(rows) != 469 or len({key for key, _, _ in rows}) != len(rows):
        raise ValueError("incomplete or duplicate formatter inventory")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        folder = root / "cases"
        folder.mkdir()
        cases = {}
        for index, (key, text, want) in enumerate(rows):
            path = folder / f"Case{index}.pr"
            path.write_bytes(text.encode())
            cases[path] = key, want.encode()
        for args in (["fmt", "cases"], ["fmt", "--check", "cases"]):
            result = run([tool, *args], root)
            if result.returncode:
                raise ValueError((args, result.returncode, result.stderr[:500]))
            for path, (key, expected) in cases.items():
                if path.read_bytes() != expected:
                    raise ValueError((key, path.read_bytes()[:240], expected[:240]))
    return len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("installed", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--gate", action="store_true", help="require every workflow contract")
    parser.add_argument("--require", action="append", choices=COMMANDS, default=[])
    args = parser.parse_args()
    ref, app = (p.resolve(strict=True) for p in (args.reference, args.installed))
    with TemporaryDirectory() as tmp:
        help_page = run([app, "--help"], Path(tmp))
        help_page.check_returncode()
        present = set(re.findall(r"^  ([a-z][\w-]*)\s", help_page.stdout.decode(), re.M))
    cases = {}
    rows = {}
    for case in CASES:
        key = case.command
        left = execute(ref, case, ref)
        if not valid(case, left):
            raise ValueError((case.argv, left))
        row = dict(argv=case.argv, reference=left, passed=False)
        if key not in present:
            row["verdict"] = "missing"
        else:
            try:
                right = execute(app, case, ref)
                row["installed"] = right
                row["passed"] = compatible(case, left, right)
                diff = [k for k in ("status", "stdout", "stderr", "changes") if left[k] != right[k]]
                row.update(differences=diff, verdict="different" if diff else "matched")
            except (subprocess.TimeoutExpired, json.JSONDecodeError) as exc:
                row.update(verdict="failed", reason=str(exc))
        cases[key + "/" + case.label] = row
        rows.setdefault(key, []).append(row["verdict"])
    summary = {k: ("missing" if k not in present else "matched" if set(v) == {"matched"}
                   else "partial") for k, v in rows.items()}
    failures = [name for name, row in cases.items() if not row["passed"]]
    receipt = dict(formatter_snapshots=formatter_snapshots(app), failures=failures, reference=identity(ref), installed=identity(app), cases=cases, summary=summary)
    args.receipt.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(summary)
    print(f"{len(cases)-len(failures)}/{len(cases)} workflows passed", failures)
    if args.gate and failures:
        raise SystemExit(1)
    if any(summary[k] != "matched" for k in args.require):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
