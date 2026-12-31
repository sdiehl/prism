"""Hold the frontend to the reference compiler's verdict on its negative fixtures.

A file the reference checker rejects must not elaborate. The table lists the
files where the two still disagree, and it may only shrink: an unlisted
disagreement fails, and so does a listed one that has gone away.
"""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
RUST = ROOT.parent / "prism"
FRONTEND = ROOT / "target/prism-in-prism"
TABLE = Path(__file__).with_name("rejection.tsv")
# Regression expectations, never exceptions. Check both the diagnostic and the
# source-only verdict for every previously accepted invalid declaration.
CODES = TABLE.with_name("certificate-codes.tsv")
CERTIFICATES = dict(line.split("\t") for line in CODES.read_text().splitlines()[1:])
# v39 allowed an unhandled effect to escape main. Pin the stricter verdict
# in both Core emission and the diagnostic audit.
UNHANDLED = {
    "tests/cases/errors_unhandled.pr": ("NotFound", 106, 126),
    "tests/fixtures/language/finally/unhandled.pr": ("Quit", 175, 188),
}
DEADLINE_SECONDS = 120
WORKERS = 4
COLUMNS = ["entry", "kind", "detail"]
# A leak is a file the reference rejects and the frontend elaborates. A refusal
# is a file the reference accepts and the frontend does not.
LEAK, REFUSAL = "leak", "refusal"
FOLDERS = [
    "tests/cases",
    *(f"tests/cases/{kind}_certificate/accept" for kind in ("alloc", "callable", "linear", "stack")),
    "tests/cases/alloc_certificate/reject",
    "tests/cases/callable_certificate/reject",
    "tests/cases/linear_certificate/reject",
    "tests/cases/shape",
    "tests/cases/stack_certificate/reject",
    "tests/fixtures/language/finally",
    "tests/fixtures/language/soundness",
    "tests/fixtures/programs/signature_rows",
    "tests/fixtures/programs/unformatted/soundness",
    "tests/fixtures/programs/unformatted/tc",
    "tests/fixtures/programs/unformatted/verify",
]
ANSI = re.compile(r"\x1b\[[0-9;]*m")
CODE = re.compile(r"\b[EL]\d{4}\b")
NUMBER = re.compile(r"\d+")


def run(command, env):
    try:
        done = subprocess.run(command, cwd=RUST, env=env, capture_output=True, text=True,
                              errors="replace", timeout=DEADLINE_SECONDS)
    except subprocess.TimeoutExpired:
        raise RuntimeError(f"{command} timed out")
    if done.returncode not in (0, 1) or "Internal Error" in done.stderr:
        raise RuntimeError(f"{command} exited {done.returncode}: {done.stderr[-400:]}")
    return done.returncode, ANSI.sub("", done.stdout + done.stderr)


def missing_entry(entry, reason):
    # Only this elaboration refusal permits a second, library-only check.
    message = "Core requires a main() without parameters"
    return reason.strip() in (f"{entry}: {message}", f"{entry}: error[elaborate]: {message}")


def verdict(compiler, entry):
    rejected, said = run([compiler, "check", entry], dict(os.environ))
    refused, reason = run([FRONTEND, "core", "--lib", "lib", entry], {"PATH": str(RUST)})
    if entry in UNHANDLED:
        effect, _, _ = UNHANDLED[entry]
        expected = f"{entry}: error[E5004]: unhandled effect {effect} in main"
        if rejected or not refused or reason.splitlines()[:1] != [expected]:
            raise RuntimeError(f"{entry}: expected v39 acceptance and {expected}, got {said} {reason}")
        return entry, "unhandled", effect
    if entry in CERTIFICATES:
        code = CERTIFICATES[entry]
        failed, message = run([FRONTEND, "check", "--lib", "lib", entry], {"PATH": str(RUST)})
        if not (rejected and refused and failed and all(
                code in CODE.findall(text) for text in (said, reason, message))):
            raise RuntimeError(f"{entry}: expected {code} from check and Core, got {reason} {message}")
    if refused and missing_entry(entry, reason):
        refused, reason = run([FRONTEND, "check", "--lib", "lib", entry], {"PATH": str(RUST)})
        if not refused:
            if not rejected:
                return entry, "library", ""
            return entry, "claim", ",".join(sorted(set(CODE.findall(said))))
    if rejected and not refused:
        return entry, LEAK, ",".join(sorted(set(CODE.findall(said))))
    if refused and not rejected:
        first = (reason.strip().splitlines() or ["no reason given"])[0]
        return entry, REFUSAL, NUMBER.sub("N", first.partition(": ")[2] or first)
    return entry, "", ""


def main():
    compiler, write = sys.argv[1], "--write" in sys.argv[2:]
    entries = sorted(str(path.relative_to(RUST))
                     for folder in FOLDERS for path in (RUST / folder).glob("*.pr"))
    with ThreadPoolExecutor(WORKERS) as pool:
        rows = list(pool.map(lambda entry: verdict(compiler, entry), entries))
    if not entries:
        sys.exit("empty rejection corpus")
    if {entry for entry, kind, _ in rows if kind == "unhandled"} != UNHANDLED.keys():
        sys.exit("incomplete unhandled effect checks")
    print(f"{len(UNHANDLED)} stricter unhandled effect checks")
    print(f"{sum(kind == 'library' for _, kind, _ in rows)} checked without an entry point")
    claims = {entry: code for entry, kind, code in rows if kind == "claim"}
    stale_codes = CERTIFICATES.keys() - set(entries)
    if stale_codes:
        sys.exit(f"missing certificate fixtures: {sorted(stale_codes)}")
    print(f"{len(claims)} library certificate disagreements")
    for entry, code in sorted(claims.items()):
        print(f"{entry}: accepted, reference rejected with {code}")
    found = {entry: (kind, detail) for entry, kind, detail in rows if kind in (LEAK, REFUSAL)}
    if write and not any(kind == LEAK for kind, _ in found.values()):
        lines = ["\t".join(COLUMNS)]
        lines += [f"{entry}\t{kind}\t{detail}" for entry, (kind, detail) in sorted(found.items())]
        TABLE.write_text("\n".join(lines) + "\n")
    listed = {}
    for line in TABLE.read_text().splitlines()[1:]:
        entry, kind, detail = line.split("\t")
        if entry in listed or kind != REFUSAL:
            sys.exit(f"invalid rejection exception: {entry}")
        listed[entry] = (kind, detail)
    actual = {entry: kind for entry, (kind, _) in found.items()}
    leaks = sum(1 for kind in actual.values() if kind == LEAK)
    print(f"{len(entries)} files, {leaks} leaks, {len(actual) - leaks} refusals")
    unlisted = sorted(entry for entry in actual if listed.get(entry) != found[entry])
    stale = sorted(entry for entry in listed if entry not in actual)
    for entry in unlisted:
        print(f"unlisted {actual[entry]}: {entry} ({found[entry][1]})")
    for entry in stale:
        print(f"no longer a {listed[entry]}, delete its row: {entry}")
    if leaks or unlisted or stale or claims:
        sys.exit(1)


if __name__ == "__main__":
    main()
