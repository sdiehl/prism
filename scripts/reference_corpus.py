"""Check the shared observations against the installed legacy interpreter."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from behavior import ROOT, inventory


def compare(driver, path, case, root):
    running = "stdout" in case
    source = root / "Input.pr"
    # File cases must never touch user or sibling-test paths.
    source.write_text(path.read_text().replace("/tmp/prism_fs_", "prism_fs_"))
    if path.name == "read_bad_utf8.pr":
        fixture = Path("tests/cases/run/bad_utf8.bin")
        (root / fixture).parent.mkdir(parents=True)
        (root / fixture).write_bytes((ROOT / fixture).read_bytes())

    def invoke(command):
        return subprocess.run([driver, command, source.name], cwd=root, capture_output=True,
                              input=case.get("stdin", "").encode(), timeout=90,
                              env=dict(os.environ, HOME=str(root), TMPDIR=str(root)))

    result = invoke("run" if running else "check")
    if not running:
        code = re.search(rb"\[(E\d+)\]", result.stderr)
        actual = (result.returncode, code[1].decode() if code else None)
        if actual != (int("code" in case), case.get("code")):
            raise ValueError(f"unexpected check outcome {actual}")
        return "rejection" if "code" in case else "acceptance"

    out = case["stdout"]
    if "status" not in case:
        out += f"=> {case.get('value', '()')}\n"
    err = case.get("stderr", "").encode()
    if path.name == "read_bad_utf8.pr":
        # The pinned guest observation uses the native runtime prefix.
        err = b"fatal: " + err.removeprefix(b"prism: ")
    if result.stderr != err:
        # Compare compilation output separately, without filtering any guest bytes.
        checked = invoke("check")
        if checked.returncode:
            raise ValueError("run and check disagree on acceptance")
        err = checked.stderr + err
    for channel, expected in (("stdout", out.encode()), ("stderr", err),
                              ("returncode", case.get("status", 0))):
        if getattr(result, channel) != expected:
            raise ValueError(f"wrong {channel}")
    return "execution"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    opts = parser.parse_args()
    driver = opts.reference.resolve(strict=True)
    version = subprocess.check_output([driver, "--version"], text=True).strip()

    def audit(pair):
        path, case = pair
        try:
            with TemporaryDirectory() as tmp:
                return compare(driver, path, case, Path(tmp))
        except (ValueError, subprocess.TimeoutExpired) as error:
            return f"failed: {error}"

    cases = inventory()
    with ThreadPoolExecutor(opts.jobs) as pool:
        rows = dict(zip((str(p.relative_to(ROOT)) for p in cases), pool.map(audit, cases.items()), strict=True))
    opts.receipt.parent.mkdir(parents=True, exist_ok=True)
    opts.receipt.write_text(json.dumps(dict(reference=version, results=rows), indent=2) + "\n")
    failures = {p: s for p, s in rows.items() if s.startswith("failed:")}
    print(f"{version} {len(rows)} cases, disagreements {len(failures)}")
    if failures:
        raise SystemExit(failures)


if __name__ == "__main__":
    main()
