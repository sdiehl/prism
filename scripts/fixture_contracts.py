"""Run executable templates and the test runner's own outcome contracts."""
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
GROUPS = ("perf", "fuse", "prism_test")
EXAMPLES = {"heat": "stencil", "grid_heat": "heat"}


def inventory(rows):
    files = {p for group in GROUPS for p in (ROOT / "tests/cases" / group).glob("*.pr")}
    cases = {ROOT / row["file"]: row for row in rows}
    if len(cases) != len(rows) or files != cases.keys() or not all(
            any(p.parent.name == group for p in files) for group in GROUPS):
        raise ValueError(f"duplicate, empty or missing fixture group: {files ^ cases.keys()}")
    return cases


def render(path):
    text = path.read_text()
    if path.stem in EXAMPLES:
        example = ROOT / "examples" / (EXAMPLES[path.stem] + ".pr")
        prefix, main, _ = example.read_text().partition("fn main(")
        if not main:
            raise ValueError(f"no main in {example}")
        text = prefix + text
    geometry = "2, 2, 2" if path.stem == "matmul_bounds" else "0, 1, 4"
    return (text.replace("__N__", "8").replace("__GEOMETRY__", geometry)
            .replace("__PIPELINE__", "Seq.sum(Seq.range(1, 9))")
            .replace("run_strategy(app)", "run_async(app)"))


def exercise(driver, path, case):
    tests = path.parent.name == "prism_test"
    command = (["test", "--format", "json", "--timeout-ms", "2000", "--fail-if-no-tests"]
               if tests else ["run", "-O2"])
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / path.name).write_text(render(path))
        result = subprocess.run([driver, *command, "--backend-opt", "0", path.name], cwd=tmp,
                                capture_output=True, stdin=subprocess.DEVNULL, timeout=90)
    if tests:
        events = [json.loads(line) for line in result.stdout.splitlines()]
        outcomes = [(e["id"].split("::")[-1], e["event"][5:]) for e in events
                    if e["event"] in ("test_passed", "test_failed", "test_skipped")]
        if (result.returncode == case["exit"] and sorted(outcomes) == sorted(case["tests"].items())
                and case.get("error", "").encode() in result.stderr):
            return "pass"
    else:
        expected = (path.with_name(case["golden"]).read_bytes() if "golden" in case
                    else case["stdout"].encode())
        if (result.returncode, result.stdout, result.stderr) == (0, expected, b""):
            return "pass"
    return f"exit {result.returncode}: {result.stderr[:250]!r} {result.stdout[:250]!r}"
