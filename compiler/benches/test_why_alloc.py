"""End-to-end checks. Run with python3 benches/test_why_alloc.py."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

from why_alloc import COMPILER, HERE, RUST, build_tool, run


def rejects(reason, *args):
    proc = subprocess.run([COMPILER, *args], capture_output=True, timeout=120)
    assert proc.returncode and not proc.stdout and reason in proc.stderr.decode(), proc


def check(work, tool):
    def profile(name, source, mode, filename):
        path = work / filename
        ranked = json.loads(run(sys.executable, HERE / "why_alloc.py", name, source,
                                "--tool", tool, "--backend", mode, "-o", path))
        data = json.loads(path.read_bytes())
        assert data["subject"] == ranked["subject"]
        return path, data, ranked["sites"]

    source = RUST / "packages/compiler-explain/examples/shrink.pr"
    baseline, old, cold = profile("shrink", source, "rust", "rust.json")
    current, new, hot = profile("shrink", source, "prism", "prism.json")
    assert not cold and not hot
    assert new["events"][0][1:] == [0, 1, 0]
    assert new["events"][1][1:] == [0, 0, 0]
    alloc = ["why", "alloc", "shrink", source, "-O", "0", "--json", "--profile"]
    report = json.loads(run(COMPILER, *alloc, baseline))
    assert report["subject"] == old["subject"]
    assert report["sites"][0]["observed"]["hits"] == 1
    assert report["sites"][1]["observed"] is None
    rejects("stale", *alloc, current)

    compare = ["why", "slower", "shrink", current, "--against", baseline, "--json"]
    # Simulate a uniqueness miss to exercise the comparison independently
    # of the current ownership policies, which now agree on shrinking.
    new["events"][0][1:] = [1, 0, 1]
    new["samples_ns"] = old["samples_ns"]
    current.write_text(json.dumps(new))
    result = json.loads(run(COMPILER, *compare))
    assert "overlapping" in result["timing"]
    delta = result["first_divergence"]
    assert delta["baseline"]["hits"] == 1 and delta["current"]["fresh"] == 1
    assert "candidate" in delta["alignment"]
    new["input"] = "different input"
    new["samples_ns"] = [max(old["samples_ns"]) + 1] * 3
    current.write_text(json.dumps(new))
    result = json.loads(run(COMPILER, *compare))
    assert result["timing"] == "slower samples"
    assert all(s["alignment"] == "unmatched" for s in result["sites"])
    new["output"] = "changed"
    current.write_text(json.dumps(new))
    rejects("output mismatch", *compare)

    shared = work / "shared.pr"
    shared.write_text("""type Boxed = Boxed(Int)
fn bump(x) =
  match x of
    Boxed(a) => Boxed(a + 1)
fn main() =
  let v = Boxed(2)
  print(bump(v))
  print(v)
""")
    for mode in ("rust", "prism"):
        _, data, hot = profile("bump", shared, mode, "shared.json")
        assert data["events"][0][1:] == [1, 0, 1]
        assert hot[0]["observed"]["misses"] == 1


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        check(root, build_tool(root))
        print("allocation and comparison checks passed")
