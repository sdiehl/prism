"""Exercise the public site client outside the compiler's module search path."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

PACKAGE = Path(__file__).resolve().parents[2] / "packages/compiler-analysis"
EXAMPLES = PACKAGE / "examples"


def exercise(driver, root):
    env = dict(PATH=os.environ["PATH"], HOME=str(root), PRISM_CHECK_CACHE=str(root / "cache"))

    if "PRISM_CC" in os.environ:
        env["PRISM_CC"] = os.environ["PRISM_CC"]

    def run(*args, error=None):
        p = subprocess.run(args, cwd=root, env=env, timeout=120, capture_output=True, text=True)
        if error:
            assert p.returncode == 1 and error in p.stderr and not p.stdout, (args, p)
        else:
            assert p.returncode == 0, (args, p.stderr)
        return p.stdout

    shutil.copytree(PACKAGE / "src", root / "client")
    run(driver, "build", "client/Site.pr", "-o", "site")
    leaf = root / "Leaf.pr"
    for source in EXAMPLES.glob("*.pr"):
        shutil.copyfile(source, root / source.name)
    original = leaf.read_text()
    run(driver, "check", "Main.pr")
    changed = original.replace("42", "43")
    leaf.write_text(changed)
    receipt = root / "receipt.json"
    capture = root / "alloc.json"
    receipt.write_text(run(driver, "why", "rebuild", "Main.pr", "--json"))
    report = json.loads(receipt.read_text())
    files = [unit["file"] for unit in report["dependencies"]["units"].values()]
    assert len(files) == 3, files
    client = ["./site", capture, receipt]
    # General lowering wraps this effectful function in a generated driver.
    # Its first product has no source site. Never borrow the enclosing span.
    generated = run(driver, "why", "alloc", "Leaf.shrink", "Main.pr", "--json", "-O0", "--general")
    capture.write_text(generated)
    run(*client, json.loads(generated)["sites"][0]["site"], *files, error="no source origin")
    raw = run(driver, "why", "alloc", "Leaf.shrink", "Main.pr", "--json", "-O0")
    capture.write_text(raw)
    alloc = json.loads(raw)
    assert "Leaf.pr bytes" in alloc["origin"], alloc["origin"]
    path = alloc["sites"][0]["site"]
    answer = json.loads(run(*client, path, *files))
    assert answer["fresh"] is None and len(answer["origin_id"]) == 64
    assert answer["name"] == "Leaf.shrink" and answer["module"] == "Leaf", answer
    assert answer["callers"] == ["Leaf.value"] and answer["tests"] == ["affected"], answer
    assert answer["path"] == ["Leaf", "Middle", "Main"], answer
    assert answer["stopped_at"] == "Leaf" and "unchanged" in answer["decision"]
    assert answer["reason"] == alloc["sites"][0]["reason"]
    assert answer["parameters"] and answer["result"] and answer["effects"], answer
    assert answer["expression"]["source"] == "Small(a)", answer
    assert "fn shrink" in answer["definition"]["source"]
    assert run(*client, path, *files) == run(*client, path, *reversed(files))
    # Distinguish a measurement from the absence of a profile.
    profile = dict(format="prism-alloc-profile-v1", backend="prism", function="Leaf.shrink",
                   subject=alloc["subject"], sites=alloc["sites"],
                   events=[[site["site"], 1, 0, 1] for site in alloc["sites"]])
    (root / "profile.json").write_text(json.dumps(profile))
    capture.write_text(run(driver, "why", "alloc", "Leaf.shrink", "Main.pr", "--json",
                           "-O0", "--profile", "profile.json"))
    assert json.loads(run(*client, path, *files))["fresh"] == 1
    capture.write_text(raw)
    run(*client, "missing", *files, error="missing or ambiguous site")
    run(*client, path, *files[:-1], error="missing")
    run(*client, path, *files, files[0], error="ambiguous sources")
    capture.write_text(raw.replace('"outcome":', '"outcome":"wrong","old":', 1))
    run(*client, path, *files, error="inconsistent query evidence")
    capture.write_text(raw)
    leaf.write_text(original)
    run(*client, path, *files, error="stale source")
    receipt.write_text(run(driver, "why", "rebuild", "Main.pr", "--json"))
    run(*client, path, *files, error="stale source")
    print("verified site, transitive test, rebuild path and stale evidence checks passed")


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        exercise(Path(sys.argv[1]).resolve(), Path(temp))
