"""Compare selected source definitions against a fresh reference namespace."""
import argparse
import json
import os
import re
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

SOURCE = """fn leaf(x : Int) = x + 7

fn caller(x : Int) = leaf(x)

fn pick(x : Int, y : Int) = x - y

fn local(x : Int) =
  let y = x + 1
  y + x

fn literal() = "λ"

fn even(n : Int) : Bool =
  if n == 0 then true else odd(n - 1)

fn odd(n : Int) : Bool =
  if n == 0 then false else even(n - 1)

fn noop() = ()

fn negate(x : Int) = -x

fn borrowed(borrow text : String) = text

fn shadow(x : Int) = let x = x + 1 in x

fn countdown(n : Int) : Int = if n == 0 then 0 else countdown(n - 1)

fn left(n : Int) : Int = right(n)

fn right(n : Int) : Int = left(n)

fn main() = println(caller(3))
"""


def check(root, reference, image, source, names):
    path = root / "Graph.pr"
    path.write_text(source)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env.update(PRISM_COMPILER_CACHE="0", HOME=str(root))
    doc = subprocess.run([reference, "dump", "namespace", path], cwd=root, env=env,
                         capture_output=True, timeout=120, check=True)
    expected = {d["meta"]["name"]: d["hash"] for d in json.loads(doc.stdout)["defs"]}
    found = {}
    for name in names:
        p = subprocess.run([image / "bin/frontend", "identity", name, "--lib", image / "lib", path],
                           cwd=root, env=env, capture_output=True, timeout=90)
        got = p.stdout.decode().strip()
        if name == "absent":
            if not 0 < p.returncode < 126 or got or not p.stderr:
                raise ValueError((name, "expected refusal", p))
        elif p.returncode or got != expected[name]:
            raise ValueError((name, expected[name], got, p.stderr))
        else:
            found[name] = got
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("image", type=Path)
    args = parser.parse_args()
    ref, image = args.reference.resolve(), args.image.resolve()
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        base = check(root, ref, image, SOURCE,
                     ["leaf", "caller", "pick", "local", "literal", "even", "odd",
                      "noop", "negate", "borrowed", "shadow", "countdown", "left", "right", "main", "absent"])
        if base["left"] != base["right"] or base["even"] == base["odd"]:
            raise ValueError("incorrect recursive partition")
        renamed = SOURCE.replace("leaf", "renamed").replace("even", "first").replace("odd", "second")
        renamed = re.sub(r"\bx\b", "arg", renamed)
        same = check(root, ref, image, renamed, ["renamed", "caller", "first", "second", "local"])
        for a, b in zip(("leaf", "caller", "even", "odd", "local"), same):
            if base[a] != same[b]:
                raise ValueError((a, "rename changed identity"))
        changed = check(root, ref, image, SOURCE.replace("x + 7", "x + 8"), ["leaf", "caller", "even"])
        if any(base[k] == changed[k] for k in ("leaf", "caller")) or base["even"] != changed["even"]:
            raise ValueError("incorrect dependency propagation")
        print("typed identity agrees with the reference across renames and edits")


if __name__ == "__main__":
    main()
