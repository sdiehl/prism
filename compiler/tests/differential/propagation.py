"""A changed interface can stop one or two edges away, or require the whole project."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def exercise(image, root):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env["PRISM_CHECK_CACHE"] = str(root / "cache")

    def run(*args):
        return subprocess.run([image / "bin/prism", *args, "Main.pr"], env=env, cwd=root,
                              capture_output=True, timeout=90)

    def compare(expect):
        warm, cold = run("check", "--stats"), run("check", "--no-cache")
        if (warm.returncode or cold.returncode or warm.stdout != cold.stdout
                or expect.encode() not in warm.stderr or cold.stderr):
            raise ValueError((expect, warm, cold))

    def write(name, text):
        (root / f"{name}.pr").write_text(text + "\n")

    write("Leaf", "pub fn value() = 1")
    write("Relay", "import Leaf (value)\npub fn relay() = value()")
    write("Fence", "import Relay (relay)\npub fn stable_value() = let x = relay() in 7")
    write("Main", "import Fence (stable_value)\nfn main() = stable_value() + 1")
    compare("full cold")
    write("Leaf", "pub fn value() = true")
    why = json.loads(run("why", "rebuild", "--json").stdout)
    if why["path"] != ["Leaf", "Relay", "Fence", "Main"] or why["stopped_at"] != "Fence":
        raise ValueError(why)
    compare("interface changed Leaf, stopped at Fence")
    compare("hit")
    # The old Int expectation in the entry must become visible when the
    # fence changes too. A failed propagation must not publish a receipt.
    write("Fence", "import Relay (relay)\npub fn stable_value() = relay()")
    warm, cold = run("check"), run("check", "--no-cache")
    if not (0 < warm.returncode < 126 and (warm.returncode, warm.stdout, warm.stderr)
            == (cold.returncode, cold.stdout, cold.stderr)):
        raise ValueError((warm, cold))
    write("Fence", "import Relay (relay)\npub fn stable_value() = let x = relay() in 7")
    compare("hit")
    print("two-hop propagation, rejected edit and receipt reuse passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    with TemporaryDirectory() as tmp:
        exercise(parser.parse_args().image.resolve(), Path(tmp))
