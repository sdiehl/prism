"""Compare the installed command tree and build outputs across a driver change."""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from frontend_requests import run, saved_build


def compare(previous, candidate, root):
    def same(*args):
        expected = run([previous, *args], root)
        actual = run([candidate, *args], root)
        assert actual == expected, (args, expected, actual)
        return actual

    def tree(path):
        status, help_text, error = same(*path, "--help")
        assert status == 0 and not error, (path, status, error)
        status, _, _ = same(*path, "--unknown-driver-option")
        assert status != 0, path
        commands = help_text.partition(b"\nCommands:\n")[2].partition(b"\n\n")[0]
        children = re.findall(rb"^  ([\w-]+)\s", commands, re.M)
        assert children or path, "missing top-level command listing"
        return 1 + sum(tree((*path, name.decode())) for name in children)

    count = tree(())
    (root / "Main.pr").write_text("fn main() = println(42)\n")
    for argv in (("check", "--no-cache", "missing.pr"), ("dump", "invalid", "Main.pr"),
                 ("build", "--json", "missing.pr"), ("patch", "create-native"),
                 ("store", "read"), ("why", "effect", "main"), ("docs", "missing.pr")):
        assert same(*argv)[0] != 0, argv
    for general in (False, True):
        expected = saved_build(previous, root, general)
        assert saved_build(candidate, root, general) == expected
    print(f"{count} help and usage comparisons, command failures and saved builds passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        compare(args.previous.resolve(), args.candidate.resolve(), Path(tmp))
