"""Bootstrap adapters depend on the predecessor's declared capabilities."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from single_binary import first_edit


class TerminalBootstrap(unittest.TestCase):
    def adapter(self, *names):
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            launcher = work / "prism"
            launcher.write_text("#!/bin/sh\n")
            frontend = work / "frontend"
            packet = "".join(f"value\tprim_terminal_{name}\ttype\n" for name in names)
            frontend.write_text(f'#!/bin/sh\ntest "$1" = --primitives || exit 1\ncat <<EOF\n{packet}EOF\n')
            frontend.chmod(0o755)
            return first_edit(launcher, work, {"PATH": "/usr/bin:/bin"})

    def test_predecessor(self):
        self.assertEqual(self.adapter("read"), "Blocking.pr")

    def test_current(self):
        self.assertEqual(self.adapter("begin", "finish", "read"), "FirstEdit.pr")

    def test_missing_input(self):
        with self.assertRaisesRegex(ValueError, "lacks terminal input"):
            self.adapter()
