"""Stop the real store writer while its lock and head transition are live."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from graph_review import COMPILER, interrupted


class Publication(unittest.TestCase):
    def test_interruption_and_competition(self):
        with TemporaryDirectory() as tmp:
            store = Path(tmp)
            host, watched = store / "host", store / "watched"
            for source, exe in (("src/Runtime/store_host.c", host),
                                ("tests/fixtures/graph/Interrupt.c", watched)):
                subprocess.run(["clang", "-Werror", COMPILER / source, "-o", exe], check=True)
            parent, base, new, other = [store / (c * 64) for c in "0123"]
            head = store / "HEAD"
            head.write_text(f"{parent.name} {base.name}\n")
            for point in ("before", "after"):
                interrupted(host, watched, base, new, other, point)
            stale = subprocess.run([host, "advance", store, base.name, other.name],
                                   capture_output=True)
            self.assertNotEqual(stale.returncode, 0)
            self.assertIn(b"stale project head", stale.stderr)
            self.assertEqual(head.read_text(), f"{base.name} {new.name}\n")
            subprocess.run([host, "advance", store, new.name, base.name], check=True)
            self.assertEqual(head.read_text(), f"{new.name} {base.name}\n")
