"""Stop the real store writer while its lock and head transition are live."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from project_publication import interrupted, publication_command, writers


class Publication(unittest.TestCase):
    def test_interruption_and_competition(self):
        with TemporaryDirectory() as tmp:
            store = Path(tmp)
            host, watched = writers(store)
            parent, base, new, other = [store / (c * 64) for c in "0123"]
            head = store / "HEAD"
            head.write_text(f"{parent.name} {base.name}\n")
            for point in ("before", "after"):
                interrupted(host, watched, base, new, other, point)
            stale = subprocess.run(publication_command(host, base, other), cwd=store,
                                   capture_output=True)
            self.assertNotEqual(stale.returncode, 0)
            self.assertIn(b"stale project head", stale.stderr)
            self.assertEqual(head.read_text(), f"{base.name} {new.name}\n")
            # A rollback checked by the CLI before a competing transition
            # must still match the parent under the actual writer lock.
            wrong = subprocess.run([host, "rollback", store, new.name, other.name],
                                   capture_output=True)
            self.assertIn(b"stale project head", wrong.stderr)
            self.assertEqual(head.read_text(), f"{base.name} {new.name}\n")
            subprocess.run([host, "rollback", store, new.name, base.name], check=True)
            self.assertEqual(head.read_text(), f"{new.name} {base.name}\n")

    def test_cancelled_stage_and_late_edit(self):
        with TemporaryDirectory() as tmp:
            store = Path(tmp)
            host, _ = writers(store)
            new, base, other = [store / (c * 64) for c in "123"]
            head = store / "HEAD"
            head.write_text(f"{new.name} {base.name}\n")
            # Simulate cancellation before either private file is complete.
            for name in (".next-head", ".next-checkout"):
                (store / name).write_bytes(b"partial")
            saved = store / "saved"
            saved.mkdir()
            (saved / "Leaf.pr").write_text("fn answer() = 42\n")
            leaf = store / "Leaf.pr"
            leaf.write_text("-- concurrent edit\nfn answer() = 42\n")
            publish = [host, "publish", store, base.name, other.name, "a" * 64, saved, "Leaf.pr"]
            conflict = subprocess.run(publish, cwd=store, capture_output=True)
            self.assertIn(b"working source conflict", conflict.stderr)
            self.assertFalse(list(store.glob(".next-*")))
            self.assertEqual(head.read_text(), f"{new.name} {base.name}\n")
            leaf.write_bytes((saved / "Leaf.pr").read_bytes())
            subprocess.run(publish, cwd=store, check=True)
            self.assertEqual(head.read_text(), f"{base.name} {other.name}\n")
            self.assertFalse(list(store.glob(".next-*")))

    def test_malformed_predecessor_and_missing_receipt(self):
        with TemporaryDirectory() as tmp:
            store = Path(tmp)
            host, _ = writers(store)
            base, new = [store / (c * 64) for c in "12"]
            head = store / "HEAD"
            head.write_text(f"{'z' * 64} {base.name}\n")
            cmd = publication_command(host, base, new)
            refused = subprocess.run(cmd, cwd=store, capture_output=True)
            self.assertIn(b"stale project head", refused.stderr)
            head.write_text(f"{'0' * 64} {base.name}\n")
            cmd[1] = "continue"
            refused = subprocess.run(cmd, cwd=store, capture_output=True)
            self.assertIn(b"working source conflict", refused.stderr)
            self.assertEqual(head.read_text(), f"{'0' * 64} {base.name}\n")
