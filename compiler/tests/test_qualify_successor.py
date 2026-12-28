from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import qualify_successor as qualification


class FixedPoint(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name).resolve()
        self.root = self.project / "target/prism-bootstrap.test"
        for name in ("stage2", "stage3"):
            stage = self.root / name
            stage.mkdir(parents=True)
            for unit in ("choice", "frontend", "compiler"):
                for suffix, _ in qualification.PHASES:
                    (stage / (unit + suffix)).write_bytes(b"same")
        self.log = self.project / "log"
        self.log.write_text(f"bootstrap artifacts {self.root}\nnative fixed point passed\n")

    def test_artifacts(self):
        self.assertEqual(len(qualification.verify(self.project, self.log, 0)), 12)
        for status in (1, -11):
            with self.assertRaises(ValueError):
                qualification.verify(self.project, self.log, status)
        path = self.root / "stage3/compiler.lowered"
        path.write_bytes(b"different")
        with self.assertRaises(ValueError):
            qualification.verify(self.project, self.log, 0)
        path.unlink()
        with self.assertRaises(ValueError):
            qualification.verify(self.project, self.log, 0)
        path.symlink_to(self.root / "stage2/compiler.lowered")
        with self.assertRaises(ValueError):
            qualification.verify(self.project, self.log, 0)

    def test_log(self):
        for text in ("", "native fixed point passed\n", self.log.read_text() * 2):
            self.log.write_text(text)
            with self.assertRaises(ValueError):
                qualification.verify(self.project, self.log, 0)


if __name__ == "__main__":
    unittest.main()
