"""The packaging gate only accepts independently reproduced release artifacts."""
import json
import platform
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from release_image import inputs, tree_digest, verify
from native_bootstrap import PHASES
import archive
import verify_archive
from seed import RELEASE_ROOT


class ReleaseImage(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        for name in ("inputs", "image"):
            (self.root / name).mkdir()
        work = self.root / "O2"
        project = work / "project"
        pair = project / "target/prism-bootstrap.test"
        for name in ("stage2", "stage3"):
            stage = pair / name
            stage.mkdir(parents=True)
            for unit in ("frontend", "compiler", "choice"):
                for suffix, _ in PHASES:
                    (stage / (unit + suffix)).write_bytes(b"identical")
        log = work / "bootstrap.log"
        log.write_text(f"bootstrap artifacts {pair}\nnative fixed point passed\n")
        self.receipt = dict(backend_opt=2, inputs=tree_digest(self.root / "inputs"),
                            image=tree_digest(self.root / "image"),
                            levels={"2": {"sha256": verify(project, log, 0)}})
        self.save()

    def save(self):
        (self.root / "qualification.json").write_text(json.dumps(self.receipt))

    def test_wrong_level(self):
        self.receipt["backend_opt"] = 0
        self.save()
        with self.assertRaisesRegex(ValueError, "backend O2"):
            inputs(self.root)

    def test_changed_pair(self):
        _, stages = inputs(self.root)
        for stage in stages:
            (stage / "compiler").write_bytes(b"both altered")
        with self.assertRaisesRegex(ValueError, "changed after"):
            inputs(self.root)

    def test_changed_library(self):
        (self.root / "image/runtime").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "changed qualification image"):
            inputs(self.root)


class ReleaseArchive(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dist = Path(tmp.name)
        self.target = archive.TARGETS[platform.system(), platform.machine()]
        self.version = "1.2.3"
        self.binary = self.dist / "prism"
        self.binary.write_bytes(b"changed")
        self.receipt = dict(compiler=self.version, backend="llvm", core_opt=2, backend_opt=2,
                            sections=dict(removed_symbols=["unused"]), stdlib=RELEASE_ROOT,
                            sizes=dict(prism=dict(stripped=7, sha256="0" * 64)))
        (self.dist / "build.json").write_text(json.dumps(self.receipt))

    def test_reject_repacked_binary(self):
        archive.write_archive(self.binary, self.dist, self.version)
        with self.assertRaisesRegex(ValueError, "does not match qualification"):
            verify_archive.verify(self.dist, None, self.version, self.target)

    def test_reject_corrupt_archive(self):
        archive.write_archive(self.binary, self.dist, self.version)
        next(self.dist.glob("*.tar.gz")).write_bytes(b"corrupt")
        with self.assertRaisesRegex(ValueError, "checksum"):
            verify_archive.verify(self.dist, None, self.version, self.target)

    def test_reject_wrong_release(self):
        with self.assertRaisesRegex(ValueError, "version"):
            verify_archive.verify(self.dist, None, "1.2.4", self.target)
        with self.assertRaisesRegex(ValueError, "host"):
            verify_archive.verify(self.dist, None, self.version, "other")


if __name__ == "__main__":
    unittest.main()
