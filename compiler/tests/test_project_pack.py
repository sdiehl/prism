"""Small controls for the compiler pack gate, independent of a compiler build."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import project_pack
from project_roundtrip import check_coverage


class ProjectPack(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        index = self.root / "generation/index"
        index.mkdir(parents=True)
        (index / "deps").write_text("file\tsrc/Main.pr\n")
        (index / "names").write_text("external\tsrc/Runtime/host.c\n")
        self.generations = dict.fromkeys(project_pack.ENTRIES, index.parent)
        self.files = {
            "vendor/test.bundle": b"bundle\x00\xff",
            "src/Runtime/host.c": b"host input",
            "lib/prelude.pr": b"prelude",
        }

    def archive(self, name, files):
        path = self.root / name
        with patch.object(project_pack, "inputs", return_value=files):
            project_pack.pack(path, self.generations, self.root, self.root)
        return path

    def test_stable_and_binary_safe(self):
        first = self.archive("a", self.files.items())
        second = self.archive("b", reversed(self.files.items()))
        self.assertEqual(first.read_bytes(), second.read_bytes())
        dest = self.root / "unpacked"
        project_pack.unpack(first, dest)
        for name, data in self.files.items():
            self.assertEqual((dest / "inputs" / name).read_bytes(), data)

    def test_changed_external_bytes_refused(self):
        path = self.archive("a", self.files.items())
        path.write_bytes(path.read_bytes().replace(b"host input", b"lost input"))
        with self.assertRaisesRegex(ValueError, "corrupt input"):
            project_pack.unpack(path, self.root / "unpacked")

    def test_missing_root_refused(self):
        del self.generations["Browser.pr"]
        with self.assertRaisesRegex(ValueError, "incomplete compiler generations"):
            self.archive("a", self.files.items())

    def test_new_module_requires_coverage(self):
        (self.root / "src").mkdir()
        (self.root / "src/New.pr").touch()
        with self.assertRaisesRegex(ValueError, "src/New.pr"):
            check_coverage(self.root, {"src/SessionGraph.pr"})
