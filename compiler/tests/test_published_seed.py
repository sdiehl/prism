"""Check the release pin, platform choice and archive layout without network access."""
import hashlib
from io import BytesIO
import json
from pathlib import Path
import sys
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import published_seed as seed


class PublishedSeed(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.archive = self.root / "archive"
        self.pin = json.loads(seed.PIN.read_text())
        self.version = self.pin["version"]

    def fixture(self, target, version, symlink=False):
        content = f"#!/bin/sh\necho prism {version}\n".encode()
        with tarfile.open(self.archive, "w:gz") as tar:
            entry = tarfile.TarInfo(f"prism-{self.version}-{target}/prism")
            if symlink:
                entry.type = tarfile.SYMTYPE
                entry.linkname = "other"
            else:
                entry.size = len(content)
            tar.addfile(entry, BytesIO(content))
        self.pin["sha256"][target] = hashlib.sha256(self.archive.read_bytes()).hexdigest()

    def install(self, system, machine):
        pin = self.root / "bootstrap.json"
        pin.write_text(json.dumps(self.pin))
        with patch.object(seed, "PIN", pin), patch.object(seed.platform, "system", return_value=system), \
                patch.object(seed.platform, "machine", return_value=machine):
            seed.install(self.root / machine, self.archive)

    def test_all_hosts(self):
        self.assertEqual(set(seed.TARGETS.values()), set(self.pin["sha256"]))
        for host, arch, target in [("Linux", "x86_64", "x86_64-unknown-linux-gnu"),
                                   ("Linux", "aarch64", "aarch64-unknown-linux-gnu"),
                                   ("Darwin", "arm64", "aarch64-apple-darwin")]:
            with self.subTest(target=target):
                self.fixture(target, self.version)
                self.install(host, arch)
                self.assertTrue((self.root / arch / "bin/prism").is_file())

    def test_refuse_before_install(self):
        target = "aarch64-apple-darwin"
        for error in ("checksum", "invalid executable", "wrong version"):
            with self.subTest(error=error):
                self.fixture(target, "other", symlink=error == "invalid executable")
                if error == "checksum":
                    self.archive.write_bytes(b"corrupt")
                with self.assertRaisesRegex(ValueError, error):
                    self.install("Darwin", "arm64")
                self.assertFalse((self.root / "arm64").exists())
