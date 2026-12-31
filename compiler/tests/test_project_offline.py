"""Small refusal controls for the host-specific compiler build manifest."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import project_offline as offline


class OfflineBuild(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def test_missing_indexed_body_names_digest(self):
        generation = self.root / "Main.pr"
        (generation / "index").mkdir(parents=True)
        key, body = "a" * 64, "b" * 64
        (generation / "index/names").write_text(f"core\troot\t{key}\n")
        index = offline.object_path(generation, key)
        index.parent.mkdir(parents=True)
        index.write_text(f"prism.core-index/1\troot\ndef main\taddress\t{body}\n")
        with self.assertRaisesRegex(ValueError, f"missing Core body {body} in Main.pr"):
            offline.check_bodies(generation)

    def test_unclassified_executable(self):
        (self.root / "src").mkdir()
        (self.root / "src/Extra.pr").write_text("fn main() = ()\n")
        for name in ("prism.pr", "prism.lock"):
            (self.root / name).touch()
        with patch.object(offline, "SUPPORT", ()):
            with self.assertRaisesRegex(ValueError, "unclassified.*Extra.pr"):
                offline.inventory(self.root)

    def test_build_inputs_bound_to_root(self):
        project = self.root / "compiler"
        seed = self.root / "seed"
        bundle = self.root / "bundle"
        for name in ("bin/prism", "bin/compiler", "bin/frontend", "bin/store-host",
                     "runtime/libprism_rt.a", "lib/compiler.lock", "lib/prelude.pr", "build.json"):
            path = seed / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"seed")
        project.mkdir()
        (project / "compiler-version").write_text("0.42.0")
        graph = self.root / "graph.tar"
        graph.write_bytes(b"graph")
        with patch.object(offline, "host", return_value={"machine": "test"}), \
             patch.object(offline, "roots", return_value={}), \
             patch.object(offline, "inventory", return_value={"compiler-version": "digest"}):
            key = offline.freeze(project, seed, graph, bundle)
            offline.load(bundle, key)
            with self.assertRaisesRegex(ValueError, "requested root"):
                offline.load(bundle, "0" * 64)
            with patch.object(offline, "host", return_value={"machine": "other"}):
                with self.assertRaisesRegex(ValueError, "incompatible"):
                    offline.load(bundle, key)
            (bundle / "payload/seed/runtime/libprism_rt.a").unlink()
            with self.assertRaisesRegex(ValueError, "missing build object seed/runtime/libprism_rt.a"):
                offline.load(bundle, key)
            (bundle / "payload/graph.tar").write_bytes(b"other")
            with self.assertRaisesRegex(ValueError, "different build object graph.tar"):
                offline.load(bundle, key)
