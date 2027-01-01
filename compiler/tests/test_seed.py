"""Stage zero must fail before compilation if any offline input drifts."""
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import build
import seed
import inputs


class Seed(unittest.TestCase):
    def test_seed_modules(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            seed.sources("lib", root / "lib")
            seed.packages(root / "modules")
            for module in ("Data/Provenance", "Data/TreeDiff", "Filesystem", "Temp", "Glob", "Toolchain"):
                self.assertTrue((root / "lib/std" / (module + ".pr")).is_file())
                self.assertFalse((root / "modules" / (module + ".pr")).exists())

    def test_reference_syntax(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            build.stage_reference(root / "src")
            seed.sources("lib", root / "lib")
            self.assertNotIn("EDefinitionScope", (root / "lib/std/Syntax/Ast.pr").read_text())
            for module in ("Ast", "Walk", "Codec/Encode", "Codec/Nodes"):
                source = root / "src/Syntax" / (module + ".pr")
                self.assertIn("EDefinitionScope", source.read_text())
            self.assertIn("backward_growing_sets", (root / "src/Data/Dataflow.pr").read_text())
            self.assertIn("list_each", (root / "src/Data/List/Traversal.pr").read_text())

    def test_formatter_matches_current_library(self):
        with TemporaryDirectory() as tmp:
            std = Path(tmp)
            shutil.copytree(ROOT / "src/Syntax", std / "Syntax")
            inputs.check_formatter(std)
            (std / "Syntax/Format/Pat.pr").write_text("changed")
            with self.assertRaisesRegex(ValueError, "refresh compiler formatter"):
                inputs.check_formatter(std)

    def test_inputs(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(ROOT / "vendor", root / "vendor")
            for name in ("prism-version", "prism.lock", "prism.pr"):
                shutil.copy2(ROOT / name, root)
            with patch.object(seed, "ROOT", root):
                scheme, std = seed.packages(root / "modules")
                self.assertTrue((root / "modules/LLVM/Print.pr").is_file())
                self.assertTrue((root / "modules/Compiler/Explain.pr").is_file())
                output = f"scheme {scheme}\nversion {(root / 'prism-version').read_text().strip()}\nroot {std}\n"
                with patch.object(seed.subprocess, "check_output", return_value=output) as probe:
                    seed.verify("compiler")
                    probe.return_value = output.replace(std, "unknown")
                    with self.assertRaisesRegex(ValueError, "expected Prism"):
                        seed.verify("compiler")
                    probe.reset_mock()
                    inputs = (p for p in (root / "vendor").rglob("*") if p.is_file())
                    for file in (root / "prism.lock", root / "prism.pr", *inputs):
                        with self.subTest(file=file):
                            before = file.read_bytes()
                            file.write_bytes(b"damaged")
                            with self.assertRaises(ValueError):
                                seed.verify("compiler")
                            file.write_bytes(before)
                    probe.assert_not_called()


if __name__ == "__main__":
    unittest.main()
