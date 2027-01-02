"""Stage zero must fail before compilation if any offline input drifts."""
from hashlib import sha256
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
import legacy
import legacy_solver
import legacy_fixtures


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
            self.assertIn("project_module_lines", (root / "src/Project.pr").read_text())
            self.assertTrue((root / "src/Project/Toml.pr").is_file())
            self.assertIn("list_each", (root / "src/Data/List/Traversal.pr").read_text())

    def test_legacy_project_preserves_pins(self):
        with TemporaryDirectory() as tmp:
            project = Path(tmp)
            legacy.stage_project(project)
            source = (ROOT / "prism.pr").read_text()
            self.assertIn('license = "MIT"', (project / "prism.pr").read_text())
            self.assertEqual((project / "prism.pr").read_text().replace('license = "MIT"', 'license = MIT'), source)
            self.assertEqual((project / "prism.lock").read_bytes(), (ROOT / "prism.lock").read_bytes())
            for module in ("Diagnostic", "Compiler/Lean", "Data/List/Traversal"):
                self.assertTrue((project / "src" / (module + ".pr")).is_file())

    def test_v39_executable_uses_the_pinned_solver(self):
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "src"
            build.stage_reference(src)
            original = (src / "Solve.pr").read_text()
            self.assertNotIn("sv_put", original)
            self.assertFalse((src / "Control/Solve.pr").exists())
            legacy_solver.stage(src)
            lib = (src / "Control/Solve.pr").read_text()
            projected = (src / "Solve.pr").read_text()
            self.assertEqual(sha256(lib.encode()).hexdigest(),
                             "d7005795fa82f0aaa2141f29af12be7751bfa24cb9dd23753a51e5f74fd0b252")
            self.assertEqual(sha256(projected.encode()).hexdigest(),
                             "c18a4052803e9099accad4d79f1a1d46fb9be6cbc2198cf225b425d73ed287a5")
            with self.assertRaises(ValueError):
                legacy_solver.annotations('let demo = "Solve(Sol)"')
            self.assertIn("sv_find(Int) : r", lib)
            self.assertIn("sv_put(w) : Unit", lib)
            self.assertIn("sv_put((x, desc))", lib)
            handler = legacy_solver.section(lib, "  var slots", "    return result => result")
            self.assertIn(handler + "    never tc_abort(err)", projected)
            self.assertIn("Solve(Sol, Option((Int, Sol)), (Int, Sol))", projected)
            for path in src.rglob("*.pr"):
                self.assertNotIn("Solve(Sol)", path.read_text(), path)
            with self.assertRaises(ValueError):
                legacy_solver.caller(original.replace("eval_solve", "renamed"), lib)
            with self.assertRaises(FileExistsError):
                legacy_solver.stage(src)

    def test_reference_discovery_preserves_every_declared_test(self):
        with TemporaryDirectory() as tmp:
            project = Path(tmp)
            legacy.stage_project(project)
            with patch.object(legacy_fixtures, "classify") as classify:
                legacy.stage_tests(None, project)
            classify.assert_called_once_with(None, project)
            for root in ("src", "tests"):
                for path in (ROOT / root).rglob("*.pr"):
                    if legacy_fixtures.DECLARATION.search(path.read_text()):
                        self.assertEqual((project / path.relative_to(ROOT)).read_bytes(),
                                         path.read_bytes(), path)
            trace = "fixtures/replay/observe.replay"
            self.assertEqual((project / trace).read_bytes(), (ROOT / trace).read_bytes())
            with self.assertRaises(ValueError):
                legacy.stage_test_entries(project / "src")

    def test_legacy_refusals_cannot_excuse_tests_or_changed_diagnostics(self):
        with TemporaryDirectory() as tmp:
            project = Path(tmp)
            manifest = project / "refusals.tsv"
            path = project / "tests/Case.pr"
            path.parent.mkdir()
            with patch.object(legacy_fixtures, "MANIFEST", manifest), \
                    patch.object(legacy_fixtures, "discover") as discover:
                for text in ("test fn t() = ()", "fn main() = ()"):
                    path.write_text(text)
                    digest = sha256(path.read_bytes()).hexdigest()
                    manifest.write_text(f"tests/Case.pr\t{digest}\tE5001\tForeign\n")
                    discover.return_value.returncode = 1
                    discover.return_value.stdout = ""
                    discover.return_value.stderr = "[E5001] Foreign"
                    if text.startswith("test"):
                        with self.assertRaisesRegex(ValueError, "review changed"):
                            legacy_fixtures.classify(None, project)
                        discover.assert_not_called()
                    else:
                        discover.return_value.stderr = "[E5005] Foreign"
                        with self.assertRaisesRegex(ValueError, "expected v39"):
                            legacy_fixtures.classify(None, project)
                    self.assertEqual(path.read_text(), text)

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
