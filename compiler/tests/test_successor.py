"""The source archive and successor toolchain have no reference checkout."""
from pathlib import Path
import shutil
import sys
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import dependencies
import inputs
import semantic_prelude
import seed
import successor


class Successor(unittest.TestCase):
    def test_runtime_cell_flags_match_the_bundled_header(self):
        layout = (ROOT / "src/Runtime/Layout.pr").read_text()
        with tarfile.open(ROOT / "vendor/release/seed.tar.gz") as archive:
            header = archive.extractfile("runtime/prism_internal.h").read().decode()
        for name, macro in (("static_bit", "PRISM_STATIC_CELL"), ("arena_bit", "PRISM_ARENA_OWNED")):
            line = next(row for row in layout.splitlines() if row.startswith(f"pub let {name} = "))
            self.assertIn(f"#define {macro} (1L << {int(line.split()[-1])})", header)

    def test_no_compiler_needed_for_source(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp) / "Stage0.pr"
            with patch.object(seed.subprocess, "check_output", side_effect=AssertionError):
                successor.stamp(out)
            self.assertIn(f'"{successor.source_version()}"', out.read_text())

    def test_reject_drift_before_writing(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(ROOT / "vendor", root / "vendor")
            for file in ("prism.pr", "prism.lock", "prism-version", "compiler-version"):
                shutil.copyfile(ROOT / file, root / file)
            with patch.object(seed, "ROOT", root), patch.object(successor, "ROOT", root):
                for file in ("vendor/release/seed.tar.gz", "vendor/release/prism.lock",
                             "vendor/seed.tar.gz", "vendor/int_to_float.inc", "prism.lock", "prism-version", "compiler-version"):
                    path = root / file
                    original = path.read_bytes()
                    path.write_bytes(b"changed")
                    with self.assertRaises(ValueError):
                        successor.stamp(root / "Stage0.pr")
                    self.assertFalse((root / "Stage0.pr").exists())
                    path.write_bytes(original)

    def test_promoted_lock_survives_split_tool_install(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            project, image = base / "project", base / "image"
            (project / "src").mkdir(parents=True)
            (image / "bin").mkdir(parents=True)
            successor.stamp(project / "src/Stage0.pr")
            shutil.copyfile(ROOT / "prism.lock", project / "prism.lock")
            with patch.object(successor, "libraries"), patch.object(successor.subprocess, "run"):
                receipt = successor.pinned_resources(image, project)
                successor.install_tools(image, project / "src", {})
            installed = (image / "lib/compiler.lock").read_bytes()
            self.assertEqual(installed, seed.release_file("prism.lock").read())
            self.assertNotEqual(installed, (project / "prism.lock").read_bytes())
            self.assertEqual(receipt["abi"], seed.RELEASE_ROOT)
            self.assertEqual(seed.sha256(installed).hexdigest(), receipt["lock"])
            semantic_prelude.require_library(image / "lib", release=True)
            with self.assertRaises(ValueError):
                semantic_prelude.require_library(image / "lib")

    def test_release_refresh_matches_bootstrap_and_rejects_drift(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            vendor = root / "vendor/release"
            shutil.copytree(ROOT / "vendor/release", vendor)
            out = root / "generated"
            shutil.copytree(vendor, out)
            module = root / "src/Semantic/Pin.pr"
            module.parent.mkdir(parents=True)
            original = (ROOT / "src/Semantic/Pin.pr").read_text()
            module.write_text(original)
            closure = original.split("pub let library_pin =")[1].split('"')[1]
            (out / "pin").write_text(closure)
            (root / "scripts").mkdir()
            seed.sources("lib", root / "lib", release=True)
            with patch.object(seed, "ROOT", root):
                inputs.refresh_release(root, out)
                inputs.verify_release(out)
                metadata = root / "scripts/release_pins.py"
                self.assertEqual(metadata.read_bytes(), (ROOT / "scripts/release_pins.py").read_bytes())
                self.assertEqual(module.read_text(), original)
                (root / "lib/prelude.pr").write_text("changed")
                with self.assertRaisesRegex(ValueError, "library changed"):
                    inputs.refresh_release(root, out)
                with self.assertRaisesRegex(ValueError, "changed library"):
                    semantic_prelude.require_library(root / "lib", release=True)

    def test_library_identity_rejects_a_body_change(self):
        with TemporaryDirectory() as folder:
            lib = Path(folder) / "lib"
            seed.sources("lib", lib)
            semantic_prelude.require_library(lib)
            module = lib / "std/Data/List.pr"
            module.write_bytes(module.read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "changed library"):
                semantic_prelude.require_library(lib)

    def test_successor_stamp_is_independent(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "prism-version").write_text("1.0.0")
            (root / "compiler-version").write_text("1.1.0-rc.1")
            with patch.object(successor, "ROOT", root):
                out = root / "Stage0.pr"
                self.assertEqual(successor.stamp(out), "1.1.0-rc.1")
                self.assertNotIn("1.0.0", out.read_text())

    def test_partially_installed_predecessor(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            with self.assertRaisesRegex(ValueError, "missing predecessor"):
                successor.assemble(root, root / "unused")
            self.assertFalse((root / "unused").exists())

    def test_predecessor_after_version_bump(self):
        current = "0.45.0"
        for version in ("0.38.0", "0.39.0", "0.40.0", "0.41.0", "0.42.0", "0.43.0", "0.44.0", current):
            stamp = f"prism {version}\n".encode()
            self.assertEqual(successor.predecessor_version(stamp, current), version)
        for stamp in (b"prism 0.37.0\n", b"prism 0.46.0\n", b"prism 0.41.0-rc1\n",
                      b"prism 0.41.0", b"prism 0.41.0\nextra\n"):
            with self.assertRaisesRegex(ValueError, "unsupported predecessor"):
                successor.predecessor_version(stamp, current)

    def test_predecessor_layouts(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            tools = root / "bin"
            tools.mkdir()
            driver = tools / "prism"
            for magic in (b"\x7fELF", b"\xcf\xfa\xed\xfe"):
                driver.write_bytes(magic)
                self.assertEqual(successor.predecessor_driver(driver), (driver, True))
                self.assertEqual(successor.predecessor_driver(root), (driver, True))
            driver.write_text("#!/bin/sh\n")
            with self.assertRaisesRegex(ValueError, "native Prism"):
                successor.predecessor_driver(driver)
            with self.assertRaisesRegex(ValueError, "missing predecessor"):
                successor.predecessor_driver(root)
            for role in ("compiler", "frontend"):
                (tools / role).touch()
            self.assertEqual(successor.predecessor_driver(root), (driver, False))

    def test_rebuild_ignores_modes_and_mtimes_but_not_content(self):
        with TemporaryDirectory() as tmp:
            src = Path(tmp)
            (src / "runtime").mkdir()
            (src / "lib").mkdir()
            (src / "LICENSE").write_text("MIT")
            body = src / "lib/prelude.pr"
            body.write_text("let x = 1")
            inputs.archive(src, src / "a.gz")
            body.chmod(0o755)
            body.touch()
            inputs.archive(src, src / "b.gz")
            self.assertEqual((src / "a.gz").read_bytes(), (src / "b.gz").read_bytes())
            body.write_text("let x = 2")
            inputs.archive(src, src / "c.gz")
            self.assertNotEqual((src / "a.gz").read_bytes(), (src / "c.gz").read_bytes())

    def test_ambient_requires_both_identity_and_checked_declarations(self):
        with self.assertRaisesRegex(ValueError, "published ABI"):
            semantic_prelude.render(b"wrong", "")
        with patch.object(semantic_prelude, "ROWS", semantic_prelude.sha256(b"type f\tInt\n").hexdigest()):
            with self.assertRaisesRegex(ValueError, "declarations differ"):
                semantic_prelude.render(b"type f\tInt\n", "Empty.main\tUnit")
            text = semantic_prelude.render(b"type f\tInt\n", "Empty.main\tUnit\n<prelude>.f\tInt")
            self.assertIn("implicit_rows", text)

    def test_library_migration_compares_schemes_without_equating_bodies(self):
        source = ROOT / "src/Semantic/Prelude.pr"
        self.assertEqual(len(semantic_prelude.compatibility(source)), 885)
        published = (ROOT / "scripts/published.abi").read_text().splitlines()
        signatures = [row.split("\t", 1)[1] for row in published]
        header = "prism.checked-schemes/1\n"
        root = semantic_prelude.PUBLISHED_ROOT
        result = semantic_prelude.migration(source, header + "\n".join(signatures), root)
        self.assertEqual(result.count("\tsame-scheme\n"), 302)
        # Changing or dropping a signature requires a different root.
        signatures.pop()
        signatures[0] = signatures[0].split("\t")[0] + "\t" + "0" * 64
        abi = header + "\n".join(signatures)
        with self.assertRaisesRegex(ValueError, "published signature"):
            semantic_prelude.migration(source, abi, root)
        report = semantic_prelude.migration(source, abi, "a" * 64)
        self.assertEqual(report.count("\tchanged\n"), 1)
        self.assertEqual(report.count("\tremoved\n"), 1)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            semantic_prelude.migration(source, abi + "\n" + signatures[0], root)
        with TemporaryDirectory() as tmp:
            bad = Path(tmp) / "Prelude.pr"
            bad.write_text(source.read_text().replace("class Applicative", "class Wrong"))
            with self.assertRaisesRegex(ValueError, "published ABI"):
                semantic_prelude.compatibility(bad)

    def test_runtime_shim_is_exact_and_idempotent(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            seed.sources("runtime", root)
            unit = root / "prism_int.c"
            current = unit.read_bytes()
            self.assertEqual(current.count(b"long prism_int_to_float(long w)"), 1)
            self.assertIsNone(seed.adapt_runtime(root))
            self.assertEqual(unit.read_bytes(), current)

            old = b"/* predecessor without conversion */\n"
            unit.write_bytes(old)
            with patch.object(seed, "PRE_PROMOTION_INT", seed.sha256(old).hexdigest()):
                self.assertEqual(seed.adapt_runtime(root), seed.INT_FLOAT)
                self.assertIsNone(seed.adapt_runtime(root))
                self.assertEqual(unit.read_bytes(), old + (ROOT / "vendor/int_to_float.inc").read_bytes())

    def test_changed_library_cannot_use_an_unrelated_lock(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "library.index").write_text("prism.checked-library/2\t" + "0" * 64 + "\n")
            shutil.copyfile(ROOT / "prism.lock", root / "prism.lock")
            with self.assertRaisesRegex(ValueError, "library root differs"):
                inputs.stage_native(root, root / "project", root / "image")
            self.assertFalse((root / "project").exists())

    def test_no_implicit_reference(self):
        report = dependencies.audit(ROOT)
        self.assertFalse([h for h in report["findings"] if h["category"] == "installed-review"])
        self.assertIn("core-backend", report["recipes"]["optimizer-check"]["recipes"])
        self.assertNotIn("stage0", report["recipes"]["successor"]["recipes"])
        self.assertNotIn("cargo", report["recipes"]["successor"]["tools"])


if __name__ == "__main__":
    unittest.main()
