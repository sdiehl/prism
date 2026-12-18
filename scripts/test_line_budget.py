"""Regression checks for the Rust line budget gate."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import line_budget as budget


class LineBudget(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.file = self.root / "limits.tsv"

    def test_scope_and_overlapping_groups(self):
        sources = {
            "src/foo.rs": "// comment\n\n",
            "src/foo/bar.rs": "mod x;",
            "build.rs": "fn main() {}\n",
            "src/facade.rs": "pub use prism_compiler::*;",
            "src/wasm/mod.rs": "mod browser;",
            "crates/prism-cli/src/cli/mod.rs": "mod run;",
            "crates/prism-compiler/build.rs": "fn main() {}",
            "tests/compiler.rs": "mod tests;\n",
            "tests/fixtures/input.rs": "ignored",
            "src/generated.rs": "ignored",
            "src/bindings.rs": "// @generated\nignored",
            "crates/prism-core/src/lib.rs": "mod core;",
            f"{budget.LOWERING}/mod.rs": "mod lower;",
            f"{budget.LOWERING}/fixtures.rs": "ignored",
        }
        for name, data in sources.items():
            path = self.root / name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(data)
        (self.root / "src/local.rs").write_text("untracked")
        self.assertEqual(
            budget.counts(self.root, map(Path, sources)),
            {
                "prism": 3,
                "src/facade": 1,
                "src/wasm": 1,
                "crates/prism-compiler": 4,
                "crates/prism-cli": 1,
                "crates/prism-cli/src/cli": 1,
                "src/foo": 3,
                "tests": 1,
                "crates/prism-core": 2,
                budget.LOWERING: 1,
            },
        )

    def run_check(self, totals, ratchet=False):
        with redirect_stderr(StringIO()), redirect_stdout(StringIO()):
            return budget.check(self.file, totals, ratchet)

    def test_growth_and_unknown_modules_block_all_writes(self):
        initial = budget.render({"prism": 20, "src/foo": 5})
        self.file.write_text(initial)
        for totals in ({"prism": 10, "src/foo": 6}, {"prism": 10, "src/new": 1}):
            for ratchet in (False, True):
                self.assertEqual(self.run_check(totals, ratchet), 1)
                self.assertEqual(self.file.read_text(), initial)

    def test_ratchet_lowers_and_removes_obsolete_rows(self):
        self.file.write_text(budget.render({"prism": 10, "src/old": 2}))
        self.assertEqual(self.run_check({"prism": 8}, True), 0)
        self.assertEqual(self.file.read_text(), budget.render({"prism": 8}))
        self.assertEqual(self.run_check({"prism": 9}), 1)
        self.assertEqual(self.run_check({"prism": 8}), 0)


if __name__ == "__main__":
    unittest.main()
