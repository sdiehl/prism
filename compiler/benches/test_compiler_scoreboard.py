"""Exercise the compiler measurement harness without bootstrapping Prism."""
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import compiler_scoreboard as board


class ScoreboardTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name) / "test project"
        self.root.mkdir()

    def timing(self, name, cpu, instructions):
        text = f"real {cpu}\nuser {cpu}\nsys 0.00\n  300 maximum resident set size\n"
        if instructions is not None:
            text += f"  {instructions} instructions retired\n  {instructions // 2} cycles elapsed\n"
        (self.root / (name + ".time")).write_text(text)

    def test_child_accounting(self):
        self.timing("driver", 10, 100)
        self.timing("frontend.config.1", 1, 50)
        self.timing("frontend.machine.2", 2, 500)
        self.timing("cc.3", 4, 1000)
        row = board.metrics(self.root, "llvm-O2", 11)
        self.assertEqual(row["instructions"], 650)
        self.assertEqual(row["cycles"], 325)
        self.assertEqual(row["ipc"], 2)
        self.assertEqual(row["cpu"], 10)
        self.assertEqual(row["driver_cpu"], 3)
        self.assertEqual(row["frontend_cpu"], 3)
        self.assertEqual(row["cc_cpu"], 4)
        self.timing("frontend.machine.2", 2, None)
        incomplete = board.metrics(self.root, "llvm-O2", 11)
        for key in ("instructions", "cycles", "ipc"):
            self.assertIsNone(incomplete[key])

    def test_compare_identical_programs(self):
        first = dict(sha256="a", instructions=95, matches_host=True)
        second = dict(first, instructions=105)
        self.assertEqual(board.combine([first, second], first, {})["instruction_spread_pct"], 10)
        with self.assertRaisesRegex(ValueError, "different executables"):
            board.combine([first, second], dict(first, sha256="b"), {})

    def test_full_run(self):
        image = self.root / "image"
        output = self.root / "reports"
        for folder in ("src", "vendor", "image/bin", "image/lib/packages", "image/runtime"):
            (self.root / folder).mkdir(parents=True)
        for file in ("prism.pr", "prism.lock", "image/lib/packages/Stage0.pr", *board.SOURCES.values()):
            (self.root / file).touch()
        stats = """#!/bin/sh
set -eu
if test "${PRISM_ALLOC_STATS:-}" = 1; then
    echo 'prism: 1 cells allocated
prism: 64 cell bytes allocated
prism: 2 rc increments
prism: 3 rc decrements
prism: 0 cells leaked' >&2
fi
"""
        compiler = image / "bin/compiler"
        worker = image / "bin/frontend"
        cc = self.root / "cc"
        cc.write_text("#!/bin/sh\necho toolchain\n")
        worker.write_text(stats + 'echo "$1"\n')
        compiler.write_text(stats + """
test -f src/Stage0.pr
"$PRISM_FRONTEND" config >/dev/null
if test "$1" = dump; then
    "$PRISM_FRONTEND" lowered
    exit
fi
mode=lowered
if test "$3" = llvm; then mode=machine; fi
"$PRISM_FRONTEND" "$mode" >/dev/null
"$PRISM_CC" --version >/dev/null
cp "$PRISM_HOME/bin/$9" "$9"
""")
        for exe in (compiler, worker, cc):
            exe.chmod(0o755)
        argv = ["scoreboard", str(image), str(output), "--runs", "1", "--both"]
        with patch.object(board, "ROOT", self.root), patch.object(sys, "argv", argv), \
                patch.dict(os.environ, PRISM_CC=str(cc)), redirect_stdout(StringIO()):
            board.main()
        data = json.loads((output / "scoreboard.json").read_text())
        self.assertEqual(set(data["units"]), set(board.SOURCES))
        for routes in data["units"].values():
            self.assertEqual(set(routes), set(board.ROUTES))
            for row in routes.values():
                self.assertTrue(row["fixed_point"])
                self.assertEqual(row["counts"]["total"]["cells"], 3)
        probe = output / "results/native-scan/compiler/lowered/result.json"
        probe.write_text(json.dumps({"sha256": "different"}))
        with self.assertRaisesRegex(ValueError, "different lowered IR"):
            board.report(output, {}, ["compiler"], 1)


if __name__ == "__main__":
    unittest.main()
