"""The structural inventory and the observation gate have different contracts."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from llvm_audit import compare, module
from native_matrix import (REFERENCE_ERRATA, routes_for, case, ir_directory, checked_pair, digest, classify,
                           files, prepare)


class Comparison(unittest.TestCase):
    source = """define i64 @f(i64 %x, i64 %y) {
entry:
  %r = sub i64 %x, %y
  ret i64 %r
}
"""

    def test_renaming_still_differs_raw(self):
        right = self.source.replace("%r", "%result").replace("entry:", "start:")
        self.assertEqual(compare(self.source, right)[0]["differences"], ["raw"])

    def test_helper_calls_in_unshared_definitions_count_once(self):
        right = self.source + """declare void @prism_rc_dec(i64)
define void @helper(i64 %x) {
  call void @prism_rc_dec(i64 %x)
  ret void
}
"""
        left = 'target triple = "aarch64-unknown-linux-gnu"\n' + self.source
        diff, _, _ = compare(left, right)
        self.assertEqual(diff["helper_delta"], {"prism_rc_dec": 1})
        self.assertEqual(diff["changed"], [])
        self.assertNotEqual(diff["inputs"]["rust"]["headers"], diff["inputs"]["prism"]["headers"])
        self.assertEqual(compare(right, left)[0]["helper_delta"], {"prism_rc_dec": -1})

    def test_argument_order(self):
        right = self.source.replace("sub i64 %x, %y", "sub i64 %y, %x")
        self.assertEqual(compare(self.source, right)[0]["changed"], ["f"])

    def test_incomplete(self):
        with self.assertRaises(ValueError):
            module(self.source[:-2])
        with self.assertRaises(ValueError):
            module(self.source * 2)

    def test_rejects_stale_or_failed_llvm(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            row = {"observations": {"rust-1": {"status": 0}, "prism-1": {"status": 0}},
                   "failures": [], "llvm": {}}
            for side in ("rust", "prism"):
                path = root / f"case.{side}.ll"
                path.write_text(self.source)
                row["llvm"][side] = digest(path.read_bytes())
            receipt = root / "case.json"
            receipt.write_text(json.dumps(row))
            self.assertEqual(checked_pair(root, "case"), row)
            path.write_text(self.source + "; stale")
            with self.assertRaisesRegex(ValueError, "stale"):
                checked_pair(root, "case")
            row["failures"] = ["prism-1"]
            receipt.write_text(json.dumps(row))
            with self.assertRaisesRegex(ValueError, "failed"):
                checked_pair(root, "case")

    def test_separate_llvm_digests_by_level(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "test.pr"
            source.write_text("fn main() = ()")
            levels = (1, 0, 2)
            args = SimpleNamespace(output=root, routes=("rust", "prism"),
                                   levels=levels, ir_levels=levels)

            def emit(args, path, level, route, imports):
                directory = ir_directory(args.output, level)
                directory.mkdir(exist_ok=True)
                (directory / f"{path.stem}.{route}.ll").write_text(f"{route}-{level}")
                return {"status": 0}

            with patch("native_matrix.trial", emit):
                self.assertEqual(case(args, source), 0)
            for level in levels:
                row = checked_pair(ir_directory(root, level), "test")
                self.assertEqual(row["llvm"]["rust"], digest(f"rust-{level}".encode()))

    def test_filesystem(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "fs.pr"
            source.write_text('fn main() = println(file_exists("/tmp/prism_fs_case.txt"))\n')
            prepare(source, root)
            self.assertEqual((root / "Input.pr").read_text(),
                             'fn main() = println(file_exists("prism_fs_case.txt"))\n')
            source.write_text('fn main() = println(file_exists("/tmp/other"))\n')
            with self.assertRaisesRegex(ValueError, "fixture paths"):
                prepare(source, root)
            before = files(root)
            (root / "result").write_bytes(b"\0\xff")
            self.assertNotEqual(before, files(root))

    def test_refusal_is_never_an_agreement(self):
        ok = {"status": 0}
        for result in ({"blocked": "E7405"}, {"blocked": "timeout"}, {"status": 1}):
            self.assertEqual(classify({"rust-1": ok, "cells-1": result}), ["cells-1"])
        refused = {"blocked": "E7405"}
        self.assertEqual(classify({"rust-1": refused, "cells-1": refused}), ["rust-1", "cells-1"])
        self.assertEqual(classify({"rust-1": ok, "cells-1": ok}), [])


class Qualification(unittest.TestCase):
    def test_wrong_route_is_not_the_oracle(self):
        ok = {"status": 0, "stdout": "31"}
        wrong = {"status": 0, "stdout": "30"}
        self.assertEqual(classify({"rust-1": wrong, "interp-0": ok, "general-2": ok}), ["rust-1"])

    def test_reference_errata_pin_both_sides(self):
        def observed(data):
            return dict(events=None, status=0, stdout=data.hex(), stderr="", files={})
        for source, errata in REFERENCE_ERRATA.items():
            right, wrong = observed(errata["expected"]), observed(errata["reference"])
            self.assertEqual(routes_for(("rust", "prism"), source), ("rust", "prism", "interp"))
            self.assertEqual(routes_for(("rust", "interp"), source), ("rust", "interp"))
            self.assertEqual(routes_for(("rust", "prism"), "edited"), ("rust", "prism"))
            row = {"rust-1": wrong, "cells-0": wrong, "prism-1": right, "scan-2": right}
            interp = observed(errata["interp"])
            other = wrong if interp == right else right
            self.assertEqual(classify({**row, "interp-1": other}, source), ["interp-1"])
            self.assertEqual(classify({**row, "interp-1": interp}, source), [])
            self.assertEqual(classify({**row, "prism-1": dict(right, stderr="ff")}, source), ["prism-1"])
            self.assertEqual(classify(row, source), [])
            self.assertEqual(classify(row), ["prism-1", "scan-2"])
            self.assertEqual(classify(row, "edited"), ["prism-1", "scan-2"])
            self.assertEqual(classify({**row, "prism-1": wrong}, source), ["prism-1"])
            self.assertEqual(classify({**row, "rust-1": right}, source), ["rust-1"])
            self.assertEqual(classify({**row, "scan-2": {"kind": "timeout"}}, source), ["scan-2"])

    def test_refusal_must_keep_the_same_callback_and_rows(self):
        from qualification import difference
        def refusal(row, name="rewrite"):
            return {"kind": "refusal", "code": "E7405",
                    "diagnostic": f"Error[E7405]: {name} expected {row}"}
        accepted = {"status": 0}
        original = difference(accepted, refusal("{IO}"))
        self.assertNotEqual(original, difference(accepted, refusal("{IO, e}")))
        self.assertNotEqual(original, difference(accepted, refusal("{IO}", "unrelated")))
        self.assertEqual(difference(accepted, {"kind": "timeout"}), "blocked")

    def test_wrong_runtime_error_and_wrong_byte_are_distinct(self):
        from qualification import difference
        ok = {"status": 0, "stdout": "6100"}
        crash = {"status": 1, "stderr": "61"}
        self.assertNotEqual(difference(ok, crash), difference(ok, dict(crash, stderr="62")))
        self.assertEqual(difference(ok, dict(ok, stdout="61ff"))[2:], [1, "00", "ff"])

    def test_module_order_and_lossless_segments(self):
        from qualification import graph, segments
        src = 'import A\nimport B\nfn main() = println("λ")\n'
        self.assertEqual(graph({"Main.pr": src})["Main.pr"]["imports"], ["A", "B"])
        for stage in ("modules", "declarations", "expressions", "tokens"):
            self.assertEqual("".join(segments(src, stage)), src)

    def test_interpreter_preserves_program_stderr(self):
        from native_matrix import observe
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            fixture = root / "Program.pr"
            fixture.write_text("fn main() = ()")
            compiler = root / "reference"
            compiler.write_text("""#!/bin/sh
echo warning >&2
if [ "$1" = run ]; then
    echo warning >&2
    printf '=> ()\\n=> ()\\n'
fi
""")
            compiler.chmod(0o755)
            result = observe(SimpleNamespace(reference=compiler), fixture, "interp-0")
            self.assertEqual(bytes.fromhex(result["stderr"]), b"warning\n")
            self.assertEqual(bytes.fromhex(result["stdout"]), b"=> ()\n")

    def test_unavailable_results_do_not_prove_agreement(self):
        from qualification import difference
        unavailable = {"kind": "timeout"}
        self.assertEqual(difference(unavailable, unavailable), "blocked")
        self.assertEqual(difference({"status": 0}, {"kind": "signal", "signal": 11})[1], "status")
