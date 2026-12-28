from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent / "differential"))
from retirement import digest
from workflows import Case, compatible, phases, valid


class WorkflowOracle(unittest.TestCase):
    def test_phase_bodies_are_diagnostic(self):
        reference = b"== llvm ==\nmodule A\n== run ==\n42\n"
        expected = phases(reference)
        self.assertEqual(expected, phases(reference.replace(b"module A", b"module B")))
        self.assertNotEqual(expected, phases(reference.replace(b"module A", b"")))
        self.assertNotEqual(expected, phases(reference.replace(b"42", b"43")))

    def test_report_errors_are_observable(self):
        error = b"== types ==\n[E1022] wrong type\n"
        self.assertNotEqual(phases(error), phases(error.replace(b"1022", b"9999")))

    def test_clean_must_preserve_source_tree(self):
        case = Case("nested", "clean src")
        changed = dict.fromkeys(("target", "target/sub", "target/sub/file"))
        observation = dict(status=0, changes=changed)
        self.assertTrue(valid(case, observation))
        changed["src/target/keep"] = None
        self.assertFalse(valid(case, observation))

    def test_secondary_file_edits_must_match(self):
        case = Case("multiple", "fmt src/Main.pr src/Other.pr")
        formatted = ("file", digest(b"fn main() = println(42)\n"))
        before = dict(status=0, stdout="", changes={"src/Main.pr": formatted, "src/Other.pr": formatted})
        after = dict(before, changes={**before["changes"], "src/Other.pr": None})
        self.assertTrue(compatible(case, before, before))
        self.assertFalse(compatible(case, before, after))

    def test_wrong_diagnostic_is_a_failure(self):
        case = Case("absent", "docs a.pr --check", fails=True)
        error = dict(status=1, stderr="missing", stderr_preview="E7401", stdout="", changes={})
        self.assertFalse(compatible(case, error, dict(error, stderr_preview="E9996")))

    def test_refusal_must_not_modify_input(self):
        case = Case("invalid", "fmt src/Main.pr", fails=True)
        record = dict(status=1, stderr="error", changes={"src/Main.pr": None})
        self.assertFalse(valid(case, record))
