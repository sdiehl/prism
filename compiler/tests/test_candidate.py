"""A verdict belongs to one commit and one set of inputs, never to the working tree."""
from contextlib import redirect_stderr, redirect_stdout
import fcntl
import io
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from candidate import BUSY, FAILED, Check, accepted, evaluate, execute

IDENTITY = ("-c", "user.name=t", "-c", "user.email=t@t", "-c", "core.hooksPath=/dev/null",
            "-c", "commit.gpgsign=false")
PASS = (Check("holds", ("grep", "-q", "committed", "file")),)


class Evaluation(unittest.TestCase):
    def setUp(self):
        self.folder = TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)
        root = Path(self.folder.name)
        self.repo, self.state = root / "prism-in-prism", root / "state"
        self.compiler = root / "compiler"
        self.compiler.write_text("#!/bin/sh\necho one\n")
        self.compiler.chmod(0o755)
        self.repo.mkdir()
        self.git("init", "-q")
        self.first = self.commit("committed")

    def git(self, *args, repo=None):
        done = subprocess.run(["git", "-C", repo or self.repo, *IDENTITY, *args],
                              capture_output=True, text=True, check=True)
        return done.stdout.strip()

    def commit(self, text, repo=None):
        ((repo or self.repo) / "file").write_text(text + "\n")
        self.git("add", "file", repo=repo)
        self.git("commit", "-q", "-m", text, repo=repo)
        return self.git("rev-parse", "HEAD", repo=repo)

    def run_checks(self, checks, commit="HEAD", **options):
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            return evaluate(self.repo, self.state, self.compiler, checks, "quick", commit,
                            **options)

    def receipt(self, commit):
        return json.loads((self.state / "receipts" / f"{commit}.quick.json").read_text())

    def test_failed_dependency_blocks_only_its_dependents(self):
        checks = (Check("build", ("false",)), Check("test", ("true",), ("build",)),
                  Check("lint", ("true",)))
        self.assertEqual(self.run_checks(checks), FAILED)
        receipt = self.receipt(self.first)
        self.assertEqual([c["status"] for c in receipt["checks"]], ["fail", "skip", "pass"])
        self.assertEqual(receipt["checks"][1]["blocked_by"], ["build"])
        self.assertIsNone(accepted(self.state, "quick"))

    def test_accepted_commit_only_moves_forward(self):
        self.assertEqual(self.run_checks(PASS), 0)
        second = self.commit("committed again")
        self.assertEqual(self.run_checks(PASS), 0)
        self.assertEqual(self.run_checks(PASS, self.first, force=True), 0)
        self.assertEqual(accepted(self.state, "quick"), second)
        self.assertEqual(self.receipt(self.first)["accepted"], {"before": second, "after": second})

    def test_uncommitted_edits_are_ignored_unless_requested(self):
        (self.repo / "file").write_text("edited\n")
        self.assertEqual(self.run_checks(PASS), 0)
        self.assertEqual(self.run_checks(PASS, worktree=True), FAILED)
        self.assertEqual(accepted(self.state, "quick"), self.first)

    def test_reference_is_read_as_committed_and_keeps_its_cache(self):
        reference = self.repo.parent / "prism"
        reference.mkdir()
        self.git("init", "-q", repo=reference)
        head = self.commit("committed", repo=reference)
        (reference / "file").write_text("edited\n")
        build = Check("build", ("sh", "-c", "grep -q committed ../prism/file"
                                " && touch ../prism/target/built"))
        self.assertEqual(self.run_checks((build,)), 0)
        self.assertEqual(self.receipt(self.first)["inputs"]["reference"], head)
        self.assertFalse((reference / "target").exists())
        cached = Check("cached", ("test", "-f", "../prism/target/built"))
        self.assertEqual(self.run_checks((cached,)), 0)

    def test_passing_worktree_is_not_accepted(self):
        (self.repo / "new").write_text("untracked\n")
        self.assertEqual(self.run_checks((Check("sees", ("test", "-f", "new")),), worktree=True), 0)
        self.assertIsNone(accepted(self.state, "quick"))

    def test_receipt_is_reused_until_an_input_changes(self):
        count = Path(self.folder.name) / "count"
        checks = (Check("count", ("sh", "-c", f"echo run >> {count}")),)
        self.run_checks(checks)
        self.run_checks(checks)
        self.assertEqual(count.read_text().count("run"), 1)
        self.compiler.write_text("#!/bin/sh\necho two\n")
        self.run_checks(checks)
        self.assertEqual(count.read_text().count("run"), 2)

    def test_deadline_stops_the_whole_process_group(self):
        marker = Path(self.folder.name) / "survived"
        checks = (Check("hang", ("sh", "-c", f"(sleep 2; touch {marker}) & sleep 30")),)
        self.assertEqual(self.run_checks(checks, deadline=0.3), FAILED)
        self.assertEqual(self.receipt(self.first)["checks"][0]["timeout"], 0.3)
        subprocess.run(["sleep", "2.5"])
        self.assertFalse(marker.exists())

    def test_sampled_group_limit_is_charged(self):
        root = Path(self.folder.name)
        check = Check("budget", ("sh", "-c", "sleep 30"))
        result = execute(check, root, {"PATH": "/bin:/usr/bin"}, root / "log", 10, memory_limit=1)
        self.assertEqual(result["status"], "fail")
        self.assertEqual(result["limit"], "memory")
        self.assertGreater(result["group_peak"], 1)

    def test_second_evaluation_is_refused_while_one_runs(self):
        self.state.mkdir()
        with open(self.state / "lock", "a+") as held:
            fcntl.flock(held, fcntl.LOCK_EX)
            self.assertEqual(self.run_checks(PASS), BUSY)
        self.assertEqual(self.run_checks(PASS), 0)


if __name__ == "__main__":
    unittest.main()
