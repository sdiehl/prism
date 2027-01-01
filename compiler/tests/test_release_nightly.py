"""Exercise release scheduling without dispatching a workflow."""
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import release_nightly as nightly


class Nightly(unittest.TestCase):
    repo = "sdiehl/prism"
    branch = "v0.44.0"
    sha = "a" * 40
    now = datetime(2027, 1, 3, tzinfo=timezone.utc)

    def setUp(self):
        repo = dict(full_name=self.repo)
        self.run = dict(id=81, event="workflow_dispatch", path=".github/workflows/ci.yml",
                        head_branch=self.branch, head_sha=self.sha, repository=repo, head_repository=repo,
                        display_title="Release qualification " + self.sha, status="completed",
                        conclusion="failure", run_attempt=1, created_at="2027-01-02T00:00:00Z")

    def plan(self, **changes):
        return nightly.plan(self.repo, self.branch, self.sha, [dict(self.run, **changes)], self.now)

    def test_one_retry_for_the_same_full_run(self):
        self.assertEqual(self.plan(), ["run", "rerun", "81", "--failed"])
        for status in ("queued", "in_progress", "waiting"):
            self.assertIsNone(self.plan(status=status))

    def test_changed_or_ineligible_run_needs_fresh_dispatch(self):
        expected = ["workflow", "run", "ci.yml", "--ref", self.branch, "-f", "release_head=" + self.sha]
        for changes in (dict(head_sha="b" * 40), dict(head_branch="main"), dict(event="pull_request"),
                        dict(path="other"), dict(head_repository=dict(full_name="fork/prism")),
                        dict(display_title="CI"), dict(run_attempt=2), dict(conclusion="cancelled"),
                        dict(conclusion="success"), dict(created_at="2027-01-01T00:00:00Z")):
            with self.subTest(changes=changes):
                self.assertEqual(self.plan(**changes), expected)

    def test_no_duplicate_dispatch(self):
        data = dict(workflow_runs=[dict(self.run, status="in_progress")])
        with patch.object(nightly.subprocess, "check_output", return_value=json.dumps(data)), \
                patch.object(nightly.subprocess, "run") as dispatch:
            nightly.schedule(self.repo, self.branch, self.sha)
            dispatch.assert_not_called()

    def test_only_request_failed_jobs_from_the_existing_run(self):
        data = dict(workflow_runs=[self.run])
        with patch.object(nightly.subprocess, "check_output", return_value=json.dumps(data)), \
                patch.object(nightly.subprocess, "run") as dispatch, \
                patch.object(nightly, "datetime", wraps=datetime) as clock:
            clock.now.return_value = self.now
            nightly.schedule(self.repo, self.branch, self.sha)
            dispatch.assert_called_once_with(["gh", "run", "rerun", "81", "--failed", "--repo", self.repo],
                                             check=True)
