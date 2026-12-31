"""Check the release decision without network access or publication rights."""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import promotion


class Promotion(unittest.TestCase):
    def setUp(self):
        self.repo = "sdiehl/prism"
        self.sha = "a" * 40
        repository = dict(full_name=self.repo, id=10)
        self.run = dict(id=12, head_sha=self.sha, repository=repository, head_repository=repository,
                        head_branch="main", event="workflow_dispatch", status="completed",
                        conclusion="success", path=".github/workflows/ci.yml")
        self.jobs = [
            dict(name=name, head_sha=self.sha, run_id=12, run_attempt=1, conclusion="success",
                 steps=[dict(name=promotion.PINNED_INPUTS, conclusion="success")])
            for name in promotion.required_jobs()
        ]
        self.artifacts = [
            dict(name=f"{kind}-{host}", digest="sha256:" + "b" * 64, expired=False,
                 workflow_run=dict(id=12, head_sha=self.sha, head_repository_id=10))
            for kind in ("qualified", "project-graph") for host in promotion.HOSTS
        ]

    def test_source_and_main_must_match(self):
        promotion.check_run(self.run, self.repo, self.sha, self.sha)
        for change in (dict(head_repository=dict(full_name="fork/prism")), dict(event="pull_request"),
                       dict(head_branch="release"), dict(head_sha="stale"), dict(conclusion="failure")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                promotion.check_run(dict(self.run, **change), self.repo, self.sha, self.sha)
        with self.assertRaisesRegex(ValueError, "main moved"):
            promotion.check_run(self.run, self.repo, self.sha, "new")

    def test_missing_job_or_reference_override(self):
        name = "platform (macos-15) / Release / graph"
        with self.assertRaisesRegex(ValueError, "Release / graph"):
            promotion.check_jobs(self.run, [j for j in self.jobs if j["name"] != name])
        for job in self.jobs:
            job["steps"] = []
        with self.assertRaisesRegex(ValueError, "pinned reference"):
            promotion.check_jobs(self.run, self.jobs)

    def test_retry_only_replaces_rerun_jobs(self):
        first = self.jobs[0]
        retry = dict(first, run_attempt=2)
        first["conclusion"] = "failure"
        schedule = dict(first, name="Legacy Prism / tests", conclusion="skipped")
        promotion.check_jobs(self.run, [retry, schedule, *self.jobs])
        with self.assertRaisesRegex(ValueError, "pin"):
            promotion.check_jobs(self.run, [*self.jobs, retry, dict(first, run_attempt=3)])

    def test_expired_missing_or_foreign_artifact(self):
        promotion.check_artifacts(self.run, self.artifacts)
        for change in (dict(expired=True), dict(digest=""), dict(workflow_run=dict(id=34))):
            with self.subTest(change=change), self.assertRaises(ValueError):
                promotion.check_artifacts(self.run, [*self.artifacts[:-1], dict(self.artifacts[-1], **change)])
        with self.assertRaisesRegex(ValueError, "project-graph-macos"):
            promotion.check_artifacts(self.run, self.artifacts[:-1])

    def test_multiple_pages_after_retries(self):
        retry = [dict(job, run_attempt=2) for job in self.jobs]
        jobs = [*retry, *self.jobs]
        jobs[0]["conclusion"] = "cancelled"

        def api(cmd):
            path = cmd[-1]
            if "workflows/ci.yml" in path:
                return json.dumps(dict(workflow_runs=[self.run]))
            if path.endswith("commits/main"):
                return json.dumps(dict(sha=self.sha))
            if "/jobs?" in path:
                page = jobs[100:] if "&page=2" in path else jobs[:100]
                return json.dumps(dict(total_count=len(jobs), jobs=page))
            self.assertIn("/artifacts?", path)
            return json.dumps(dict(total_count=len(self.artifacts), artifacts=self.artifacts))

        with patch.object(promotion.subprocess, "check_output", side_effect=api):
            jobs.reverse()
            with self.assertRaisesRegex(ValueError, "pin"):
                promotion.select(self.repo, self.sha)
            retry[0]["conclusion"] = "success"
            self.assertEqual(promotion.select(self.repo, self.sha), self.run["id"])
