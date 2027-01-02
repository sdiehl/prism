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
                 steps=[dict(name=step, conclusion="success")
                        for step in (promotion.PINNED_INPUTS, promotion.GENERAL_CORPUS,
                                     "Reproduce native objects and executables",
                                     "Qualify optimization, ownership and both code generators")])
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

    def test_full_general_corpus_required(self):
        for branch, jobs in (("main", self.jobs), ("v0.44.0", self.jobs)):
            corpus = next(j for j in jobs if " / corpus on " in j["name"])
            for result in ("failure", "skipped", None):
                corpus["steps"] = [dict(name=promotion.PINNED_INPUTS, conclusion="success")]
                if result:
                    corpus["steps"].append(dict(name=promotion.GENERAL_CORPUS, conclusion=result))
                with self.subTest(branch=branch, result=result), self.assertRaisesRegex(ValueError, "general corpus"):
                    promotion.check_jobs(dict(self.run, head_branch=branch), jobs)

    def test_retry_only_replaces_rerun_jobs(self):
        first = self.jobs[0]
        retry = dict(first, run_attempt=2)
        first["conclusion"] = "failure"
        promotion.check_jobs(self.run, [retry, *self.jobs])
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

    def test_only_the_matching_release_branch_can_qualify(self):
        run = dict(self.run, head_branch="v0.44.0")
        promotion.check_run(run, self.repo, self.sha, self.sha, "v0.44.0")
        with self.assertRaises(ValueError):
            promotion.check_run(run, self.repo, self.sha, self.sha, "v0.45.0")
        promotion.check_jobs(run, self.jobs)

    def test_failed_legacy_checks_are_advisory(self):
        prefix = "platform (ubuntu-24.04) / "
        names = ["Legacy Prism / tests", "Legacy Prism / duplicates",
                 prefix + "Build legacy reference", prefix + "Independent v39 bootstrap on ubuntu-24.04",
                 prefix + "Legacy routes on ubuntu-24.04"]
        advisory = [dict(self.jobs[0], name=name, conclusion="failure") for name in names]
        promotion.check_jobs(self.run, self.jobs + advisory)

    def test_main_and_release_require_all_nightly_evidence(self):
        for branch in ("main", "v0.44.0"):
            run = dict(self.run, head_branch=branch)
            for job in self.jobs:
                name = job["name"]
                if name == "Current release qualification" or name.endswith("Lean Core oracle"):
                    rest = [j for j in self.jobs if j is not job]
                    for extra in ([], [dict(job, conclusion="skipped")]):
                        with self.subTest(branch=branch, name=name), self.assertRaises(ValueError):
                            promotion.check_jobs(run, rest + extra)
                if "Native qualification" in name:
                    for step in job["steps"]:
                        if step["name"].startswith("Reproduce native") or (
                            step["name"].startswith("Qualify optimization") and name.endswith("ubuntu-24.04")
                        ):
                            step["conclusion"] = "skipped"
                            with self.subTest(branch=branch, name=name), self.assertRaisesRegex(ValueError, "full qualification"):
                                promotion.check_jobs(run, self.jobs)
                            step["conclusion"] = "success"

    def test_no_mixed_or_ambiguous_evidence(self):
        for change in (dict(run_id=13), dict(head_sha="changed"), {}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                promotion.check_jobs(self.run, self.jobs + [dict(self.jobs[0], **change)])
        with self.assertRaisesRegex(ValueError, "duplicate artifact"):
            promotion.check_artifacts(self.run, self.artifacts + self.artifacts[:1])

    def test_release_dispatch_after_landing(self):
        run = dict(self.run, head_branch="v0.44.0")
        runs = [dict(run, head_branch="unrelated"), run, self.run]
        jobs = self.jobs
        main = [self.sha, self.sha]

        def api(cmd):
            path = cmd[-1]
            if "workflows/ci.yml" in path:
                return json.dumps(dict(workflow_runs=runs))
            if path.endswith("commits/main"):
                return json.dumps(dict(sha=main.pop(0)))
            if "/jobs?" in path:
                return json.dumps(dict(jobs=jobs, total_count=len(jobs)))
            self.assertIn("/artifacts?", path)
            return json.dumps(dict(artifacts=self.artifacts, total_count=len(self.artifacts)))

        with patch.object(promotion.subprocess, "check_output", side_effect=api):
            self.assertEqual(promotion.select(self.repo, self.sha, "0.44.0"), 12)
            main.extend([self.sha, "moved"])
            with self.assertRaisesRegex(ValueError, "main moved"):
                promotion.select(self.repo, self.sha, "0.44.0")
            run["conclusion"] = "failure"
            main.append(self.sha)
            with self.assertRaisesRegex(ValueError, "dispatch full CI"):
                promotion.select(self.repo, self.sha, "0.44.0")

    def test_every_host_needs_a_successful_predecessor_build(self):
        for host in promotion.HOSTS:
            name = f"platform ({host}) / Build the split compiler"
            rest = [j for j in self.jobs if j["name"] != name]
            for extra in ([], [dict(self.jobs[0], name=name, conclusion="failure")]):
                with self.subTest(host=host, extra=extra), self.assertRaisesRegex(ValueError, "split compiler"):
                    promotion.check_jobs(self.run, rest + extra)
