"""Choose a full dispatch or a failed-job retry for each open release head."""
from datetime import datetime, timedelta, timezone
import json
import os
import re
import subprocess


def plan(repo, branch, sha, runs, now):
    if not re.fullmatch(r"v[0-9]+[.][0-9]+[.][0-9]+", branch) or not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise ValueError("expected release branch and full commit")
    for run in runs:
        if (run["event"] != "workflow_dispatch" or run["path"] != ".github/workflows/ci.yml"
                or run["head_branch"] != branch or run["head_sha"] != sha
                or run["head_repository"]["full_name"] != repo
                or run["repository"]["full_name"] != repo
                or run["display_title"] != f"Release qualification {sha}"):
            continue
        if run["status"] != "completed":
            return None
        # Keep the run's commit, workflow, pinned inputs and producer artifacts.
        # One retry leaves ample time before the seven-day image retention limit.
        created = datetime.fromisoformat(run["created_at"].replace("Z", "+00:00"))
        if (run["conclusion"] == "failure" and run["run_attempt"] == 1
                and timedelta() <= now - created < timedelta(days=2)):
            return ["run", "rerun", str(run["id"]), "--failed"]
        break
    return ["workflow", "run", "ci.yml", "--ref", branch, "-f", f"release_head={sha}"]


def schedule(repo, branch, sha):
    path = (f"repos/{repo}/actions/workflows/ci.yml/runs?event=workflow_dispatch"
            f"&head_sha={sha}&branch={branch}&per_page=100")
    runs = json.loads(subprocess.check_output(["gh", "api", path]))["workflow_runs"]
    command = plan(repo, branch, sha, runs, datetime.now(timezone.utc))
    if command:
        subprocess.run(["gh", *command, "--repo", repo], check=True)
    print(branch, sha, " ".join(command) if command else "already running")


if __name__ == "__main__":
    import sys
    schedule(os.environ["GITHUB_REPOSITORY"], *sys.argv[1:])
