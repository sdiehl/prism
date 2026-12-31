"""Select one complete, same-repository qualification for the current main commit."""
import json
import os
import re
import subprocess


HOSTS = ("ubuntu-24.04", "ubuntu-24.04-arm", "macos-15")
PINNED_INPUTS = "Reproduce offline inputs from the pinned source distribution"


def required_jobs():
    # The scheduled-only legacy suite is deliberately absent from a dispatch.
    yield from ("pin", "Stable Prism / quality", "prismup builds (static musl)", "Platform qualification")
    for host in HOSTS:
        prefix = f"platform ({host}) / "
        for name in (
            "Build the split compiler", "Independent library reproduction",
            "Offline edits and clean rebuilds", "Release link and stripped fixed point",
            "Build legacy reference", f"Compiler regressions on {host}",
            f"Independent v39 bootstrap on {host}", f"routes on {host}",
            f"Legacy routes on {host}",
        ):
            yield prefix + name
        for suite in ("cli", "incremental", "relocation"):
            yield prefix + "Split / " + suite
        for level in range(3):
            yield prefix + f"Fixed point / O{level}"
        for suite in ("relocation", "incremental", "graph", "archive"):
            yield prefix + "Release / " + suite
        if host == "ubuntu-24.04":
            yield prefix + "Lean Core oracle"
            for backend in ("llvm", "native"):
                yield prefix + "Runtime checks on " + backend
            for shard in range(1, 7):
                yield prefix + f"Self-hosted tests / {shard}"
            for suite in ("frontend", "differential", "corpus"):
                yield prefix + f"{suite} on {host}"
                yield prefix + f"Legacy {suite} on {host}"
            yield prefix + f"Legacy cli on {host}"


def check_run(run, repo, sha, main):
    if sha != main:
        raise ValueError("main moved since qualification")
    if (run["event"] != "workflow_dispatch" or run["head_branch"] != "main"
            or run["head_sha"] != sha or run["path"] != ".github/workflows/ci.yml"
            or run["repository"]["full_name"] != repo or run["head_repository"]["full_name"] != repo
            or run["status"] != "completed" or run["conclusion"] != "success"):
        raise ValueError(f"dispatch CI on main for {sha} and wait for success")


def check_jobs(run, jobs):
    # A retry may only have rerun failed jobs and their dependants.
    latest = {}
    for job in sorted(jobs, key=lambda j: j["run_attempt"]):
        if job["run_id"] != run["id"] or job["head_sha"] != run["head_sha"]:
            raise ValueError("job from another run or commit")
        latest[job["name"]] = job
    missing = [name for name in required_jobs() if latest.get(name, {}).get("conclusion") != "success"]
    if missing:
        raise ValueError("missing or unsuccessful CI jobs: " + ", ".join(missing))
    # An override of prism_ref skips this step and cannot qualify a release.
    corpus = latest["platform (ubuntu-24.04) / Legacy corpus on ubuntu-24.04"]
    if not any(s["name"] == PINNED_INPUTS and s["conclusion"] == "success" for s in corpus["steps"]):
        raise ValueError("missing comparison with the pinned reference")


def check_artifacts(run, artifacts):
    needed = {f"{kind}-{host}" for host in HOSTS for kind in ("qualified", "project-graph")}
    for item in artifacts:
        name = item["name"]
        if name not in needed:
            continue
        origin = item["workflow_run"]
        if (origin["id"] != run["id"] or origin["head_sha"] != run["head_sha"]
                or origin["head_repository_id"] != run["repository"]["id"]
                or item["expired"] or not re.fullmatch(r"sha256:[0-9a-f]{64}", item["digest"] or "")):
            raise ValueError(f"invalid or expired artifact: {name}")
        needed.remove(name)
    if needed:
        raise ValueError("missing artifacts: " + ", ".join(sorted(needed)))


def select(repo, sha):
    def api(path):
        return json.loads(subprocess.check_output(["gh", "api", f"repos/{repo}/{path}"]))

    runs = api(f"actions/workflows/ci.yml/runs?head_sha={sha}&branch=main&event=workflow_dispatch&per_page=1")
    if not runs["workflow_runs"]:
        raise ValueError(f"dispatch CI on main for {sha} first")
    run = runs["workflow_runs"][0]
    check_run(run, repo, sha, api("commits/main")["sha"])

    def pages(key, query=""):
        page = 1
        while True:
            path = f"actions/runs/{run['id']}/{key}?per_page=100&page={page}{query}"
            result = api(path)
            yield from result[key]
            if page * 100 >= result["total_count"]:
                break
            page += 1

    check_jobs(run, pages("jobs", "&filter=all"))
    check_artifacts(run, pages("artifacts"))
    return run["id"]


if __name__ == "__main__":
    print(select(os.environ["GITHUB_REPOSITORY"], os.environ["GITHUB_SHA"]))
