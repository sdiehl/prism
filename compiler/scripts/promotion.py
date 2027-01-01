"""Select one complete, same-repository qualification for the current main commit."""
import json
import os
import re
import subprocess


HOSTS = ("ubuntu-24.04", "ubuntu-24.04-arm", "macos-15")
GENERAL_CORPUS = "Exercise the complete execution corpus with general lowering"
PINNED_INPUTS = "Reproduce offline inputs from the pinned source distribution"


def required_jobs(release=False):
    if release:
        yield from ("Legacy Prism / tests", "Legacy Prism / duplicates", "Current release qualification")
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


def check_run(run, repo, sha, main, release=None):
    if sha != main:
        raise ValueError("main moved since qualification")
    if (run["event"] != "workflow_dispatch" or run["head_branch"] not in ("main", release)
            or not run["head_branch"] or run["head_sha"] != sha or run["path"] != ".github/workflows/ci.yml"
            or run["repository"]["full_name"] != repo or run["head_repository"]["full_name"] != repo
            or run["status"] != "completed" or run["conclusion"] != "success"):
        raise ValueError(f"dispatch full CI for {sha} and wait for success")


def check_jobs(run, jobs):
    # A retry may only have rerun failed jobs and their dependants.
    latest = {}
    for job in sorted(jobs, key=lambda j: j["run_attempt"]):
        if job["run_id"] != run["id"] or job["head_sha"] != run["head_sha"]:
            raise ValueError("job from another run or commit")
        prior = latest.get(job["name"])
        if prior and prior["run_attempt"] == job["run_attempt"]:
            raise ValueError(f"ambiguous job: {job['name']}")
        latest[job["name"]] = job
    release = run["head_branch"] != "main"
    missing = [name for name in required_jobs(release) if latest.get(name, {}).get("conclusion") != "success"]
    if missing:
        raise ValueError("missing or unsuccessful CI jobs: " + ", ".join(missing))
    if release:
        # These checks share jobs with steps also run by shorter dispatches.
        for host in HOSTS:
            job = latest[f"platform ({host}) / Legacy routes on {host}"]
            steps = ["Reproduce native objects and executables"]
            if host == "ubuntu-24.04":
                steps.append("Qualify optimization, ownership and both code generators")
            for step in steps:
                if not any(s["name"] == step and s["conclusion"] == "success" for s in job["steps"]):
                    raise ValueError(f"missing full qualification on {host}: {step}")
    # An override of prism_ref skips this step and cannot qualify a release.
    corpus = latest["platform (ubuntu-24.04) / Legacy corpus on ubuntu-24.04"]
    if not any(s["name"] == PINNED_INPUTS and s["conclusion"] == "success" for s in corpus["steps"]):
        raise ValueError("missing comparison with the pinned reference")
    general = latest["platform (ubuntu-24.04) / corpus on ubuntu-24.04"]
    if not any(s["name"] == GENERAL_CORPUS and s["conclusion"] == "success" for s in general["steps"]):
        raise ValueError("missing full general corpus")


def check_artifacts(run, artifacts):
    needed = {f"{kind}-{host}" for host in HOSTS for kind in ("qualified", "project-graph")}
    expected = needed.copy()
    for item in artifacts:
        name = item["name"]
        if name not in expected:
            continue
        if name not in needed:
            raise ValueError(f"duplicate artifact: {name}")
        origin = item["workflow_run"]
        if (origin["id"] != run["id"] or origin["head_sha"] != run["head_sha"]
                or origin["head_repository_id"] != run["repository"]["id"]
                or item["expired"] or not re.fullmatch(r"sha256:[0-9a-f]{64}", item["digest"] or "")):
            raise ValueError(f"invalid or expired artifact: {name}")
        needed.remove(name)
    if needed:
        raise ValueError("missing artifacts: " + ", ".join(sorted(needed)))


def select(repo, sha, version=None):
    def api(path):
        return json.loads(subprocess.check_output(["gh", "api", f"repos/{repo}/{path}"]))

    release = None
    if version is not None:
        if not re.fullmatch(r"[0-9]+[.][0-9]+[.][0-9]+", version):
            raise ValueError("invalid release version")
        release = "v" + version
    # Never fall back to an older green run after a failed qualification.
    runs = api(f"actions/workflows/ci.yml/runs?head_sha={sha}&event=workflow_dispatch&per_page=100")
    run = next((r for r in runs["workflow_runs"]
                if r["head_branch"] in ("main", release)), None)
    if not run:
        raise ValueError(f"dispatch full CI for {sha} first")
    check_run(run, repo, sha, api("commits/main")["sha"], release)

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
    if api("commits/main")["sha"] != sha:
        raise ValueError("main moved during qualification")
    return run["id"]


if __name__ == "__main__":
    print(select(os.environ["GITHUB_REPOSITORY"], os.environ["GITHUB_SHA"], os.environ["VERSION"]))
