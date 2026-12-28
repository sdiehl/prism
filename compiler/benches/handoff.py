"""Compare typed lowering against JSON replay with a matching Driver.pr executable."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic


def measure(path, env, *cmd):
    start = monotonic()
    with path.open("wb") as out, path.with_suffix(".log").open("wb") as log:
        with subprocess.Popen(cmd, env=env, stdout=out, stderr=log) as child:
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
    elapsed = monotonic() - start
    stderr = path.with_suffix(".log").read_text()
    if child.returncode or "prism: 0 cells leaked\n" not in stderr:
        raise RuntimeError(f"{cmd} failed: {stderr[-700:]}")
    with path.open("rb") as out:
        digest = hashlib.file_digest(out, "sha256").hexdigest()
    return dict(seconds=elapsed, cpu=usage.ru_utime + usage.ru_stime,
                rss_bytes=usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024),
                cells=int(re.search(r"prism: (\d+) cells allocated", stderr)[1]),
                allocated_bytes=int(re.search(r"prism: (\d+) cell bytes allocated", stderr)[1]),
                output_bytes=path.stat().st_size, sha256=digest)


def trial(prefix, source, work, driver, level, general):
    frontend = prefix / "bin/frontend"
    cli = prefix / "bin/prism"
    env = dict(os.environ, PRISM_HOME=str(prefix), PRISM_FRONTEND=str(frontend),
               PRISM_LIB=str(prefix / "lib"), PRISM_CHECK_LEAKS="1", PRISM_ALLOC_STATS="1")
    results = {}
    suffix = "-general" if general else ""
    for kind in ("native", "lowered", "machine"):
        results[kind] = measure(work / kind, env, frontend, kind + suffix, "--opt", level,
                                "--lib", prefix / "lib", source)
    if (work / "native").read_bytes().partition(b"\n")[2] != (work / "lowered").read_bytes():
        raise RuntimeError("lowered artifact changed")
    replay = work / "replay"
    replay.write_text('#!/bin/sh\nexec cat "$REPLY_FILE"\n')
    replay.chmod(0o755)
    frozen = dict(env, PRISM_FRONTEND=str(replay), REPLY_FILE=str(work / "lowered"))
    # A fake worker can replay a lowered reply, never a package manifest.
    stub = work / "Replay.pr"
    stub.write_text("fn main() = ()\n")
    results["replay_copy"] = measure(work / "copy", frozen, cli, "dump", "lowered", stub)
    if results["replay_copy"]["sha256"] != results["lowered"]["sha256"]:
        raise RuntimeError("transfer changed the document")
    # Direct emission bypasses the JSON reader. Exercise the independent
    # capture reader explicitly instead of sending JSON as if it were LLVM.
    results["replay_emit"] = measure(work / "ir", env, driver, "emit", work / "lowered")
    flags = ["--general"] if general else []
    results["full_emit"] = measure(work / "full", env, cli, "dump", "llvm", source, "-O", level, *flags)
    if len({results[k]["sha256"] for k in ("machine", "replay_emit", "full_emit")}) != 1:
        raise RuntimeError("LLVM mismatch")
    # Exclude the CLI and its pipe on both sides. These are sequential
    # processes, so add cumulative allocation and take the larger RSS.
    results["comparison"] = {}
    for metric in ("allocated_bytes", "cells", "cpu", "rss_bytes"):
        aggregate = max if metric == "rss_bytes" else sum
        replay = aggregate(results[k][metric] for k in ("lowered", "replay_emit"))
        direct = results["machine"][metric]
        results["comparison"][metric] = dict(replay=replay, direct=direct, saved=replay-direct)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("--driver", type=Path, default=Path("target/native/driver"))
    parser.add_argument("--level", choices=tuple("012"), default="1")
    parser.add_argument("--general", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        print(json.dumps(trial(args.prefix.resolve(), args.source.resolve(), Path(tmp),
                               args.driver.resolve(), args.level, args.general), indent=2))
