"""Stop a split-image transaction after each durable write, then reopen it."""
import json
import os
from pathlib import Path
from shlex import quote
import shutil
import signal
import subprocess
import time

from project_session import broken, files, git, repair, session, session_fixture, state


def instrument(image, work, point, directory, store):
    copy = work / "image"
    shutil.copytree(image, copy, symlinks=True)
    host = copy / "bin/store-host"
    real = host.with_name("real-host")
    host.rename(real)
    marker = work / "paused"
    # The lock commands must exec the real process. Stop only *after* the
    # selected host operation succeeds. The barrier file lives outside the
    # image, workspace, checkout and store.
    host.write_text(f"""#!/bin/sh
set -eu
real={quote(str(real))}
dir={quote(str(directory))}
store={quote(str(store))}
marker={quote(str(marker))}
case "$1:${{2:-}}:${{3:-}}" in
  replace:*:"$store/pending.json") point=pending ;;
  sync:"$dir/projected":*) point=projected ;;
  move:*:"$store"/.checkout-*) point=receipt ;;
  move:*:"$store"/*) point=generation ;;
  replace:*:"$store/HEAD") point=head ;;
  forget:"$store/pending.json":*) point=forget ;;
  *) exec "$real" "$@" ;;
esac
if test "$point" != "{point}" || test -e "$marker.done"; then exec "$real" "$@"; fi
"$real" "$@"
touch "$marker.done"
echo "$PPID" > "$marker.next"
mv "$marker.next" "$marker"
while test -f "$marker"; do sleep 0.05; done
""")
    host.chmod(0o755)
    return copy / "bin/prism", marker


def stop_at(image, work, point, other):
    repo, base = session_fixture(image, work)
    initial = state(repo, base)
    directory = work / "session"
    prism, marker = instrument(image, work, point, directory, base.parent)
    with session(prism, repo, base, directory) as s:
        broken(s)
        repair(s)
        log, expected = s.journal, files(s.work)
        s.send({"op": "commit"})
        deadline = time.monotonic() + 90
        while not marker.exists():
            if time.monotonic() >= deadline or s.process.poll() is not None:
                raise AssertionError(f"did not reach {point}")
            time.sleep(.02)
        try:
            # The synchronized worker and the interactive parent can have
            # distinct process groups. Stop both before releasing the shim.
            worker = int(marker.read_text())
            assert worker > 1 and worker != os.getpid()
            os.kill(worker, signal.SIGKILL)
            s.crash()
        finally:
            marker.unlink(missing_ok=True)

    published = point in ("head", "forget")
    if other:
        # A different session must not depend on the interrupted client's log.
        generation = base
        if published:
            generation = base.parent / (base.parent / "HEAD").read_text().split()[1]
        with session(prism, repo, generation, work / "other") as fresh:
            assert not (base.parent / "pending.json").exists()
            assert files(fresh.work) == (expected if published else initial[0])
            fresh.call("abort")

    if published:
        completed = state(repo, base)
        assert completed[0] == expected and completed[1] == initial[1]
        old, new = completed[2].decode().split()
        assert old == base.name and completed[3] == initial[3] | {new}, (initial[3], completed[3], old, base.name, new)
        assert (base.parent / (".checkout-" + new)).is_file()
        reply = subprocess.run([prism, "draft", directory, base], cwd=repo,
                               input="", text=True, capture_output=True, timeout=60)
        row = json.loads(reply.stdout)
        assert not row["ok"] and "stale" in row["error"], row
        assert state(repo, base) == completed
    else:
        with session(prism, repo, base, directory, restored=2) as resumed:
            assert state(repo, base) == initial
            assert resumed.journal == log and files(resumed.work) == expected
            assert not list(base.parent.glob(".checkout-*"))
            resumed.call("abort")
    assert not (base.parent / "pending.json").exists()


def boundaries(image, work):
    for point in ("pending", "projected", "generation", "receipt", "head", "forget"):
        for who in ("same", "other"):
            stop_at(image, work / point / who, point, who == "other")
        print(f"session interrupted after {point} passed", flush=True)
