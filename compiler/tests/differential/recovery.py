"""Kill installed writers at durable boundaries, then retry in a new process."""
import fcntl
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory

from graph_roundtrip import SOURCE, CHANGED, refs, run


def exercise(image, root, resources=None):
    # Only the interrupted process needs an instrumented store boundary.
    # All retries use the unmodified installation. For a unified build, use
    # a private home with the frozen library and aliases to the same file.
    tools = root / "image/bin"
    tools.mkdir(parents=True)
    unified = not (image / "bin/store-host").exists()
    for name in ("compiler", "frontend", "prism"):
        (tools / name).symlink_to(image / "bin" / ("prism" if unified else name))
    for name in ("lib", "runtime"):
        (tools.parent / name).symlink_to((resources or image) / name)
    if unified:
        real = root / "real/bin/store-host"
        real.parent.mkdir(parents=True)
        real.symlink_to(image / "bin/prism")
    else:
        real = tools / "host"
        shutil.copy2(image / "bin/store-host", real)
    host = tools / "store-host"
    host.write_text("""#!/bin/sh
set -eu
real="$REAL_STORE_HOST"
if [ "$1" = lock ]; then exec "$real" "$@"; fi
"$real" "$@"
case "$1:${3-}" in
    sync:) point=generation ;;
    replace:*/pending-*) point=journal ;;
    replace:*/Graph.pr) point=source ;;
    replace:*/refs) point=refs ;;
    *) exit 0 ;;
esac
if [ "$point" = "${STOP_AT-}" ]; then kill -KILL "$PPID"; fi
""")
    host.chmod(0o755)
    driver = image / "bin/prism"
    file = root / "Graph.pr"
    file.write_text(SOURCE)
    file.chmod(0o640)
    (root / "new.pr").write_text("fn leaf(x : Int) = x + 9\n")
    patch = run(root, driver, "patch", "create-native", file, "leaf", "new.pr")
    (root / "proposal").write_bytes(patch)
    for stop in ("generation", "journal", "source", "refs", "rollback"):
        store = root / stop
        index = store / "index"
        index.mkdir(parents=True)
        (store / "VERSION").write_text("prism-core-hash-v2\nprism-store-v1\n")
        file.write_text(SOURCE)

        def call(verb, *args, **opts):
            return run(root, driver, "patch", verb, store, file, *args, **opts)

        call("apply", "proposal")
        stage, = refs(store, "stage")
        if stop == "generation":
            (root / "other.pr").write_text("fn leaf(x : Int) = x + 11\n")
            second = run(root, driver, "patch", "create-native", file, "leaf", "other.pr")
            (root / "alternate").write_bytes(second)
            call("apply", "alternate", fail=True)
            assert refs(store, "stage") == [stage]
        with (index / "lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            call("commit", fail=True)
            assert file.read_text() == SOURCE and refs(store, "stage") == [stage]
        env = dict(os.environ, PRISM_HOME=str(tools.parent), REAL_STORE_HOST=str(real),
                   STOP_AT="source" if stop == "rollback" else stop)
        proc = subprocess.run([tools / "prism", "patch", "commit", store, file], cwd=root,
                              capture_output=True, env=env, timeout=90)
        assert proc.returncode == -signal.SIGKILL, (stop, proc)
        assert file.read_text() == (SOURCE if stop in ("generation", "journal") else CHANGED)
        assert refs(store, "stage") == ([] if stop == "refs" else [stage])
        if stop == "rollback":
            call("discard")
            assert file.read_text() == SOURCE and not refs(store, "head")
        else:
            if stop == "journal":
                journal, = index.glob("pending-*")
                original = journal.read_bytes()
                journal.write_bytes(original.replace(b"x + 7", b"x + 8"))
                assert journal.read_bytes() != original
                call("commit", fail=True)
                assert file.read_text() == SOURCE
                journal.write_bytes(original)
            if stop == "source":
                file.write_text("user edit\n")
                call("commit", fail=True)
                call("discard", fail=True)
                assert file.read_text() == "user edit\n"
                file.write_text(CHANGED)
            call("commit")
            assert file.read_text() == CHANGED and refs(store, "head") == [stage]
        assert file.stat().st_mode & 0o777 == 0o640
        assert not refs(store, "stage") and not list(index.glob("pending-*"))
        print("Recovered", stop, flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp).resolve(),
                 Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else None)
