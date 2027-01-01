"""Exercise the real project head swap on both sides of its commit point."""
import os
from pathlib import Path
import select
import subprocess


COMPILER = Path(__file__).resolve().parents[1]


def writers(work):
    host, watched = work / "host", work / "watched"
    for source, exe in (("src/Runtime/store_host.c", host),
                        ("tests/fixtures/graph/Interrupt.c", watched)):
        subprocess.run(["clang", "-Wall", "-Wextra", "-Werror", COMPILER / source, "-o", exe],
                       check=True)
    return host, watched


def publication_command(host, base, candidate):
    store = base.parent
    receipt = store / (".checkout-" + candidate.name)
    stamp = receipt.read_text() if receipt.exists() else "0" * 64
    # Exercise the guarded writer with the current HEAD as a small, stable
    # input. The public compiler path above this adapter checks all modules.
    return [host, "publish", store, base.name, candidate.name, stamp, store, "HEAD"]


def interrupted(host, instrumented, base, candidate, rival, point, read=None):
    store = base.parent
    head = store / "HEAD"
    original = head.read_bytes()
    expected = original if point == "before" else f"{base.name} {candidate.name}\n".encode()
    with subprocess.Popen(publication_command(instrumented, base, candidate), cwd=store,
                          env=dict(os.environ, INTERRUPT_AT=point), stdout=subprocess.PIPE) as writer:
        try:
            assert select.select([writer.stdout], [], [], 10)[0], "writer failed to reach rename"
            assert writer.stdout.readline().decode().strip() == point
            assert head.read_bytes() == expected
            if read:
                read(store / head.read_text().split()[1])
            other = subprocess.run(publication_command(host, base, rival), cwd=store,
                                   capture_output=True, timeout=10)
            assert other.returncode > 0 and b"store writer lock" in other.stderr, other
        finally:
            writer.kill()
            writer.wait()
    assert head.read_bytes() == expected
    assert (store / ".next-head").exists() == (point == "before")
    print(f"Interrupted {point} rename: complete head, competing writer refused", flush=True)
