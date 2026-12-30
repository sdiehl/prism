"""Drive a real check watcher one atomic edit at a time."""
from contextlib import contextmanager
import os
import subprocess
import time


def replace_file(file, text):
    staged = file.with_suffix(".new")
    staged.write_text(text)
    os.replace(staged, file)


@contextmanager
def watch(cli, source, env, *options):
    log = source.with_suffix(".watch.log")
    with log.open("wb") as err, log.open("rb") as reader:
        process = subprocess.Popen([cli, "check", "--watch", *options, source.name],
                                   env=env, cwd=source.parent, stdin=subprocess.DEVNULL,
                                   stdout=err, stderr=err)

        def iteration():
            deadline = time.monotonic() + 60
            output = bytearray()
            while time.monotonic() < deadline:
                output.extend(reader.read())
                if process.poll() is not None:
                    raise RuntimeError(process.returncode, bytes(output))
                if output.endswith(b" for changes\n"):
                    return output.decode()
                time.sleep(0.005)
            raise TimeoutError(bytes(output))

        try:
            yield iteration
        finally:
            process.terminate()
            process.wait(timeout=10)
