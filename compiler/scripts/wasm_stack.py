"""Check that deep recursion does not exhaust the stack of a wasm worker.

Usage: wasm_stack.py PRISM RUNTIME [BROWSER ...]

RUNTIME is the directory with host.mjs and prism_runtime.wasm. Each program
runs in a Node worker, then in a worker of every BROWSER executable given.
With `-` in place of a browser, open the printed address in one yourself.
"""

import functools
import json
import pathlib
import queue
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from threading import Thread

TESTS = pathlib.Path(__file__).resolve().parent.parent / "tests/wasm"
PROGRAMS = sorted((TESTS / "stack").glob("*.pr"))
JOBS = 4
SILENCE = 120


def expected(source: pathlib.Path) -> str:
    return source.read_text().splitlines()[0].removeprefix("-- expect: ") + "\n"


def prepare(prism: str, runtime: pathlib.Path, site: pathlib.Path) -> None:
    def build(source: pathlib.Path) -> None:
        out = site / f"{source.stem}.wasm"
        command = [prism, "build", source, "--backend", "wasm", "-o", out]
        subprocess.run(command, check=True, stdout=subprocess.DEVNULL)

    (site / "runtime").mkdir()
    for name in ("host.mjs", "prism_runtime.wasm"):
        shutil.copy(runtime / name, site / "runtime" / name)
    for name in ("stack.html", "worker.mjs"):
        shutil.copy(TESTS / name, site / name)
    (site / "programs.json").write_text(json.dumps([p.stem for p in PROGRAMS]))
    with ThreadPoolExecutor(JOBS) as pool:
        list(pool.map(build, PROGRAMS))


class Handler(SimpleHTTPRequestHandler):
    results: queue.Queue

    def do_POST(self) -> None:
        body = self.rfile.read(int(self.headers["Content-Length"]))
        self.results.put(json.loads(body))
        self.send_response(204)
        self.end_headers()

    def log_message(self, *_args) -> None:
        pass


def in_node(site: pathlib.Path):
    def go(source: pathlib.Path):
        command = ["node", TESTS / "node_worker.mjs", site, source.stem]
        done = subprocess.run(command, capture_output=True, text=True)
        output = done.stdout + done.stderr
        return {"name": source.stem, "code": done.returncode, "output": output}

    with ThreadPoolExecutor(JOBS) as pool:
        yield from pool.map(go, PROGRAMS)


def in_browser(site: pathlib.Path, browser: str):
    handler = type("Results", (Handler,), {"results": queue.Queue()})
    server = ThreadingHTTPServer(
        ("127.0.0.1", 0), functools.partial(handler, directory=str(site))
    )
    Thread(target=server.serve_forever, daemon=True).start()
    address = f"http://127.0.0.1:{server.server_port}/stack.html"
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as profile:
        process = None
        if browser == "-":
            print(f"open {address}", flush=True)
        else:
            quiet = {"stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
            private = (
                ["--profile", profile]
                if "firefox" in browser.lower()
                else [f"--user-data-dir={profile}", "--no-first-run"]
            )
            command = [browser, "--headless", *private, address]
            process = subprocess.Popen(command, **quiet)
        try:
            while result := handler.results.get(timeout=SILENCE):
                yield result
        finally:
            if process:
                process.terminate()
                process.wait()
            server.shutdown()


def main() -> None:
    prism, runtime, *browsers = sys.argv[1:]
    wanted = {p.stem: expected(p) for p in PROGRAMS}
    failed = False
    with tempfile.TemporaryDirectory() as directory:
        site = pathlib.Path(directory)
        prepare(prism, pathlib.Path(runtime), site)
        runs = {"node": in_node(site)}
        runs |= {browser: in_browser(site, browser) for browser in browsers}
        for host, results in runs.items():
            seen = set()
            for r in results:
                seen.add(r["name"])
                good = r.get("code") == 0 and r["output"] == wanted[r["name"]]
                failed |= not good
                note = "ok" if good else f"FAILED {r.get('code')} {r['output']!r}"
                time = f" ({r['ms']} ms)" if "ms" in r else ""
                print(f"{pathlib.Path(host).name} {r['name']}: {note}{time}")
            failed |= seen != wanted.keys()
    sys.exit(failed)


if __name__ == "__main__":
    main()
