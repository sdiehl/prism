"""Run the built book and playground in a real browser on loopback."""
import argparse
import json
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import secrets
import subprocess
from tempfile import TemporaryDirectory
from threading import Event, Thread

PAGE = Path(__file__).with_suffix(".html")


def exercise(site, browser):
    route = "/" + secrets.token_hex(16)
    done = Event()
    result = {}

    class Handler(SimpleHTTPRequestHandler):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, directory=str(site), **kwargs)

        def log_message(self, *args):
            pass

        def do_GET(self):
            if self.path != route:
                return super().do_GET()
            self.send_response(200)
            self.send_header("Content-Type", "text/html")
            self.end_headers()
            self.wfile.write(PAGE.read_bytes())

        def do_POST(self):
            if self.path != route:
                return self.send_error(404)
            result.update(json.loads(self.rfile.read(int(self.headers["Content-Length"]))))
            self.send_response(204)
            self.end_headers()
            done.set()

    with TemporaryDirectory() as profile, ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
        Thread(target=server.serve_forever, daemon=True).start()
        url = f"http://127.0.0.1:{server.server_port}{route}"
        chrome = None
        try:
            if browser == "Safari":
                subprocess.run(["open", "-a", "Safari", url], check=True)
            else:
                chrome = subprocess.Popen([browser, "--headless", "--no-first-run",
                                           "--user-data-dir=" + profile, url])
            if not done.wait(300):
                raise TimeoutError(browser)
        finally:
            if chrome is not None:
                chrome.terminate()
                chrome.wait(timeout=15)
            server.shutdown()
    print(json.dumps(result, ensure_ascii=False, indent=2))
    if len(result["rows"]) != 18 or not all(row["pass"] for row in result["rows"]):
        raise SystemExit(1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", type=Path)
    parser.add_argument("browser", help="Chrome executable path or Safari")
    args = parser.parse_args()
    exercise(args.site.resolve(strict=True), args.browser)
