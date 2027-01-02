"""Exercise newer standalone programs which v39 cannot discover as test roots."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import shutil
from tempfile import TemporaryDirectory

from successor_tests import DECLARATION

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "tests/differential/v39-fixtures.tsv"


def discover(compiler, project, path):
    with TemporaryDirectory() as scratch:
        if path == Path("tests/fixtures/research/Notes.pr"):
            # Mirror research_agent.py, so missing Sqlite cannot mask the
            # historical compiler's lack of the Foreign effect.
            sink = shutil.copytree(ROOT.parent / "packages/sqlite/src", Path(scratch) / "sink")
            path = Path(shutil.copy(project / path, sink))
        return subprocess.run([compiler, "test", "--list", path], cwd=project,
                              capture_output=True, text=True, timeout=300)


def classify(compiler, project):
    """Move only confirmed non-test refusals outside the temporary discovery tree."""
    accepted = []
    for line in MANIFEST.read_text().splitlines():
        name, digest, code, evidence = line.split("\t")
        path = Path(name)
        if (path.parts[:1] != ("tests",) or ".." in path.parts or path.suffix != ".pr"
                or path in accepted or not evidence or not re.fullmatch(r"E[0-9]{4}", code)):
            raise ValueError(f"invalid v39 fixture entry: {name}")
        source = (project / path).read_bytes()
        if sha256(source).hexdigest() != digest or DECLARATION.search(source.decode()):
            raise ValueError(f"review changed v39 fixture: {name}")
        result = discover(compiler, project, path)
        codes = re.findall(r"\[(E[0-9]{4})\]", result.stderr)
        if (result.returncode != 1 or result.stdout or codes != [code]
                or evidence not in result.stderr):
            raise ValueError(f"{name}: expected v39 {code}, got {result.returncode}\n"
                             f"{result.stdout}{result.stderr}")
        print(f"{name}: confirmed v39 {code}", flush=True)
        accepted.append(path)

    # v39 checks every .pr under tests/, even programs containing no test fn.
    # Leave the real fixtures and all modules with runnable tests untouched.
    for path in accepted:
        target = project / "checked-fixtures" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        (project / path).rename(target)
