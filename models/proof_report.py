"""Shared checks and canonical storage for Lean evidence."""

from hashlib import sha256
import json
from pathlib import Path
import re
import tempfile


def digest(data):
    return sha256(data).hexdigest()


def canonical(obj):
    return (
        json.dumps(obj, sort_keys=True, ensure_ascii=False, indent=2) + "\n"
    ).encode()


def kernel_dependencies(output, names):
    found = {}
    for name, axioms in re.findall(
        r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", output, re.M
    ):
        deps = axioms.split(", ")
        if name in found or set(deps) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unexpected Lean dependencies for {name}: {deps}")
        found[name] = deps
    if set(found) != set(names):
        raise ValueError(
            f"missing or unexpected theorem reports: {set(found) ^ set(names)}"
        )
    return found


def publish(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        staged = Path(tmp) / "report.json"
        staged.write_bytes(data)
        staged.replace(path)
