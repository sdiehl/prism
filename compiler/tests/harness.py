"""Shared process contract and isolated, selectable Prism test scenarios."""
import os
from pathlib import Path
import shlex
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

# Seconds. Callers can choose a tighter bound for a particular regression.
RUN = 10
CHECK = 90
BUILD = 120
CAMPAIGN = 300
REBUILD = 600


def clean_env(**overrides):
    """Keep the host tools, without inheriting compiler overrides."""
    return {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")} | overrides


def replace_once(text, old, new):
    """Require a fixture edit to change exactly one source location."""
    if old == new or not old or text.count(old) != 1:
        raise AssertionError(f"expected one change from {old!r} to {new!r}, found {text.count(old)} sites")
    return text.replace(old, new, 1)


def run(argv, *, cwd, env, expect=0, timeout=BUILD, text=False, input=None):
    """Capture both streams. Only explicitly expected statuses are successful."""
    # A compiler starts workers. A timed-out case must stop them before
    # the next case starts or its workspace disappears.
    with subprocess.Popen(argv, cwd=cwd, env=env, text=text, start_new_session=True,
                          stdin=None if input is None else subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
        try:
            out, err = proc.communicate(input, timeout=timeout)
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            raise
        result = subprocess.CompletedProcess(argv, proc.returncode, out, err)
    allowed = (expect,) if isinstance(expect, int) else expect
    if result.returncode not in allowed:
        command = shlex.join(map(os.fspath, argv))
        raise AssertionError(
            f"{cwd}: {command} exited {result.returncode}, expected {expect}\n"
            f"stdout: {result.stdout[:1000]!r}\nstderr: {result.stderr[:2000]!r}"
        )
    return result


def add_selection(parser):
    parser.add_argument("--case", action="append", dest="cases", default=[], metavar="NAME",
                        help="run just this scenario (repeatable)")
    parser.add_argument("--list", action="store_true", help="list scenario names and exit")


def scenarios(cases, selected=(), *, list_only=False):
    """Run named cases in fresh directories. Fail after reporting all results."""
    if list_only:
        print(*cases, sep="\n")
        return
    names = list(selected) or list(cases)
    missing = set(names) - cases.keys()
    if missing or not names:
        raise ValueError(f"unknown or empty selection {sorted(missing)}. Available: {', '.join(cases)}")

    def isolated(case):
        def test():
            with TemporaryDirectory() as tmp:
                case(Path(tmp))
        return test

    suite = unittest.TestSuite(
        unittest.FunctionTestCase(isolated(cases[name]), description=name) for name in names
    )
    result = unittest.TextTestRunner(stream=sys.stdout, verbosity=2).run(suite)
    if not result.wasSuccessful():
        raise AssertionError(f"{len(result.failures)} failures, {len(result.errors)} errors")
