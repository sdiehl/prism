"""Resume ownership screens in a private, trusted directory. Never promote a result.

Repeat the same command with --resume after interruption. Only the judge writes
the journal. Its checksum catches corruption, it is not a reviewer's signature.
"""
import argparse
from contextlib import contextmanager
import fcntl
import json
import os
from pathlib import Path
import stat
from tempfile import TemporaryDirectory
from time import monotonic_ns, time_ns

import check_edits
import reuse_judge as judge
from reuse_judge import canonical, stamp, trials


@contextmanager
def exclusive(out, resume):
    if not resume:
        out.mkdir(mode=0o700)
    info = out.lstat()
    if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o077:
        raise ValueError("expected private campaign directory")
    fd = os.open(out, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield fd
    finally:
        os.close(fd)


class Journal:
    def __init__(self, out, fd, manifest):
        self.out, self.fd = out, fd
        self.path = out / "campaign.json"
        self.tmp = out / (".pending-" + stamp(manifest))
        # A pending file was never committed. A linked receipt, if any,
        # remains visible and will be compared with the saved stage below.
        if not os.path.lexists(self.path):
            if any(p != self.tmp for p in out.iterdir()):
                raise ValueError("missing campaign journal")
            self.tmp.unlink(missing_ok=True)
            self.state = dict(manifest=manifest, done={}, interrupted=[], active=None,
                              setup_ns=[], reconciled=[], published={})
            self.commit()
        else:
            if not stat.S_ISREG(self.path.lstat().st_mode):
                raise ValueError("invalid journal")
            envelope = json.loads(self.path.read_bytes())
            self.state = envelope["state"]
            if envelope["digest"] != stamp(self.state):
                raise ValueError("corrupt campaign journal")
            if self.state["manifest"] != manifest:
                raise ValueError("campaign inputs changed")
            for name, pin in self.state["published"].items():
                if self.read_pin(name) != pin:
                    raise ValueError(f"published evidence changed: {name}")
            self.tmp.unlink(missing_ok=True)
            if self.state["active"]:
                active = self.state["active"]
                # Include downtime as an upper estimate. Never call it CPU time.
                active["until_resume_ns"] = max(0, time_ns() - active["started_ns"])
                self.state["interrupted"].append(active)
                self.state["active"] = None
                self.commit()

    def write(self, data):
        with self.tmp.open("xb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())

    def commit(self):
        self.write(canonical(dict(state=self.state, digest=stamp(self.state))))
        os.replace(self.tmp, self.path)
        os.fsync(self.fd)

    def step(self, key, action, verify):
        done = self.state["done"]
        if key not in done:
            self.state["active"] = dict(key=key, started_ns=time_ns())
            self.commit()
            start = monotonic_ns()
            value = action()
            elapsed = monotonic_ns() - start
            verify()
            done[key] = dict(value=value, elapsed_ns=elapsed)
            self.state["active"] = None
            self.commit()
            print("completed", key, flush=True)
        return done[key]["value"]

    def read_pin(self, name):
        path = self.out / name
        if not stat.S_ISREG(path.lstat().st_mode):
            raise ValueError(f"unexpected output type: {name}")
        return judge.digest(path.read_bytes())

    def publish(self, name, data):
        # The stage is durable before any external write. A crash between
        # link and commit leaves exactly one possible acceptable file.
        pin = judge.digest(data)
        if name in self.state["published"]:
            if self.state["published"][name] != pin or self.read_pin(name) != pin:
                raise ValueError(f"published evidence changed: {name}")
            return
        self.write(data)
        try:
            os.link(self.tmp, self.out / name)
        except FileExistsError:
            if self.read_pin(name) != pin:
                raise ValueError(f"conflicting evidence: {name}")
            if name != "summary.json":
                self.state["reconciled"].append(name)
        finally:
            self.tmp.unlink()
        os.fsync(self.fd)
        self.state["published"][name] = pin
        self.commit()


def specialize(worker, library, rules):
    source, _ = judge.workload(judge.CASES)
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "Generated.pr"
        file.write_text(source)
        with check_edits.session(worker, "freeze", file, library, rules) as send:
            pin, record_ns = send()
            file.unlink()
            frames, specialize_ns = send(pin)
            report, residual_ns = send(json.dumps([pin, source]))
            if frames <= 0 or not report.startswith("ok:"):
                raise ValueError("specialized law check failed")
            return dict(pin=pin, frames=frames, report=report, record_ns=record_ns,
                        specialize_ns=specialize_ns, residual_ns=residual_ns)


def check_laws(driver, compiled):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        try:
            judge.laws(driver, compiled, folder)
        except ValueError:
            if not (folder / "failure.json").exists():
                raise
            return dict(witness=(folder / "witness.pr").read_text(),
                        failure=json.loads((folder / "failure.json").read_bytes()))


def campaign(journal, keys, load, verify, prepare, laws, measure, frontend=None):
    receipts = {}
    for key in keys:
        record = load(key)
        inputs, ceiling = journal.step(key + "/replay", lambda: prepare(record), verify)
        inputs = dict(inputs, claim=key)

        def check():
            if frontend:
                journal.step("frontend", frontend, verify)
            # The generated workload and law suite depend on the tools and
            # template, not the individual recorded ownership site.
            failure = journal.step("laws", laws, verify)
            if failure:
                verify()
                journal.publish("witness.pr", failure["witness"].encode())
                journal.publish("failure.json", canonical(failure["failure"]))
                raise ValueError("generated law failed")

        def compare():
            return journal.step(key + "/differential", lambda: measure(record), verify)

        result = judge.screen(inputs, ceiling, check, compare)
        verify()
        journal.publish(key + ".json", canonical(result))
        receipts[key] = dict(digest=stamp(result), winner=result["winner"], reason=result["reason"])

    state = journal.state
    costs = {k: v["elapsed_ns"] for k, v in state["done"].items()}
    total = sum(costs.values()) + sum(state["setup_ns"])
    lost = sum(x["until_resume_ns"] for x in state["interrupted"])
    summary = dict(schema="prism.reuse-campaign/1", manifest=stamp(state["manifest"]),
                   receipts=receipts, stage_ns=costs, completed_ns=total,
                   setup_ns=state["setup_ns"], reconciled=state["reconciled"],
                   interruptions=state["interrupted"], charged_ns=total + lost,
                   frontend=state["done"].get("frontend", {}).get("value"), promoted=False)
    journal.publish("summary.json", canonical(summary))
    return summary


def run(args):
    driver = args.driver.resolve()
    library = driver.parents[1] / "lib"
    policy = dict(min_saved_bytes=args.min_saved_bytes, max_llvm_growth=args.max_llvm_growth)
    keys = args.claim

    def load(key):
        return trials.load_claim(args.archive, key)

    with exclusive(args.out, args.resume) as fd, TemporaryDirectory() as tmp:
        start = monotonic_ns()
        for key in keys:
            load(key)
        compiled = trials.tools(driver, Path(tmp).resolve())

        def manifest():
            return dict(schema="prism.reuse-campaign-inputs/1", claims=keys,
                        trusted=judge.trusted(driver, compiled, policy),
                        runner=judge.digest(Path(__file__).read_bytes()),
                        worker=judge.digest(args.worker.read_bytes()) if args.worker else None,
                        protocol=judge.digest(Path(check_edits.__file__).read_bytes()),
                        library=stamp({str(p.relative_to(library)): judge.digest(p.read_bytes())
                                       for p in library.rglob("*.pr")}))

        pins = manifest()
        journal = Journal(args.out, fd, pins)
        # Once all receipts are committed the summary must be byte-stable,
        # including across a crash while publishing the summary itself.
        if any(k + ".json" not in journal.state["published"] for k in keys):
            journal.state["setup_ns"].append(monotonic_ns() - start)
            journal.commit()

        def verify():
            if pins != manifest():
                raise ValueError("judge inputs changed during campaign")

        def measure(record):
            sizes = trials.reproduce(compiled, record)
            return record["trial"]["saved_bytes"], sizes["candidate"] - sizes["disabled"]

        def frontend():
            return specialize(args.worker.resolve(), library, pins["worker"])

        return campaign(journal, keys, load, verify,
                        lambda record: judge.preflight(compiled, record, pins["trusted"]),
                        lambda: check_laws(driver, compiled), measure,
                        frontend if args.worker else None)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("qualification requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("claim", nargs="+", help="ordered trusted claim digests")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--worker", type=Path, help="specialize generated laws with CheckEdits")
    parser.add_argument("--min-saved-bytes", type=int, default=1)
    parser.add_argument("--max-llvm-growth", type=int, default=1024)
    args = parser.parse_args()
    if not 1 <= len(set(args.claim)) == len(args.claim) <= 500:
        parser.error("supply up to 500 distinct claims")
    if args.min_saved_bytes < 1 or args.max_llvm_growth < 0:
        parser.error("invalid screen budget")
    print(json.dumps(run(args), indent=2))
