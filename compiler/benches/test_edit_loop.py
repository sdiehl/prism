"""Exercise the comparisons without building the compiler."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import edit_loop as loop
import edit_profile


class EditLoop(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.args = SimpleNamespace(reuse_core=False, reuse_groups=False, backend="llvm", source=root, output=root / "logs",
                                    baseline=root / "release", candidate=root / "candidate")
        self.calls = []
        self.stale = False
        self.fail = False

    def stage(self, folder, stage, command, project, env):
        self.calls.append((folder, stage, command, project, env))
        if stage == "check":
            reason = {"initial": "full cold", "repeat": "hit"}.get(
                folder.name, "unchanged interfaces Leaf")
            if "--no-cache" in command:
                reason = "uncached"
            (folder / "check.err").write_text(f"check {reason}\n")
        if stage == "build":
            self.assertFalse(command[-1].exists())
            if "--reuse-core" in command:
                cache = command[command.index("--reuse-core") + 1]
                event = "hit" if cache.exists() else "miss"
                cache.mkdir(exist_ok=True)
                (cache / "std").mkdir(exist_ok=True)
                (cache / "std/item.core").write_bytes(b"checked")
                (folder / "build.err").write_text(f"checked import {event} Leaf.answer\n")
            if "--reuse-groups" in command:
                assert "--compiler-stats" in command
                cache = command[command.index("--reuse-groups") + 1]
                hits = int(cache.exists())
                cache.mkdir(exist_ok=True)
                (cache / "sample.group").write_bytes(b"sample")
                with (folder / "build.err").open("a") as log:
                    print(f"function groups 1 optimized hits {hits} ownership hits {hits} write failures 0", file=log)
            if self.fail:
                return {"status": 1}
            value = (project / "Leaf.pr").read_text().splitlines()[0].split()[-1]
            command[-1].write_text(value + "\n")
            (folder / "clang.csv").write_text("clang,program,1234,1234,1234\nld,program,12,12,12\n")
        if stage == "test":
            (folder / "test.out").write_bytes(b"42\n" if self.stale else command[0].read_bytes())
        return {"status": 0}

    def run_role(self, role):
        with patch.object(loop, "measure", self.stage), redirect_stdout(StringIO()):
            return loop.sequence(self.args, "leaf", role, Path("/clang"))

    def test_core_probe_transitions(self):
        with TemporaryDirectory() as tmp:
            source = Path(tmp)
            frozen = {fn: phase for phase, fn, _ in edit_profile.transitions(source)}
            self.assertNotIn("Core.Template.restore", frozen)
            self.assertNotIn("Elaborate.materialize", frozen)
            self.assertEqual(frozen["Elaborate.function_body"], "bodies")
            for module in edit_profile.OPTIONAL:
                file = source / f"src/{module}.pr"
                file.parent.mkdir(exist_ok=True, parents=True)
                file.touch()
            current = {fn: (phase, allowed)
                       for phase, fn, allowed in edit_profile.transitions(source)}
            self.assertEqual(current["Core.Template.restore"][0], "templates")
            self.assertEqual(current["Elaborate.materialize"][0], "bodies")
            self.assertEqual(current["Elaborate.Types.layouts"], ("layouts", ["elaborate"]))
            self.assertEqual(current["Core.Wire.verify_declarations"], ("verify", ["optimize"]))
            self.assertEqual(current["Core.Wire.verified_entries"], ("optimize", ["verify"]))
            self.assertEqual(current["Infer.Project.module_context"], ("reachability", ["graph_key"]))

    def test_group_ranking(self):
        log = ("group 100 70 0.1 M.cold\ngroup 1000 20 0.2 M.hit\n"
               "group 500 30 0.1 M.large\ngroup 1 8 0.1 Main.main\n"
               "checked import bypass M.cold\nchecked import hit M.hit (inference)\n"
               "checked import bypass M.large\n"
               "group 400 15 0.1 M.loop\nchecked import hit M.loop (coverage)\n")
        costs = loop.group_costs(log)
        self.assertEqual(costs["bypass"]["total"], 600)
        self.assertEqual(costs["bypass"]["largest"][0]["first"], "M.large")
        self.assertEqual(costs["hit"]["count"], 1)
        self.assertEqual(costs["coverage"]["total"], 400)
        self.assertEqual(costs["other"]["count"], 1)
        with_config = loop.group_costs("group 300 20 0.2 M.hit\n" + log)
        self.assertEqual(with_config["hit"]["total"], 1000)
        self.assertEqual(with_config["other"]["total"], 301)
        fallback = loop.group_costs(log.replace("group 100 ", "group 0 "))
        self.assertEqual(fallback["ranked_by"], "allocated_bytes")
        self.assertEqual(fallback["bypass"]["largest"][0]["first"], "M.cold")
        self.assertEqual(loop.group_costs("pass 0"), {})

    def test_isolated_inputs_and_revert(self):
        rows = [row for role in loop.ROLES for row in self.run_role(role)]
        self.assertTrue(loop.summarize(self.args.output, ["leaf"], loop.ROLES, rows))
        report = (self.args.output / "edits.jsonl").read_text().splitlines()
        self.assertEqual([json.loads(line)["edit"] for line in report], list(loop.EDITS))
        seen = set()
        outputs = set()
        for folder, stage, argv, project, env in self.calls:
            if stage == "build":
                outputs.add(argv[-1])
            if stage != "check":
                continue
            role = folder.parent.name
            expected_tool = self.args.baseline if role == "baseline" else self.args.candidate
            self.assertEqual(argv[0], expected_tool)
            self.assertEqual("--no-cache" in argv, role != "warm")
            key = (project, env["PRISM_CHECK_CACHE"])
            self.assertEqual(key in seen, role == "warm" and folder.name != "initial")
            seen.add(key)
        self.assertEqual(len(outputs), 12)
        self.assertEqual(len(seen), 9)

    def test_group_reuse_is_warm_only_and_compares_artifacts(self):
        self.args.reuse_groups = True
        self.args.backend = "native"
        rows = [row for role in loop.ROLES for row in self.run_role(role)]
        for folder, stage, command, _, _ in self.calls:
            self.assertEqual("--reuse-groups" in command, stage == "build" and folder.parent.name == "warm")
            if stage == "build":
                self.assertIn("native", command)
        self.assertEqual(rows[-3]["groups"], dict(total=1, optimized=1, owned=1, bytes=6))
        self.assertTrue(loop.summarize(self.args.output, ["leaf"], loop.ROLES, rows))
        rows[-1]["binary"] = "changed"
        self.assertFalse(loop.summarize(self.args.output, ["leaf"], loop.ROLES, rows))

    def test_core_reuse_is_warm_only_and_compares_artifacts(self):
        self.args.reuse_core = True
        rows = [row for role in loop.ROLES for row in self.run_role(role)]
        for folder, stage, command, _, _ in self.calls:
            self.assertEqual("--reuse-core" in command, stage == "build" and folder.parent.name == "warm")
        self.assertEqual(rows[-3]["imports"], {"hit": 1})
        self.assertEqual(rows[-3]["reuse_kind"], {"core": 1})
        self.assertEqual(rows[-3]["import_bytes"], 7)
        self.assertEqual(rows[-3]["import_files"], 1)
        self.assertTrue(loop.summarize(self.args.output, ["leaf"], loop.ROLES, rows))
        rows[-1]["binary"] = "changed"
        self.assertFalse(loop.summarize(self.args.output, ["leaf"], loop.ROLES, rows))

    def test_agreement_on_stale_output_still_fails(self):
        self.stale = True
        results = [self.run_role(role) for role in loop.ROLES]
        self.assertFalse(loop.compare([rows[2] for rows in results]))
        self.assertTrue(loop.compare([rows[3] for rows in results]))

    def test_failed_build_never_runs_a_previous_binary(self):
        self.fail = True
        rows = self.run_role("warm")
        self.assertEqual([row["error"] for row in rows], ["build"] * 4)
        self.assertNotIn("test", [call[1] for call in self.calls])

    def test_missing_and_divergent_results_fail(self):
        rows = [self.run_role(role)[0] for role in loop.ROLES]
        self.assertFalse(loop.compare(rows[:-1]))
        rows[-1]["source"] = "different edit"
        self.assertFalse(loop.compare(rows))

    def test_probe_requires_complete_intervals(self):
        path = self.args.source / "build.err"
        log = "".join(f"seconds {i} 0.5\n" for i in range(len(loop.NAMES)))
        log += "".join(f"pass {i} 1 42 840 0 0\n" for i in range(len(loop.NAMES)))
        path.write_text(log + "disk 10 12\n")
        self.assertEqual(loop.phases(path)["allocated_bytes"]["check"], 840)
        self.assertEqual(loop.phases(path)["disk_written_bytes"], 12)
        self.assertIsNone(loop.phases(path)["instructions"])
        counts = "".join(f"instructions {i} {100 + i}\n" for i in range(len(loop.NAMES)))
        path.write_text(log + counts)
        emit = loop.NAMES.index("emit")
        self.assertEqual(loop.phases(path)["instructions"]["emit"], 100 + emit)
        for incomplete in (counts.splitlines(keepends=True)[0], counts + counts):
            path.write_text(log + incomplete)
            with self.assertRaisesRegex(ValueError, "instruction counters"):
                loop.phases(path)
        path.write_text(log.replace(f"seconds {emit} 0.5", f"seconds {emit} 0.0"))
        with self.assertRaisesRegex(ValueError, "missing emit"):
            loop.phases(path)
        path.write_text(log + log)
        with self.assertRaisesRegex(ValueError, "repeated"):
            loop.phases(path)


if __name__ == "__main__":
    unittest.main()
