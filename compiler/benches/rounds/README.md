# Replaying two frontend changes

Start in the repository root on a quiet Mac with a split installation, LLVM Clang on PATH and the Lean toolchain in models. Use a new absolute directory. The scripts read Git history and write only under the experiment directory. They never switch the checkout, install a compiler or approve a proposal.

```sh
work="$PWD/target/replay-rounds"
tools=compiler/benches/rounds
python3 "$tools/project.py" "$work" "$PWD/target/standalone"
python3 "$tools/edits.py" "$work" leaf driver frontend
python3 "$tools/batch.py" "$work"
python3 "$tools/qualify.py" "$work"
python3 "$tools/verdict.py" "$work"
python3 "$tools/report.py" "$work"
```

## What the controls mean

The script records the checkout's HEAD in `revision` and works in private copies. The baseline restores the old handler clause. The first change avoids repeated elaboration of tail resumptions. The second stops a type search at the first match. Run from a clean checkout so the scripts and compiler agree.

Compare `report.json` with the raw timings, routes and verdicts. The held inputs differ from the training cases. Break-even includes the search and proof costs. The Lean laws cover traversal order and sequencing on the model. They assume the compiler selects the same subtrees and respects scope.

Switch back to the original split installation to roll back both trials.
