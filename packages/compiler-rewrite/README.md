# compiler-rewrite

Propose one local ownership change against a saved allocation report. A dropped tuple can supply a constructor cell if it fits, no alias remains live and the intervening work returns locally.

`Compiler.Rewrite.propose` reads the original ownership projection and a `Premise` from the recording. It returns the first refusal or a typed `Edit` naming the release, new token and constructor. `trial_arm` applies that edit through a host-supplied `Builder`. Keep the original tree and check the result with [compiler-verify](../compiler-verify) before emission.

## Run the experiment

From the repository root with a split Prism installation and a fresh output directory, run

```sh
just graph-rewrite target/standalone target/graph-rewrite
```

[ReuseTrial.pr](../../compiler/benches/ReuseTrial.pr) adapts the host's typed actions and rechecks ownership. The [runner](../../compiler/benches/check_rewrite.py) replays the original decision, then executes the unchanged program, the proposal with forced allocation and the proposal with runtime uniqueness checks. It checks the output, leaks, site counts and whole-program byte difference. Core stays at O0. Pass `--opt 2` to the Python runner to optimize the emitted LLVM.

`control/result.json` covers one unique and one shared tuple. `emitter/result.json` covers the LLVM emitter's string constants. The rule can fire without saving a cell. A shared tuple must take the fallback. The output directory contains private source and compiler inputs.

Each run writes a private `claims.json` index and SHA-256 addressed records under `claims/`. Each record retains the input trace, lowered program, premises, verification status and all three measurements. The rejected emitter claim links to a one-entry string table with empty text, the smallest input that still reaches the same site. The rejection concerns allocation savings on that workload. It says nothing about the safety of the rule on other inputs.

To rerun a trusted record, take its digest from the index and use

```sh
python3 compiler/benches/check_rewrite.py target/standalone/bin/prism target/graph-rewrite --replay "$digest"
```

Replay verifies the digest, rechecks the edit and executes all three modes locally. Output, IR and counters must match. Timing is allowed to vary. Keep the records private and retain a trusted copy of the index separately.
