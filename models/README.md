# Prism models in Lean

This directory contains a Lean interpreter for a subset of Prism Core and proofs about unification, specialization and compiler rewrites. The test harness compares the interpreter’s results with compiled Prism programs.

`Scheduled.lean` models the result positions in `Lower.Reduce.scheduled`. It proves that any choice of eligible transfers preserves the outcome and removes at most one transfer per invocation. Named entries rely on the backend honoring equal-arity tail calls. The driver must preserve the stack across transfers. The model treats calls, nested prompts and cleanup as opaque and assumes clients observe queued callbacks through their behavior.

Run `python3 models/verify_scheduled.py /path/to/prism --report target/scheduled.json` from the repository root. It checks the proof, rejects a swapped branch and compares nine production Core definitions with reviewed hashes. A changed hash calls for another review of the correspondence. The model is handwritten. The proof does not cover lowering to machine code.
