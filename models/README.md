# Prism models in Lean

This directory contains a Lean interpreter for a subset of Prism Core and proofs about unification, specialization and compiler rewrites. The test harness compares the interpreter’s results with compiled Prism programs.

[`Safety.lean`](Safety.lean) proves progress and preservation for pure Core. Given typed function bodies and a typed entry point, no finite run can reach a stuck state. [`Certificates.lean`](Certificates.lean) applies the theorem to recursive factorial. The proof uses its own typing rules. It leaves out effects, I/O, floating-point operations and the compiler’s verifier.

[`Regions.lean`](Regions.lean) proves that after a checked clean exit, neither the answer nor any older root can reach the closing region. It models the decisions in `Lower.Provenance`. Writes and foreign calls must keep older storage closed and leave no hidden roots. The proof assumes complete capture information, pointer-free scalars and faithful handler lowering. It does not cover promotion or the C runtime.

[`TraceReplay.lean`](TraceReplay.lean) proves that a complete recording replays with the same events and final state given enough steps. If two runs reach the edited answer, they agree through the request that asks for it. Their histories can diverge from that answer onward.

The proof assumes a deterministic machine with all external choices recorded as replies. The Core machine models integer reads and three print operations before formatting. It groups non-scalar operands under one opaque value. The proof leaves out infinite runs, host scheduling, real I/O, native execution, `.prt` encoding and crash recovery.

`Scheduled.lean` models the result positions in `Lower.Reduce.scheduled`. It proves that any choice of eligible transfers preserves the outcome and removes at most one transfer per invocation. Named entries rely on the backend honoring equal-arity tail calls. The driver must preserve the stack across transfers. The model treats calls, nested prompts and cleanup as opaque and assumes clients observe queued callbacks through their behavior.

Run `python3 models/verify_scheduled.py /path/to/prism --report target/scheduled.json` from the repository root. It checks the proof, rejects a swapped branch and compares nine production Core definitions with reviewed hashes. A changed hash calls for another review of the correspondence. The model is handwritten. The proof does not cover lowering to machine code.
