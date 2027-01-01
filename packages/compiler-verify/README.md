# compiler-verify

`Compiler.Verify.verify_edit(expected, original, candidate, edit)` checks a tuple reuse proposal against a verified ownership body. Supply the trusted premise independently of the proposal. The checker never runs the search rule.

It recomputes alias liveness, checks the original body and decision identity, and compares the two projections. Only the release and one product return may change. The new token must be fresh, stay in scope, fit the matched tuple and be consumed exactly once. Unknown calls and possible resumptions block the edit.

The host still checks the full program, including parameter scope, reference balance and the backend calling convention. Run `prism test . --fail-if-no-tests` here for rejection cases or [run the measured trial](../compiler-rewrite) from the repository root.

## Review a retained proposal

Use a trusted checkout and split image. Take a claim digest from the reviewer's copy of the [trial index](../compiler-rewrite). The archive contains executable compiler inputs, so only replay trusted archives.

```sh
archive=target/graph-rewrite/claims
just graph-history "$archive" "$claim"
just graph-screen target/standalone "$archive" "$claim" target/screen
```

History accepts additional archive directories. It matches the definition and structural site, then reports changed dependencies, premises, build settings and traces. A matching location alone never authorizes reuse.

The judge reconstructs the typed edit before emitting LLVM. A site whose fresh bytes cannot meet `--min-saved-bytes` stops there. The default requires a positive saving and permits up to 1,024 extra bytes of textual LLVM (`--max-llvm-growth`). These are screening defaults for a local experiment.

The next checks exercise generated token renamings and unique and shared tuples. The judge compares all three modes with expected output and shrinks a disagreement while preserving the failing routes. It then reruns the requested trial and checks its IR, outputs and allocation counts. A passing proposal enters the proof and bootstrap queue in `screen.json`. This command does not run either gate or promote code.

Keep the printed receipt digest separately. Add `--reuse FILE DIGEST` with a fresh output directory to reuse a successful screen. The checked edit, base and candidate roots, trace, tools, judge, oracle, workload and policy must still match. A stale receipt triggers fresh checks. A changed toolchain requires a fresh recording.
