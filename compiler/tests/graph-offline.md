# Rebuild an installed compiler from a project graph

Run from the repository root with a split predecessor, Python 3.11+ and the host LLVM toolchain. Use a new output directory. The offline worker requires macOS sandbox-exec or Linux user, mount and network namespaces. It refuses to fall back to a connected build.

```sh
just graph-offline target/standalone target/graph-offline
```

The project pack supplies all modules under `compiler/src`, their Core bodies, the manifest, lock, library, vendored dependencies and external runtime files. Seven overlapping generations cover the frontend, driver, browser, bootstrap, emitter and support modules. The artifact reader in `Infer.pr` is reachable from the frontend. The two synthetic support entries are discarded after checkout.

The separate `bundle/build.json` binds those roots to the host tools, predecessor, runtime, flags, environment and a source inventory. The bundle carries the REPL, single-binary adapters, browser assets, version files and build scripts separately. Tests, benchmarks, documentation and packaging machinery are outside the split build. Only use a trusted build digest. The bundle includes executable code.

Keep the digest in `root` separately from the bundle. To repeat just the offline build on the same host, supply that digest and a new destination.

```sh
runner=compiler/tests/project_offline.py
out=target/graph-offline
python3 -B "$runner" rebuild "$out/bundle" "$(cat "$out/root")" "$out/replay"
python3 -B "$runner" compare "$out/tracked" "$out/replay"
```

The worker starts with a fresh home and cache, with network and checkout access denied. It withholds an indexed Core body and requires the exact missing object error before restoring all generations. Shared files must agree byte for byte. The ordinary successor build compiles materialized source at Core O2 and backend O0. The comparison covers every installed file, including the REPL, store host, runtime, library and build receipt. Browser and unified entry points are inventoried but their separate distributions are outside this comparison.

## Review a compiler edit

```sh
just graph-review target/graph-offline target/graph-review
```

The review starts from the packed frontend and the recovered image. It proposes an integer simplification against the recorded Core address, rebuilds incrementally and compares the binary with a clean native link. A probe checks the changed LLVM and runs on both backends. The replacement exists only in the disposable store.

The gate independently imports two Git diffs into stores containing only the original generation. The optimizer edit must change the semantic root. The comment and blank line must change only the source projection. Both must reproduce the exact candidate files and generation. The diffs use paths relative to the compiler directory.

The gate rechecks publication and rollback, then kills a test build of the store writer before and after the head rename while another writer competes. This tests process interruption, not a power failure. Inspect `review.json` for the pinned identities, invalidation chains and reuse counts. The exported patches, sealed proposals, full rebuild report and cache log stay beside it.
