# Prismup

The installer and prismup read `scripts/versions.txt`. Keep historical rows as bare versions. Append `X.Y.Z self-hosted` only after qualifying the compiler archives for every supported host. Run `cargo build --locked && python3 test_policy.py` from `tools/prismup` to check policy with an isolated home and fixture downloads.

Run `python3 test_archives.py OLD.tar.gz CANDIDATE.tar.gz` with both checksum sidecars present and Cargo dependencies cached. It tests a fresh install, upgrade from a legacy compiler, checksum failure and offline rollback using a loopback server and disposable homes.
