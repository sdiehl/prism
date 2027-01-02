#!/bin/sh
set -eu
ref=${1:-../../../tiny-egraph}
mkdir -p target
rustc --edition 2021 --crate-type lib --crate-name tiny_egraph "$ref/src/lib.rs" -o target/libtiny_egraph.rlib
rustc --edition 2021 --extern tiny_egraph=target/libtiny_egraph.rlib oracle/check.rs -o target/oracle
"${PRISM:-prism}" build oracle/Compare.pr -o target/compare
target/oracle target/compare
