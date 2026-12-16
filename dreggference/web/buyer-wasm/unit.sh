#!/bin/sh
set -eu
cd "$(dirname "$0")"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
export CARGO_TARGET_WASM32_WASIP1_RUNNER='node unit.mjs'
cargo test --locked --release --target wasm32-wasip1 --bin confidential-buyer -j2 -- "$@"
