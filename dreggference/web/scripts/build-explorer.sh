#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/explorer/verify/target}"
cargo build --release --locked --target wasm32-unknown-unknown --manifest-path explorer/verify/Cargo.toml
mkdir -p public
cp "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/dregg_explorer.wasm" public/dregg_explorer.wasm
