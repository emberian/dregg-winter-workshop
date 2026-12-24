#!/usr/bin/env bash
# Build the bench's prover module into dist/, for shared memory of the sizes that threads.ts makes.
set -euo pipefail
cd "$(dirname "$0")/wasm"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
RUSTFLAGS="-C target-feature=+simd128,+bulk-memory -C link-arg=--initial-memory=33554432 -C link-arg=--max-memory=1073741824" \
  cargo build --release --locked --target wasm32-wasip1-threads
mkdir -p ../dist
cp "$CARGO_TARGET_DIR/wasm32-wasip1-threads/release/dregg_webgpu_prover.wasm" ../dist/prover.wasm
