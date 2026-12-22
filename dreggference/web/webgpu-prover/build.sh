#!/usr/bin/env bash
# Build the bench's two prover modules into dist/: one thread (wasm32-wasip1), and shared memory (wasm32-wasip1-threads).
set -euo pipefail
cd "$(dirname "$0")/wasm"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
RUSTFLAGS="-C target-feature=+simd128" cargo build --release --locked --target wasm32-wasip1
RUSTFLAGS="-C target-feature=+simd128 -C link-arg=--max-memory=4294967296" \
  cargo build --release --locked --target wasm32-wasip1-threads --features threads
mkdir -p ../dist
cp "$CARGO_TARGET_DIR/wasm32-wasip1/release/dregg_webgpu_prover.wasm" ../dist/prover.wasm
cp "$CARGO_TARGET_DIR/wasm32-wasip1-threads/release/dregg_webgpu_prover.wasm" ../dist/prover-threads.wasm
