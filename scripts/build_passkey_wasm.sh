#!/bin/sh
# Build docs/panzk_passkey.wasm: panzk-passkey for wasm32-unknown-unknown with simd128.
set -eu
cd "$(dirname "$0")/.."
RUSTFLAGS="-C target-feature=+simd128" cargo build --locked --profile wasm \
  --target wasm32-unknown-unknown -p panzk-passkey-wasm
cp target/wasm32-unknown-unknown/wasm/panzk_passkey_wasm.wasm docs/panzk_passkey.wasm
