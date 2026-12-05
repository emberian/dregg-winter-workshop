#!/bin/sh
# Build docs/panzk_passkey.wasm: panzk-passkey for wasm32-unknown-unknown with simd128.
# Panic locations embed source paths, so remap the builder's home (cargo registry, git checkouts,
# rustlib) and the workspace: the public artifact must carry no local paths or usernames.
set -eu
cd "$(dirname "$0")/.."
RUSTFLAGS="-C target-feature=+simd128 --remap-path-prefix=$HOME=/ --remap-path-prefix=$PWD=/panzk" \
  cargo build --locked --profile wasm --target wasm32-unknown-unknown -p panzk-passkey-wasm
cp target/wasm32-unknown-unknown/wasm/panzk_passkey_wasm.wasm docs/panzk_passkey.wasm
