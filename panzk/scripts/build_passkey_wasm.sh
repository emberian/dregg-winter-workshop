#!/bin/sh
# Build docs/panzk_passkey.wasm (or the path given as the only argument): panzk-passkey for
# wasm32-unknown-unknown with simd128.
# Panic locations embed source paths, so remap the builder's home (cargo registry, git checkouts,
# rustlib), the enclosing cargo workspace and this directory: the public artifact must carry no
# local paths or usernames. The last matching prefix wins, so the most specific one comes last.
# The build goes to CARGO_TARGET_DIR when it is set, else to the workspace's own target directory.
set -eu
out="${1:-docs/panzk_passkey.wasm}"
case "$out" in /*) ;; *) out="$(cd "$(dirname "$0")/.." && pwd)/$out" ;; esac
cd "$(dirname "$0")/.."
ws="$(dirname "$(cargo locate-project --workspace --message-format plain)")"
target="${CARGO_TARGET_DIR:-$ws/target}"
RUSTFLAGS="-C target-feature=+simd128 --remap-path-prefix=$HOME=/ --remap-path-prefix=$ws=/ws --remap-path-prefix=$PWD=/panzk" \
  cargo build --locked --profile wasm --target wasm32-unknown-unknown -p panzk-passkey-wasm
mkdir -p "$(dirname "$out")"
cp "$target/wasm32-unknown-unknown/wasm/panzk_passkey_wasm.wasm" "$out"
