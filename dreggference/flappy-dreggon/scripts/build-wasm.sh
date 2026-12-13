#!/usr/bin/env bash
set -euo pipefail
GAME_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WORKSHOP_ROOT="$(cd "$GAME_ROOT/../.." && pwd)"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$WORKSHOP_ROOT/target}"
case "${RUSTFLAGS:-}" in
  *"target-feature=+simd128"*) ;;
  *) export RUSTFLAGS="${RUSTFLAGS:+${RUSTFLAGS} }-C target-feature=+simd128" ;;
esac
mkdir -p "$GAME_ROOT/public"
cargo build --manifest-path "$GAME_ROOT/wasm/Cargo.toml" --target wasm32-unknown-unknown --release
cp "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/flappy_dreggon_wasm.wasm" "$GAME_ROOT/public/flappy_dreggon.wasm"
ls -lh "$GAME_ROOT/public/flappy_dreggon.wasm"
shasum -a 256 "$GAME_ROOT/public/flappy_dreggon.wasm"
