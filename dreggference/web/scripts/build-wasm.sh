#!/usr/bin/env bash
set -euo pipefail
WEB_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WORKSHOP_ROOT="$(cd "$WEB_ROOT/../.." && pwd)"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$WORKSHOP_ROOT/target}"
case "${RUSTFLAGS:-}" in
  *"target-feature=+simd128"*) ;;
  *) export RUSTFLAGS="${RUSTFLAGS:+${RUSTFLAGS} }-C target-feature=+simd128" ;;
esac
cargo build --manifest-path "$WEB_ROOT/wasm/Cargo.toml" --target wasm32-unknown-unknown --release --locked
cp "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/dreggfi_web_vault.wasm" "$WEB_ROOT/public/dreggfi_vault.wasm"
shasum -a 256 "$WEB_ROOT/public/dreggfi_vault.wasm"
