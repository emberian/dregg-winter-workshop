#!/usr/bin/env bash
# Build both browser vaults into public/:
#   dreggfi_vault.wasm     wasm32-unknown-unknown, +simd128, single-threaded (every browser)
#   dreggfi_vault_mt.wasm  wasm32-wasip1-threads, +simd128 on top of the target's
#                          +atomics,+bulk-memory,+mutable-globals; shared memory, loaded only in
#                          cross-origin-isolated pages
set -euo pipefail
WEB_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WORKSHOP_ROOT="$(cd "$WEB_ROOT/../.." && pwd)"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$WORKSHOP_ROOT/target}"
MANIFEST="$WEB_ROOT/wasm/Cargo.toml"
mkdir -p "$WEB_ROOT/public"
# Shared memory needs a declared maximum; 4 GiB is wasm32's whole address space, the same ceiling
# the single-threaded module grows toward.
MT_MAX_MEMORY=4294967296

RUSTFLAGS="-C target-feature=+simd128" \
  cargo build --manifest-path "$MANIFEST" --target wasm32-unknown-unknown --release --locked
cp "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/dreggfi_web_vault.wasm" "$WEB_ROOT/public/dreggfi_vault.wasm"

RUSTFLAGS="-C target-feature=+simd128 -C link-arg=--max-memory=$MT_MAX_MEMORY" \
  cargo build --manifest-path "$MANIFEST" --target wasm32-wasip1-threads --release --locked
cp "$CARGO_TARGET_DIR/wasm32-wasip1-threads/release/dreggfi_web_vault.wasm" "$WEB_ROOT/public/dreggfi_vault_mt.wasm"

shasum -a 256 "$WEB_ROOT"/public/dreggfi_vault*.wasm
