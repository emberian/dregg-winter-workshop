#!/usr/bin/env bash
# Build both browser vaults into public/ or DREGGFI_WASM_OUT.
# DREGGFI_EVM_P3=1 adds the pinned experimental S03 and ExitP provers.
#   dreggfi_vault.wasm     wasm32-unknown-unknown, +simd128, single-threaded (every browser)
#   dreggfi_vault_mt.wasm  wasm32-wasip1-threads, +simd128 on top of the target's
#                          +atomics,+bulk-memory,+mutable-globals; shared memory, loaded only in
#                          cross-origin-isolated pages
set -euo pipefail
WEB_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WORKSHOP_ROOT="$(cd "$WEB_ROOT/../.." && pwd)"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$WORKSHOP_ROOT/target}"
MANIFEST="$WEB_ROOT/wasm/Cargo.toml"
OUT="${DREGGFI_WASM_OUT:-$WEB_ROOT/public}"
export DSIG_THREADS=2 CARGO_BUILD_JOBS=2
set --
if [[ "${DREGGFI_EVM_P3:-0}" == 1 ]]; then
  set -- --features evm-p3
elif [[ -n "${VITE_ETHEREUM_DEPLOYMENT_SHA256:-}${DREGGFI_P3_ST_TARGET:-}${DREGGFI_P3_MT_TARGET:-}" ]]; then
  echo "Use DREGGFI_EVM_P3=1 for the pinned Cargo wallet." >&2
  exit 1
fi

RUSTFLAGS="-C target-feature=+simd128" \
  cargo build --manifest-path "$MANIFEST" --target wasm32-unknown-unknown --release --locked -j2 "$@"
RUSTFLAGS="-C target-feature=+simd128 -C link-arg=--max-memory=4294967296" \
  cargo build --manifest-path "$MANIFEST" --target wasm32-wasip1-threads --release --locked -j2 "$@"
ST="$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/dreggfi_web_vault.wasm"
MT="$CARGO_TARGET_DIR/wasm32-wasip1-threads/release/dreggfi_web_vault.wasm"

mkdir -p "$OUT"
(
  # Complete both copies before replacing either installed module.
  pair="$(mktemp -d "$OUT/.vaults.XXXXXXXX")"
  trap 'rm -rf "$pair"' EXIT
  cp "$ST" "$pair/dreggfi_vault.wasm"
  cp "$MT" "$pair/dreggfi_vault_mt.wasm"
  mv "$pair/"*.wasm "$OUT/"
)
shasum -a 256 "$OUT"/dreggfi_vault*.wasm
