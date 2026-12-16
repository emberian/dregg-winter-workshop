#!/usr/bin/env bash
# Build both browser vaults into public/ or DREGGFI_WASM_OUT.
# Set DREGGFI_P3_ST_TARGET and DREGGFI_P3_MT_TARGET to the corresponding
# p3-native-deps.py coset targets to add the screened S03 prover to each.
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
if [[ -n "${DREGGFI_P3_ST_TARGET:-}" || -n "${DREGGFI_P3_MT_TARGET:-}" ]]; then
  : "${DREGGFI_P3_ST_TARGET:?Missing single-threaded Plonky3 target}"
  : "${DREGGFI_P3_MT_TARGET:?Missing threaded Plonky3 target}"
  if [[ -e "$DREGGFI_P3_ST_TARGET/threads" || ! -f "$DREGGFI_P3_MT_TARGET/threads" ]]; then
    echo "Expected separate ST and MT Plonky3 targets from p3-native-deps.py" >&2
    exit 1
  fi
  # The combined builder runs Cargo itself to capture the exact dependency set.
  stage="$(mktemp -d)"
  trap 'rm -rf "$stage"' EXIT
  python3 -B "$WEB_ROOT/../scripts/p3_native_trace.py" --out "$stage"
  build_s03_wallet() {
    python3 -B "$WEB_ROOT/scripts/p3-native-build.py" --with-standard-abi \
      --rate 8 --folded --salted --stream-salts --rank-check --plan "$stage/plan.bin" \
      --wallet-target "$CARGO_TARGET_DIR" --p3-target "$1" --out "$2"
  }
  ST="$stage/dreggfi_vault.wasm"
  MT="$stage/dreggfi_vault_mt.wasm"
  build_s03_wallet "$DREGGFI_P3_ST_TARGET" "$ST"
  build_s03_wallet "$DREGGFI_P3_MT_TARGET" "$MT"
  target="$(cd "$CARGO_TARGET_DIR" && pwd)"
  (cd "$WEB_ROOT" && node scripts/p3-native-check.mjs "$stage" --with-standard-abi --check-build "$target")
else
  if [[ -n "${VITE_ETHEREUM_DEPLOYMENT_SHA256:-}" ]]; then
    echo "An Ethereum deployment requires DREGGFI_P3_ST_TARGET and DREGGFI_P3_MT_TARGET." >&2
    exit 1
  fi
  RUSTFLAGS="-C target-feature=+simd128" \
    cargo build --manifest-path "$MANIFEST" --target wasm32-unknown-unknown --release --locked
  # Shared memory needs a declared maximum. Allow the full wasm32 address space.
  RUSTFLAGS="-C target-feature=+simd128 -C link-arg=--max-memory=4294967296" \
    cargo build --manifest-path "$MANIFEST" --target wasm32-wasip1-threads --release --locked
  ST="$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/dreggfi_web_vault.wasm"
  MT="$CARGO_TARGET_DIR/wasm32-wasip1-threads/release/dreggfi_web_vault.wasm"
fi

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
