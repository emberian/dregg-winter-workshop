#!/usr/bin/env bash
# Build prover.wasm into the directory $1, from this directory's sources and Cargo.lock.
#   nice prover-wasm/build.sh OUT_DIR
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$(cd ../../../.. && pwd)"
OUT="$1"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$ROOT/target/wallet-wasm}"
REGISTRY="${CARGO_HOME:-$HOME/.cargo}"
export RUSTFLAGS="-C target-feature=+simd128,+bulk-memory --remap-path-prefix=$ROOT=workshop --remap-path-prefix=$REGISTRY=cargo --remap-path-prefix=$(rustc --print sysroot)=rust"
cargo build --release --locked --target wasm32-unknown-unknown -j"${CARGO_BUILD_JOBS:-4}"
mkdir -p "$OUT"
FEATURES="--enable-simd --enable-bulk-memory --enable-nontrapping-float-to-int --enable-sign-ext --enable-mutable-globals"
LINKED="$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/solana2_prover.wasm"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
# The linker exports every `no_mangle` function of the crates it links. The module's interface is these.
for e in memory ssq_alloc ssq_prove ssq_check; do printf '{"name":"%s","export":"%s","root":true}\n' "$e" "$e"; done | paste -sd, - | sed 's/.*/[&]/' > "$WORK/interface.json"
# shellcheck disable=SC2086
wasm-metadce $FEATURES -f "$WORK/interface.json" "$LINKED" -o "$WORK/prover.wasm" > /dev/null
# shellcheck disable=SC2086
wasm-opt $FEATURES -O3 --zero-filled-memory --memory-packing "$WORK/prover.wasm" -o "$OUT/prover.wasm"
SIZE="$(wc -c < "$OUT/prover.wasm" | tr -d ' ')"
# What a browser fetches. Building dsig-slab for size takes a tenth off it, and a quarter more time a proof.
PACKED="$(gzip -9c "$OUT/prover.wasm" | wc -c | tr -d ' ')"
[ "$PACKED" -lt 1250000 ] || { echo "prover.wasm is $PACKED bytes gzipped, over 1,250,000" >&2; exit 1; }
! grep -qa -e "$HOME" "$OUT/prover.wasm" || { echo "prover.wasm names $HOME" >&2; exit 1; }
echo "$OUT/prover.wasm $SIZE bytes, $PACKED gzipped"
