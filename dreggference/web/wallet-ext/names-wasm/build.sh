#!/usr/bin/env bash
# Build names.wasm into the directory $1, from this directory's sources and Cargo.lock.
#   nice names-wasm/build.sh OUT_DIR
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
LINKED="$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/solana2_names.wasm"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
# The linker exports every `no_mangle` function of the crates it links. The module's interface is these.
for e in memory ssq_alloc ssq_free ssq_prove ssq_call; do printf '{"name":"%s","export":"%s","root":true}\n' "$e" "$e"; done | paste -sd, - | sed 's/.*/[&]/' > "$WORK/interface.json"
# shellcheck disable=SC2086
wasm-metadce $FEATURES -f "$WORK/interface.json" "$LINKED" -o "$WORK/names.wasm" > /dev/null
# shellcheck disable=SC2086
wasm-opt $FEATURES -O3 --zero-filled-memory --memory-packing "$WORK/names.wasm" -o "$OUT/names.wasm"
SIZE="$(wc -c < "$OUT/names.wasm" | tr -d ' ')"
# What a browser fetches, when somebody first asks for a name.
PACKED="$(gzip -9c "$OUT/names.wasm" | wc -c | tr -d ' ')"
[ "$PACKED" -lt 1250000 ] || { echo "names.wasm is $PACKED bytes gzipped, over 1,250,000" >&2; exit 1; }
! grep -qa -e "$HOME" "$OUT/names.wasm" || { echo "names.wasm names $HOME" >&2; exit 1; }
echo "$OUT/names.wasm $SIZE bytes, $PACKED gzipped"
