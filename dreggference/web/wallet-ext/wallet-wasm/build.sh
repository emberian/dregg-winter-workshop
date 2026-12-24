#!/usr/bin/env bash
# Build wallet.wasm into the directory $1, from this directory's sources and Cargo.lock.
#   nice wallet-wasm/build.sh OUT_DIR
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$(cd ../../../.. && pwd)"
OUT="$1"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$ROOT/target/wallet-wasm}"
REGISTRY="${CARGO_HOME:-$HOME/.cargo}"
# The module has no imports. pqtr-sched links getrandom 0.4, whose calls end in src/lib.rs and fail there. Paths of this machine
# are taken out of its panic messages.
export RUSTFLAGS="-C target-feature=+simd128,+bulk-memory --cfg getrandom_backend=\"custom\" --remap-path-prefix=$ROOT=workshop --remap-path-prefix=$REGISTRY=cargo --remap-path-prefix=$(rustc --print sysroot)=rust"
cargo build --release --locked --target wasm32-unknown-unknown -j"${CARGO_BUILD_JOBS:-4}"
mkdir -p "$OUT"
FEATURES="--enable-simd --enable-bulk-memory --enable-nontrapping-float-to-int --enable-sign-ext --enable-mutable-globals"
LINKED="$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/solana2_wallet.wasm"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
# The linker exports every `no_mangle` function of the crates it links. The module's interface is these.
for e in memory ssq_alloc ssq_free ssq_open ssq_open_prf ssq_lock ssq_call ssq_job; do printf '{"name":"%s","export":"%s","root":true}\n' "$e" "$e"; done | paste -sd, - | sed 's/.*/[&]/' > "$WORK/interface.json"
# shellcheck disable=SC2086
wasm-metadce $FEATURES -f "$WORK/interface.json" "$LINKED" -o "$WORK/wallet.wasm" > /dev/null
# shellcheck disable=SC2086
wasm-opt $FEATURES -Oz --zero-filled-memory --memory-packing -Oz "$WORK/wallet.wasm" -o "$OUT/wallet.wasm"
SIZE="$(wc -c < "$OUT/wallet.wasm" | tr -d ' ')"
# Every visitor fetches it, packed (`scripts/pack.mjs`), before the page can sign anything.
PACKED="$(node -e 'const z = require("node:zlib"), { constants: c } = z; console.log(z.brotliCompressSync(require("node:fs").readFileSync(process.argv[1]), { params: { [c.BROTLI_PARAM_LGWIN]: 24 } }).length)' "$OUT/wallet.wasm")"
[ "$PACKED" -lt 340000 ] || { echo "wallet.wasm is $PACKED bytes under Brotli, over 340,000" >&2; exit 1; }
! grep -qa -e "$HOME" "$OUT/wallet.wasm" || { echo "wallet.wasm names $HOME" >&2; exit 1; }
echo "$OUT/wallet.wasm $SIZE bytes, $PACKED under Brotli"
