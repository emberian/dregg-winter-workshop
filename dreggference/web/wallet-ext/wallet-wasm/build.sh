#!/usr/bin/env bash
# Build wallet.wasm into the directory $1, from this directory's sources and Cargo.lock.
#   nice wallet-wasm/build.sh OUT_DIR
set -euo pipefail
mkdir -p "$1"; OUT="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
ROOT="$(cd ../../../.. && pwd)"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$ROOT/target/wallet-wasm}"
REGISTRY="${CARGO_HOME:-$HOME/.cargo}"
TOOLCHAIN=nightly-2026-09-17
if ! SYSROOT="$(rustc "+$TOOLCHAIN" --print sysroot 2>/dev/null)" || [ ! -d "$SYSROOT/lib/rustlib/src/rust/library" ]; then
  echo "wallet.wasm needs rustup toolchain install $TOOLCHAIN --profile minimal --component rust-src" >&2
  exit 2
fi
# The module has no imports. pqtr-sched links getrandom 0.4, whose calls end in src/lib.rs and fail there. Paths of this machine
# are taken out of its panic messages.
# Where a panic is, nobody is told: the module stops. So it does not carry the places.
export RUSTFLAGS="-Zlocation-detail=none -C target-feature=+simd128,+bulk-memory --cfg getrandom_backend=\"custom\" --remap-path-prefix=$ROOT=workshop --remap-path-prefix=$REGISTRY=cargo --remap-path-prefix=$SYSROOT=rust"
# An import-free wallet can only trap on panic. Compile std with the same
# abort strategy as the wallet so it does not link a second reporting path.
CARGO_PROFILE_RELEASE_PANIC=immediate-abort cargo "+$TOOLCHAIN" build -Zpanic-immediate-abort -Zbuild-std=std,panic_abort -Zbuild-std-features=optimize_for_size --release --locked --target wasm32-unknown-unknown -j"${CARGO_BUILD_JOBS:-4}"
FEATURES="--enable-simd --enable-bulk-memory --enable-nontrapping-float-to-int --enable-sign-ext --enable-mutable-globals"
LINKED="$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/solana2_wallet.wasm"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
# The linker exports every `no_mangle` function of the crates it links. The module's interface is these.
for e in memory ssq_alloc ssq_free ssq_open ssq_open_prf ssq_lock ssq_call ssq_job; do printf '{"name":"%s","export":"%s","root":true}\n' "$e" "$e"; done | paste -sd, - | sed 's/.*/[&]/' > "$WORK/interface.json"
# shellcheck disable=SC2086
wasm-metadce $FEATURES -f "$WORK/interface.json" "$LINKED" -o "$WORK/wallet.wasm" > /dev/null
# Run -O1 twice to clean up after dead code removal. Skipping simplify-locals
# preserves more repeated instruction sequences for Brotli.
# shellcheck disable=SC2086
wasm-opt $FEATURES --zero-filled-memory --memory-packing --skip-pass=simplify-locals -O1 -O1 --simplify-globals-optimizing --dae-optimizing "$WORK/wallet.wasm" -o "$WORK/optimized.wasm"
# Sort by the temporary names, letting Binaryen update all function references.
node order-functions.mjs "$WORK/optimized.wasm" "$WORK/named.wasm"
# shellcheck disable=SC2086
wasm-opt $FEATURES --reorder-functions-by-name --strip-debug "$WORK/named.wasm" -o "$OUT/wallet.wasm"
# Compact local assignments after grouping similar functions. Run a second
# sweep for assignments exposed by vacuum, then group the changed bodies.
# shellcheck disable=SC2086
wasm-opt $FEATURES --simplify-locals-nostructure --vacuum --simplify-locals-nostructure --vacuum "$OUT/wallet.wasm" -o "$WORK/compact.wasm"
node order-functions.mjs "$WORK/compact.wasm" "$WORK/grouped.wasm"
# shellcheck disable=SC2086
wasm-opt $FEATURES --reorder-functions-by-name --strip-debug "$WORK/grouped.wasm" -o "$WORK/ordered.wasm"
# Remove redundant local assignments exposed by the last compaction pass.
# shellcheck disable=SC2086
wasm-opt $FEATURES --rse --vacuum "$WORK/ordered.wasm" -o "$OUT/wallet.wasm"
SIZE="$(wc -c < "$OUT/wallet.wasm" | tr -d ' ')"
# Use the same window and length hint as scripts/pack.mjs. The production
# build also checks the actual .br payload and its decompressed contents.
PACKED="$(node -e 'const z = require("node:zlib"), { constants: c } = z, b = require("node:fs").readFileSync(process.argv[1]); console.log(z.brotliCompressSync(b, { params: { [c.BROTLI_PARAM_LGWIN]: c.BROTLI_MAX_WINDOW_BITS, [c.BROTLI_PARAM_SIZE_HINT]: b.length } }).length)' "$OUT/wallet.wasm")"
# A bare /root also matches the protocol label whir/root on a root build.
! LC_ALL=C grep -aFq -- "${HOME%/}/" "$OUT/wallet.wasm" || { echo "wallet.wasm names $HOME" >&2; exit 1; }
# Exit 65 only for a complete, validated module that exceeds the size limit.
# A prover linked in by mistake (about 1.5 MB) is what this notices. It is no budget: raise it when the wallet does more.
[ "$PACKED" -le 600000 ] || { echo "wallet.wasm is $PACKED bytes under Brotli, over 600,000" >&2; exit 65; }
echo "$OUT/wallet.wasm $SIZE bytes, $PACKED under Brotli"
