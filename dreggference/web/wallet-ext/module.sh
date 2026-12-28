#!/usr/bin/env bash
# Build one of the provers' modules from its directory's sources and Cargo.lock: `prover` (spends), `credentials` (standard_vc), `names` or `art`.
#   nice wallet-ext/module.sh MODULE OUT_DIR [threads]
# writes OUT_DIR/<name>.wasm, for one thread, which the extension has; and with `threads` OUT_DIR/<name>.threads.wasm as well, for shared memory, which a page fetches in its
# place where the browser gives it threads (`webgpu-prover/run.ts`).
set -euo pipefail
MOD="$1"; mkdir -p "$2"; OUT="$(cd "$2" && pwd)"; THREADS="${3:-}"
# The linker exports every `no_mangle` function of the crates it links. The module's interface is these.
BASE_FEATURES=""
case "$MOD" in
  prover)
    CRATE="prover"; STEM="prover"; BASE_FEATURES="--no-default-features --features spends"
    INTERFACE="ssq_alloc ssq_free ssq_prove ssq_check ssq_gpu ssq_prewarm" ;;
  credentials)
    CRATE="prover"; STEM="prover.credentials"; BASE_FEATURES="--no-default-features --features credentials"
    INTERFACE="ssq_alloc ssq_free ssq_prove ssq_check ssq_gpu ssq_prewarm" ;;
  names | art | escape)
    CRATE="$MOD"; STEM="$MOD"
    INTERFACE="ssq_alloc ssq_free ssq_prove ssq_call ssq_gpu" ;;
  *) echo "no such module: $MOD" >&2; exit 2 ;;
esac
cd "$(dirname "$0")/$CRATE-wasm"
ROOT="$(cd ../../../.. && pwd)"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$ROOT/target/wallet-wasm}"
REGISTRY="${CARGO_HOME:-$HOME/.cargo}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

module() { # NAME TARGET FEATURES LINK CARGO_FEATURES EXPORTS
  RUSTFLAGS="-C target-feature=+simd128,+bulk-memory $4 --remap-path-prefix=$ROOT=workshop --remap-path-prefix=$REGISTRY=cargo --remap-path-prefix=$(rustc --print sysroot)=rust" \
    cargo build --release --locked --target "$2" -j"${CARGO_BUILD_JOBS:-4}" $5
  for e in memory $INTERFACE $6; do printf '{"name":"%s","export":"%s","root":true}\n' "$e" "$e"; done | paste -sd, - | sed 's/.*/[&]/' > "$WORK/interface.json"
  local features="--enable-simd --enable-bulk-memory --enable-nontrapping-float-to-int --enable-sign-ext --enable-mutable-globals $3" size packed
  # shellcheck disable=SC2086
  wasm-metadce $features -f "$WORK/interface.json" "$CARGO_TARGET_DIR/$2/release/solana2_$CRATE.wasm" -o "$WORK/$1" > /dev/null
  local opt=-O3
  if [ "$CRATE" = prover ]; then opt=-O1; fi
  if [ "$1" = names.threads.wasm ]; then opt=-O2; fi
  if [ "$1" = art.threads.wasm ]; then opt=-Oz; fi
  # shellcheck disable=SC2086
  wasm-opt $features "$opt" "$WORK/$1" -o "$OUT/$1"
  size="$(wc -c < "$OUT/$1" | tr -d ' ')"
  # What a browser fetches (`scripts/pack.mjs`). Building dsig-slab for size takes a tenth off it, and a quarter more time a proof.
  packed="$(node -e 'const z = require("node:zlib"), { constants: c } = z; console.log(z.brotliCompressSync(require("node:fs").readFileSync(process.argv[1]), { params: { [c.BROTLI_PARAM_LGWIN]: 24 } }).length)' "$OUT/$1")"
  if [ "$CRATE" = art ]; then
    [ "$packed" -lt 1400000 ] || { echo "$1 must be below 1,400,000 bytes under Brotli ($packed)" >&2; exit 1; }
  else
    # This notices a second prover linked in by mistake. It is no budget: raise it when the module does more.
    [ "$packed" -lt 2000000 ] || { echo "$1 is $packed bytes under Brotli, over 2,000,000" >&2; exit 1; }
  fi
  # A bare /root also matches the protocol label whir/root on a root build.
  ! LC_ALL=C grep -aFq -- "${HOME%/}/" "$OUT/$1" || { echo "$1 names $HOME" >&2; exit 1; }
  echo "$OUT/$1 $size bytes, $packed under Brotli"
}

module "$STEM.wasm" wasm32-unknown-unknown "--zero-filled-memory --memory-packing" "" "$BASE_FEATURES" ""
# `webgpu-prover/threads.ts` makes the memory, of these sizes.
[ -z "$THREADS" ] || module "$STEM.threads.wasm" wasm32-wasip1-threads "--enable-threads" \
  "-C link-arg=--initial-memory=33554432 -C link-arg=--max-memory=2147483648" "$BASE_FEATURES --features threads" "_initialize wasi_thread_start"
