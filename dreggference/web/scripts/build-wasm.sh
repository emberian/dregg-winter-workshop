#!/usr/bin/env bash
# Build the modules the app loads into src/wasm: the wallet, its prover, the ones for names and for the studio's pieces, each of the three for one thread and for threads, and the gate that checks a model's receipts.
# The recorded receipts go to public/gate. An optional output root keeps every product
# (including the passkey) in a separate tree for scripts/check-build.mjs.
set -euo pipefail
cd "$(dirname "$0")/.."
DEST_ROOT="$(cd "${1:-../..}" && pwd)"
WEB="$DEST_ROOT/dreggference/web"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/../../target/wallet-wasm}"
missing=()
for t in cargo node lake; do command -v "$t" > /dev/null || missing+=("$t"); done
for t in wasm-opt wasm-metadce; do command -v "$t" > /dev/null || missing+=("$t, of Binaryen (https://github.com/WebAssembly/binaryen/releases)"); done
for t in wasm32-unknown-unknown wasm32-wasip1-threads; do
  [ -d "$(rustc --print sysroot 2> /dev/null)/lib/rustlib/$t" ] || missing+=("the Rust target $t: rustup target add $t")
done
if [ ${#missing[@]} -gt 0 ]; then echo "build-wasm: not here:" >&2; printf '  %s\n' "${missing[@]}" >&2; exit 2; fi
OUT="$WEB/src/wasm"
mkdir -p "$OUT" "$WEB/public/gate"
# Which sources these are of, for the page to say. Nothing says it while they are being made.
rm -f "$OUT/COMMIT"
OF="$(node scripts/commit.mjs --modules)"
bash wallet-ext/wallet-wasm/build.sh "$OUT" || {
  rc=$?
  # Only the isolated browser fixture can exercise an oversized wallet.
  # Production builds and the size gate still fail on the same bytes.
  if [[ $rc != 65 || ${2:-} != --browser-fixture || $WEB == "$PWD" || ! -s $OUT/wallet.wasm ]]; then exit "$rc"; fi
  echo "Browser fixture only. The wallet failed its production size check." >&2
}
node scripts/wallet-calls-check.mjs "$OUT/wallet.wasm"
bash ../../panzk/scripts/build_passkey_wasm.sh "$DEST_ROOT/panzk/docs/panzk_passkey.wasm"
for module in prover credentials names art escape; do bash wallet-ext/module.sh "$module" "$OUT" threads; done
cargo build --release --locked -j"${CARGO_BUILD_JOBS:-4}" --target wasm32-unknown-unknown --manifest-path action-gate-wasm/Cargo.toml
cp "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/dregg_action_gate.wasm" "$OUT/action-gate.wasm"
cp ../crates/dreggference-qwen-verify/tests/fixtures/{model_root.bin,ordinary.evidence,drain.evidence} "$WEB/public/gate/"
printf '%s\n' "$OF" > "$OUT/COMMIT"
