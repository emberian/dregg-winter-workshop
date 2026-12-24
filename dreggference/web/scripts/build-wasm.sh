#!/usr/bin/env bash
# Build the modules the app loads into src/wasm: the wallet, its prover, the ones for names and for the studio's pieces, and the gate that checks a model's receipts.
# The recorded receipts go to public/gate. Nothing of this is in Git.
set -euo pipefail
cd "$(dirname "$0")/.."
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/../../target/wallet-wasm}"
OUT="$PWD/src/wasm"
mkdir -p "$OUT" public/gate
bash wallet-ext/wallet-wasm/build.sh "$OUT"
bash wallet-ext/prover-wasm/build.sh "$OUT"
bash wallet-ext/names-wasm/build.sh "$OUT"
bash wallet-ext/art-wasm/build.sh "$OUT"
cargo build --release --locked -j"${CARGO_BUILD_JOBS:-4}" --target wasm32-unknown-unknown --manifest-path action-gate-wasm/Cargo.toml
cp "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/dregg_action_gate.wasm" "$OUT/action-gate.wasm"
cp ../crates/dreggference-qwen-verify/tests/fixtures/{model_root.bin,ordinary.evidence,drain.evidence} public/gate/
