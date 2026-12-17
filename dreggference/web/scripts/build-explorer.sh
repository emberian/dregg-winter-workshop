#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/explorer/verify/target}"
cargo build --release --locked --target wasm32-unknown-unknown --manifest-path explorer/verify/Cargo.toml
mkdir -p public
cp "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/dregg_explorer.wasm" public/dregg_explorer.wasm
cargo build --release --locked -j2 --target wasm32-unknown-unknown --manifest-path explorer/notice/Cargo.toml
cp "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/dregg_notice.wasm" public/dregg_notice.wasm
cargo build --release --locked -j2 --target wasm32-unknown-unknown --manifest-path ../../consensus/Cargo.toml --example history_web
cp "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/examples/history_web.wasm" public/dregg_history.wasm

# Consensus captures and verifier are separate so the browser can show and
# export the exact inputs. Never read from a wallet or a live validator.
cargo build --release --locked -j2 --target wasm32-unknown-unknown --manifest-path ../../consensus/Cargo.toml \
    --features browser-finality --example finality_web
cp "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/examples/finality_web.wasm" public/dregg_finality.wasm
mkdir -p public/finality
cp ../../consensus/research/eth/mainnet.json ../../consensus/research/eth/sepolia-2026-12-17.json public/finality/
cat ../../consensus/research/eth/paid.bin ../crates/dreggference-wire/tests/fixtures/solana-fill-evidence/fill.bin \
    > public/finality/paid.bin
cp ../../consensus/agave/code-opening.json.gz public/finality/run10.bin
