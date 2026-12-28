#!/usr/bin/env bash
# Run on a build host with the MASP leg and wrapper installed.
# Only the public spend, archive records and expected results cross workspaces.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p target
work=$(mktemp -d "$PWD/target/wallet-renew.XXXXXXXX")
trap 'rm -f "$work/renew.json" "$work/runtime.log"; rmdir "$work"' EXIT
export DSIG_THREADS="${DSIG_THREADS:-4}" RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-4}"
# Decide the expanded recursive subcomputation first. The ledger still receives
# and verifies the full native spend from this same invocation.
SSQ_RENEW_EXPANDED_FIXTURE="$work/renew.json" cargo test --locked \
    --manifest-path dreggference/web/wallet-ext/wallet-wasm/Cargo.toml \
    --test cycle_renew -- d12_expanded_base_and_one_step --exact --nocapture --test-threads=1
test -s "$work/renew.json"
SSQ_RENEW_INPUT="$work/renew.json" cargo test --locked \
    -p solana-squared-runtime --lib -- book::private_notes::tests::masp_renewal_binds_place_and_archive \
    --exact --nocapture --test-threads=1 2>&1 | tee "$work/runtime.log"
grep -Fq 'wallet renewal closed:' "$work/runtime.log"
