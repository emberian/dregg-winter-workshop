#!/usr/bin/env bash
# The runtime passes its Step pins to the wallet in a separate Cargo workspace.
# Stream each stage even on hosts where awk buffers pipe input until EOF.
set -euo pipefail
cd "$(dirname "$0")/.."
export DSIG_THREADS="${DSIG_THREADS:-8}" RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-8}"
cargo test --locked --offline -p solana-squared-runtime --lib -- \
    book::tests::masp_action::wallet_renewal_closes_on_registered_account \
    --ignored --exact --nocapture --test-threads=1 2>&1 | {
    closed=0
    while IFS= read -r line; do
        printf '%s\n' "$line"
        if [[ "$line" == *"MASP action closed instance="* ]]; then
            ((closed += 1))
        fi
    done
    # Cargo also succeeds when a filter matches no tests.
    [[ $closed == 1 ]]
}
