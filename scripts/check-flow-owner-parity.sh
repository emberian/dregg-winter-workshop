#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# In a built workspace, run the native owner test once. Its callback
# replays the two captures while the Rust test still owns the directory.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd -P)"
case $# in
  1)
    pair="$(cd "$1" && pwd -P)"
    cd "$root/panzk/lean"
    lake --log-level=error build +PanZk.Zkvm.SolanaSquaredPool5FlowClearParity
    exec lake env lean --run PanZk/Zkvm/SolanaSquaredPool5FlowClearParity.lean "$pair"
    ;;
  0)
    cd "$root"
    export OWNER_PAIR_REPLAY="$root/scripts/${0##*/}"
    export DSIG_PIN=0 RUST_MIN_STACK=33554432 RAYON_NUM_THREADS=4
    if [[ -n "${SWARM_LANE:-}" ]]; then
      export TMPDIR="$HOME/claude-tmp/$SWARM_LANE"
      mkdir -p "$TMPDIR"
    fi
    # A stale test binary or a filter selecting no tests cannot pass.
    cargo_runner=(cargo)
    if [[ "$root" == /w/dww ]]; then
      cargo_runner=(scripts/cargo_unified.py)
    fi
    "${cargo_runner[@]}" test --locked -p solana-squared-runtime --lib -- \
      --exact --nocapture inputs::owner_flow::tests::prepared_owner_orders 2>&1 |
      awk '
        { print; fflush() }
        index($0, "Flow replay matched both account paths, clearing, collection and all 21 + 17 output words.") { seen++ }
        END {
          if (seen != 1) {
            print "Expected one successful Lean replay of the native owner test." > "/dev/stderr"
            exit 1
          }
        }'
    ;;
  *)
    echo "usage: scripts/check-flow-owner-parity.sh [DIR]" >&2
    exit 2
    ;;
esac
