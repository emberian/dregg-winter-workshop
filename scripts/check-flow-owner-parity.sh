#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# In a built workspace, replay the prepared and funded cases. Each callback
# checks the two captures while the Rust test still owns the directory.
# --orders DIR reads the separate private proof projection written by
# OrderParent::write_projection after the D12 pair has verified.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd -P)"
case $# in
  1|2)
    mode=()
    if [[ $# == 2 ]]; then
      [[ $1 == --orders ]] || { echo "expected --orders DIR" >&2; exit 2; }
      mode=(--orders)
      shift
    fi
    pair="$(cd "$1" && pwd -P)"
    cd "$root/panzk/lean"
    lake --log-level=error build +PanZk.Zkvm.SolanaSquaredPool5FlowClearParity
    exec lake env lean --run PanZk/Zkvm/SolanaSquaredPool5FlowClearParity.lean "${mode[@]}" "$pair"
    ;;
  0)
    cd "$root"
    export OWNER_PAIR_REPLAY="$root/scripts/${0##*/}"
    export DSIG_PIN=0 RUST_MIN_STACK=67108864 RAYON_NUM_THREADS=4 DSIG_THREADS=4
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
      --exact --nocapture --test-threads=1 \
      inputs::owner_flow::tests::prepared_owner_orders \
      inputs::owner_flow::tests::funded_owner_orders 2>&1 |
      awk '
        { print; fflush() }
        index($0, "Flow replay matched both account paths, clearing, collection and all 21 + 17 output words.") { seen++ }
        END {
          if (seen != 2) {
            print "Expected a successful Lean replay for both prepared and funded orders." > "/dev/stderr"
            exit 1
          }
        }'
    ;;
  *)
    echo "usage: scripts/check-flow-owner-parity.sh [DIR | --orders DIR]" >&2
    exit 2
    ;;
esac
