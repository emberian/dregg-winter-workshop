#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Run from a built workshop. The Rust test owns the temporary capture
# and calls back once with the matching tables, statements and proof.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd -P)"
case $# in
  1)
    pair="$(cd "$1" && pwd -P)"
    cd "$root/panzk/lean"
    lake --log-level=error build +NoteBoxReplay
    exec lake env lean --run NoteBoxReplay.lean "$pair"
    ;;
  0)
    cd "$root"
    export DSIG_PIN=0 RUST_MIN_STACK=67108864 RAYON_NUM_THREADS=4 DSIG_THREADS=4
    runner=cargo
    if [[ "$root" == /w/dww ]]; then runner=scripts/cargo_unified.py; fi
    "$runner" test --locked -p panzk-ledger --test note_box_replay -- \
      --ignored --nocapture --exact paired_invoice_matches_lean 2>&1 |
      awk '{ print; fflush() }
           /NoteBox replay matched 41 selectors/ { count++ }
           END { if (count != 1) { print "Expected one paired Lean replay." > "/dev/stderr"; exit 1 } }'
    ;;
  *) echo "usage: scripts/check-note-box-replay.sh [DIR]" >&2; exit 2 ;;
esac
