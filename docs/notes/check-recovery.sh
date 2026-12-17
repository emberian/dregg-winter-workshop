#!/bin/sh
# Use the pinned Lean toolchain and the built OrderLock, TabEscrow and DirectPayout.
set -eu
cd "$(dirname "$0")/../../dsig-v2/lean"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:.lake/build/lib/lean:../../dreggference/lean/.lake/build/lib/lean"
for module in OrderRecovery ActionCut MinimalRecovery EscrowWindow MeterRecovery BranchBudget ParticipantRecovery Provenance DurableEffect ShortReceipt HistoryQuery FinalityCut CursorReplay ResumedSettlement; do
  lake env lean -j2 -R ../../docs/notes -o "$work/$module.olean" "../../docs/notes/$module.lean"
done
lake env lean -j2 --run ../../docs/notes/EscrowVectors.lean >"$work/escrow.csv"
LC_ALL=C sort "$work/escrow.csv" >"$work/sorted.csv"
diff -u ../../dreggference/crates/dreggference-wire/tests/fixtures/escrow-window.csv "$work/sorted.csv"
lake env lean -j2 --run ../../docs/notes/ShortReceipt.lean >"$work/short-receipt.txt"
cd ../..
SHORT_RECEIPT_VECTORS="$work/short-receipt.txt" cargo test --locked -j2 -p dreggference-sdk \
  --test short_receipt -- --ignored --nocapture
