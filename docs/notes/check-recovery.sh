#!/bin/sh
# Use the pinned Lean toolchain and the workshop's built OrderLock and TabEscrow.
set -eu
cd "$(dirname "$0")/../../dsig-v2/lean"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:.lake/build/lib/lean:../../dreggference/lean/.lake/build/lib/lean"
for module in OrderRecovery ActionCut MinimalRecovery EscrowWindow MeterRecovery BranchBudget ParticipantRecovery; do
  lean -R ../../docs/notes -o "$work/$module.olean" "../../docs/notes/$module.lean"
done
lean --run ../../docs/notes/EscrowVectors.lean >"$work/escrow.csv"
LC_ALL=C sort -u "$work/escrow.csv" >"$work/sorted.csv"
diff -u ../../dreggference/crates/dreggference-wire/tests/fixtures/escrow-window.csv "$work/sorted.csv"
