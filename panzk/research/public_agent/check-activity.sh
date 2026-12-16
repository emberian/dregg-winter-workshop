#!/usr/bin/env bash
# Rebuild the optional Lean activity adapter without writing to activities/.
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
compiler=$src/../../../activities
if [[ ! -f "$compiler/Projection.lean" ]]; then
    echo "Regeneration needs Personal's activities/{Core,Lease,Projection}.lean" >&2
    exit 2
fi
runner=()
if command -v swarm-build >/dev/null; then runner=(swarm-build); fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export SWARM_MEM_MAX=2G LEAN_PATH=$out
lean=(lean +leanprover/lean4:v4.37.0-rc2 -j2)
for m in Core Lease Projection; do
    (cd "$compiler" && "${runner[@]}" "${lean[@]}" -o "$out/$m.olean" "$m.lean")
done
"${runner[@]}" "${lean[@]}" --run ReceiptActivity.lean > "$out/program"
cmp receipt_activity.table "$out/program"
echo "Compiled reader matches receipt_activity.table"
