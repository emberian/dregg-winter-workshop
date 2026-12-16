#!/usr/bin/env bash
# No validator or live chain. Lean supplies expected rows for the Rust test.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=2 DSIG_THREADS=2 CARGO_BUILD_JOBS=2
(
  cd dsig-v2/lean
  lake build Dsig.DarkCoord.DirectPayout
  export LEAN_PATH="$work:$PWD/.lake/build/lib/lean"
  for module in Provenance DurableEffect ShortReceipt HistoryQuery FinalityCut CursorReplay ResumedSettlement; do
    lean -j2 -R ../../docs/notes -o "$work/$module.olean" "../../docs/notes/$module.lean"
  done
  lean -j2 --run ../../docs/notes/ShortReceipt.lean > "$work/cases"
)
if [[ -z ${SHORT_RECEIPT_BIN:-} ]]; then
  cargo test --offline --locked -j2 -p dreggference-sdk --test short_receipt \
    --no-run --message-format=json-render-diagnostics > "$work/build"
  SHORT_RECEIPT_BIN=$(python3 - "$work/build" <<'PYTHON'
import json, sys
bins = [v["executable"] for v in map(json.loads,open(sys.argv[1])) if v.get("executable") and v["target"]["name"]=="short_receipt"]
assert len(bins)==1
print(bins[0])
PYTHON
)
fi
SHORT_RECEIPT_VECTORS="$work/cases" "$SHORT_RECEIPT_BIN" --ignored --nocapture
