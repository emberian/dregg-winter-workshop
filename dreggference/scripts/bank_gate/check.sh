#!/usr/bin/env bash
# Offline workshop check. Private Anvil instances and public local fixtures.
set -euo pipefail
cd "$(dirname "$0")/../../.."
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 LEAN_NUM_THREADS=2
here=$PWD/dreggference/scripts/bank_gate
if [[ -z "${FOOTER_OPEN:-}" ]]; then
    runner=()
    if command -v swarm-build >/dev/null; then runner=(swarm-build); fi
    SWARM_MEM_MAX=${SWARM_MEM_MAX:-3G} "${runner[@]}" cargo build --offline --locked -j2 \
        --manifest-path consensus/Cargo.toml --bin footer-open
    export FOOTER_OPEN="${CARGO_TARGET_DIR:-$PWD/consensus/target}/debug/footer-open"
fi
[[ -x "$FOOTER_OPEN" ]] || { echo "Footer verifier unavailable" >&2; exit 2; }
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
tc=$(cat dsig-v2/lean/lean-toolchain)
export LEAN_PATH=$scratch
for f in consensus/research/difference/Difference.lean "$here"/{AccountXof,ImageBook,BankMix,BankFooter,Projection}.lean; do
    lean +"$tc" -j2 -R "$(dirname "$f")" -o "$scratch/$(basename "$f" .lean).olean" "$f"
done
# Reject any proof outside the workshop's standard axiom set.
cp dsig-v2/lean/Dsig/Tactics/StdAxioms.lean "$scratch/StdAxioms.lean"
lean +"$tc" -j2 -R "$scratch" -o "$scratch/StdAxioms.olean" "$scratch/StdAxioms.lean"
cat > "$scratch/Audit.lean" <<'LEAN'
import StdAxioms
import Projection
import AccountXof
import BankFooter
#assert_std_axioms AccountXof.no_carry AccountXof.add_lanes
#assert_std_axioms AccountXof.rot7 AccountXof.rot8 AccountXof.rot12 AccountXof.rot16
#assert_std_axioms BankFooter.block_binds BankMix.checked BankMix.coordinate
#assert_std_axioms Projection.canonical Projection.publication_or_relation
#assert_std_axioms ImageBook.reobserve ImageBook.first_branch CodePath.replace_balance
LEAN
lean +"$tc" -j2 "$scratch/Audit.lean"
for check in fast_cert bank_footer check_bank_footer check_account_xof check_image_book; do
    python3 -B "$here/$check.py"
done
python3 -B "$here/replay.py" --report "$scratch/full.json"
python3 -B "$here/replay.py" --path --report "$scratch/path.json"
python3 -B "$here/replay.py" --path --zero-book --report "$scratch/zero.json"
python3 -B "$here/replay.py" --assume-code-history --report "$scratch/control.json"
python3 - "$scratch" <<'PY'
from pathlib import Path
import json, sys
folder = Path(sys.argv[1])
full, path, control = (json.loads((folder/name).read_text()) for name in ("full.json","path.json","control.json"))
zero = json.loads((folder/"zero.json").read_text())
assert full["account_vectors"] == path["account_vectors"] == zero["account_vectors"]
assert full["genesis"] == path["genesis"]
for name in ("credit","expire","second"):
    for k in ("root","intent","solver_delta","maker_delta","outcome"):
        assert full["orders"][name][k] == path["orders"][name][k] == zero["orders"][name][k]
assert zero["total_gas"] < path["total_gas"] < full["total_gas"]
print("Identical code-inclusive account vector digests and funded decisions across all three routes")
PY
if [[ -n "${BANK_GATE_REPORTS:-}" ]]; then
    mkdir "$BANK_GATE_REPORTS"
    cp "$scratch"/{full,path,control,zero}.json "$BANK_GATE_REPORTS/"
fi
