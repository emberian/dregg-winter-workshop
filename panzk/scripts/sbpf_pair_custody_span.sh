#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# After scripts/emit-all, from the project root on a Linux builder:
# bash panzk/scripts/sbpf_pair_custody_span.sh [--node] <new directory>
# By default this proves through the ledger and the LiteSVM vault directly.
# --node starts an isolated network and sends a signed pair through the
# real queue, committee and proving worker. Both use fresh local test keys.
# The output directory is local test material. It references this build's
# auxiliary programs. Only its private copy of slot six selects the pair.
# The installed network and its keys are left alone.
set -euo pipefail
umask 077
mode=direct
if [[ ${1:-} == --node ]]; then
    mode=node
    shift
fi
if [[ $# -ne 1 ]]; then
    echo "usage: bash $0 [--node] <new directory>" >&2
    exit 2
fi
mkdir -- "$1"
r=$(cd -- "$1" && pwd -P)
echo "Pair rehearsal in $r"
p="$PWD/panzk/crates/panzk-zkvm/artifacts/sem_vm"
l="$PWD/dsig-v2/crates/dsig-lastproof/artifacts"
d="$r/sem_vm"
v="$d/verifier"
q="$r/last_proof"
shape="$d/last_proof/custody_span"
mkdir -p "$v" "$q"
sha256sum "$p/verifier/keys.txt" "$p/verifier/sbpf-evidence/verifier.desc" "$p/solana_squared_custody_span.semstate" "$p/solana_squared_sbpf_evidence.semstate" "$l"/last_proof_span.{so,rows,name} >"$r/installed.sha256"
for name in fold closing orders rights small open sbpf-evidence; do
    source_name="$name"
    if [[ "$name" = sbpf-evidence ]]; then source_name=sbpf-evidence-pair; fi
    mkdir -p "$v/$name"
    cp "$p/verifier/$source_name/verifier.desc" "$v/$name/"
done
cp "$p/solana_squared_sbpf_evidence_pair.semstate" "$d/"
cp "$l/wired-19.plan" "$q/"
cargo run --locked -q --profile test -p panzk-zkvm --example record_shapes -- "$r" keys
echo "old registry $(cat "$p/verifier/keys.txt")"
echo "new registry $(cat "$v/keys.txt")"
if cmp -s "$p/verifier/keys.txt" "$v/keys.txt"; then
    echo "expected a separate registry" >&2
    exit 1
fi
read -ra words <"$v/keys.txt"
test "${#words[@]}" = 4
(
 cd panzk/lean
 lake build -q ssq-lastproof-emit ssq-fold-emit
 .lake/build/bin/ssq-fold-emit "$d" "${words[@]}"
 .lake/build/bin/ssq-lastproof-emit --span-book "$d" "${words[@]}"
)
cargo run --locked -q --profile test -p panzk-zkvm --example record_custody_span -- "$d"
(
 cd panzk/lean
 .lake/build/bin/ssq-lastproof-emit "$shape" custody-span
)
cp "$shape/lastproof.rows" "$q/last_proof_span.rows"
(
 cd solana-lift/lean
 lake build -q solana-lift-last-proof
 .lake/build/bin/solana-lift-last-proof network-as "$q/last_proof_span.rows" "$q/last_proof_span.so" "$q/last_proof_span.name"
)
echo "installed $(cat "$l/last_proof_span.name")"
echo "candidate $(cat "$q/last_proof_span.name")"
test "$(cat "$l/last_proof_span.name")" != "$(cat "$q/last_proof_span.name")"
# All writes have completed. Share only the read-only auxiliary data.
for src in "$p"/verifier/*; do
    name=${src##*/}
    case "$name" in trjitt-evidence|sbpf-evidence-pair) continue;; esac
    if [[ ! -e "$v/$name" ]]; then ln -s "$src" "$v/$name"; fi
done
for name in solana_squared_l1 finality kernel_bounty pool5_payword_leg.semstate masp_leg.semstate masp_wrap.semstate; do
    test -e "$p/$name"
    if [[ ! -e "$d/$name" ]]; then ln -s "$p/$name" "$d/$name"; fi
done
test ! -e "$v/trjitt-evidence"
test -s "$d/solana_squared_root.semstate"
sha256sum "$v"/*/verifier.desc "$v/keys.txt" "$d"/*.semstate "$q"/* > "$r/candidate.sha256"
sha256sum -c "$r/installed.sha256"

export SSQ_PAIR_ROOT="$r" SSQ_L1_DIR="$d/solana_squared_l1"
export SOLANA_SQUARED_LAST_PROOF_SO="$q/last_proof_span.so"
if [[ "$mode" == node ]]; then
    LAST_PROOF_ROOM="$q" DSIG_PIN=0 cargo test --locked -p solana-squared-node --test paid_pair_live -- \
        --ignored --exact paid_pair_through_node --nocapture --test-threads=1
else
    DSIG_PIN=0 cargo test --locked -p solana-squared-runtime --test sbpf_pair_custody_span -- \
        --ignored --exact paid_pair_settles_in_one_custody_span --nocapture --test-threads=1
fi
sha256sum -c "$r/installed.sha256"
sha256sum --quiet -c "$r/candidate.sha256"
