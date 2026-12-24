#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# zolean-genesis.sh OUTDIR: write the environment roots and goal hashes that receivers of .zolean proofs pin
# (panzk/lean/ZoleanGenesisEmit.lean), and have two kernels that share no code with ours check the environments they
# commit to: con-ron in the mode its soundness theorem covers, and nanoda. Neither may meet an axiom. If one refuses,
# this fails and scripts/emit-all installs nothing. Run from panzk/lean after `lake build zolean-genesis-emit`.
set -euo pipefail
out=$1
mkdir -p "$out"
lake env .lake/build/bin/zolean-genesis-emit "$out"
bin=$(lake env lean --print-prefix)/bin
cfg=$(mktemp "$out/nanoda.XXXXXX")
trap 'rm -f "$cfg"' EXIT
n=0
for f in "$out"/zolean_genesis_*.ndjson; do
  if grep -q '"axiom"' "$f"; then echo "$f declares an axiom" >&2; exit 1; fi
  "$bin/con-ron" --verified --jobs=4 "$f"
  printf '{"export_file_path":"%s","permitted_axioms":[],"unpermitted_axiom_hard_error":true,"num_threads":4}' "$f" > "$cfg"
  "$bin/nanoda_bin" "$cfg"
  n=$((n + 1))
done
[ "$n" -gt 0 ]
echo "$n environments accepted by con-ron and nanoda"
