#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Usage: scripts/walk-release.sh BUNDLE EXPECTED_COMMIT NEW_OUTPUT_DIRECTORY [public|private]
# Run inside a scheduled Linux worker with Playwright and the node's compiled
# artifact path. Only the private mount namespace sees the selected programs.
set -euo pipefail
umask 077
[[ ( $# == 3 || $# == 4 ) && $2 =~ ^[0-9a-f]{40}$ ]] || { echo "Expected a bundle, full commit and new results directory" >&2; exit 2; }
mode=${4-public}
case $mode in public|private) ;; *) echo "Unknown walk" >&2; exit 2 ;; esac
src=$(realpath -e "$1")
export SOURCE_COMMIT="$2"
check_pin() {
  local mark
  for mark in COMMIT OF webtree/src/wasm/COMMIT; do
    [[ $(cat "$1/$mark") == "$SOURCE_COMMIT" ]] || { echo "Wrong build in $mark" >&2; return 1; }
  done
}
check_pin "$src"
mkdir "$3"
out=$(realpath -e "$3")
runner=$(realpath -e "$(dirname "$0")")
tmp=$(mktemp -d "$out/.copy-XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
# Publication can advance even while a test is queued. A retired bundle
# must not silently substitute the next build midway through a run.
cp -a --reflink=auto "$src/." "$tmp/"
check_pin "$tmp"
export SOLANA_SQUARED_BIN="$tmp/bin/solana-squared"
export SOLANA_SQUARED_SBF_SO="$tmp/programs/solana_squared_sbf.so"
export DSIG_SOLANA_SBF_SO="$tmp/programs/dsig_solana_sbf.so"
export SSQ_FLOOR_DIR="$tmp/artifacts" SSQ_L1_DIR="$tmp/artifacts/sem_vm/solana_squared_l1"
export WALLET_WASM="$tmp/webtree/src/wasm/wallet.wasm"
unset SOLANA_SQUARED_BATCH_CIRCUIT SOLANA_SQUARED_ESCAPE_CIRCUIT SOLANA_SQUARED_LAST_PROOF_SO LAST_PROOF_ROOM SOLANA_SQUARED_L1_RPC_URL SOLANA_SQUARED_PROVIDER_KEY_FILE SOLANA_SQUARED_STAKE_SO SOLANA_SQUARED_ESCAPE_SO SOLANA_SQUARED_TRAMPOLINE_SO SSQ_VAULT
unset DEMO_ONLY DEMO_SITE DEMO_NODE DEMO_NET_DIR DEMO_L1_FAULT WALK_ALLOWS_UNPROVED
unset WALK_SHOTS DEMO_SHOTS
export TMPDIR="$tmp/tmp"
if [[ $mode == public ]]; then
  export WALK_SHOTS="$tmp/evidence"
else
  export DEMO_ONLY=private
fi
mkdir "$TMPDIR"
cd "$tmp/webtree"
[[ $("$SOLANA_SQUARED_BIN" --version) == "solana-squared $SOURCE_COMMIT" ]]
shopt -s nullglob
wallets=(dist/assets/*wallet*.wasm)
[[ ${#wallets[@]} == 1 ]]
cmp "$WALLET_WASM" "${wallets[0]}"
(cd "$tmp"; sha256sum COMMIT OF bin/solana-squared programs/{solana_squared_sbf,dsig_solana_sbf}.so \
  webtree/dist/index.html webtree/dist/assets/*wallet*.wasm webtree/scripts/{stranger-proof-trade-walk,demo-journeys.test,demo-checks}.mjs scripts/browser-network.mjs) > "$out/inputs.sha256"
echo "Testing $mode on published $SOURCE_COMMIT in $out"
# Keep the normal six-step test, its lost name response and both L1
# controls on the release's own scripts. A match in stdout is insufficient.
unshare -m --propagation private bash -euc '
  target=/w/dww/panzk/crates/panzk-zkvm/artifacts
  mount --bind "$SSQ_FLOOR_DIR" "$target"
  mount -o remount,ro,bind "$target"
  test "$target" -ef "$SSQ_FLOOR_DIR"
  if [[ $1 == private ]]; then
    exec node ../scripts/browser-network.mjs node --test --test-reporter=spec --test-name-pattern="^private:" scripts/demo-journeys.test.mjs
  fi
  exec node ../scripts/browser-network.mjs --markets --faulty-l1 node scripts/stranger-proof-trade-walk.mjs
' _ "$mode" 2>&1 | tee "$out/run.log"
# Keep the public measurements, never the trace of the browser profile.
if [[ $mode == public ]]; then
  mkdir "$out/evidence"
  cp "$WALK_SHOTS/walk.json" "$out/evidence/"
fi
node "$runner/verify-release-walk.mjs" "$out" "$SOURCE_COMMIT" "$mode"
