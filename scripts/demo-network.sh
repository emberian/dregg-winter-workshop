#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# A demo of a release on one Linux machine: a Solana of its own, a proof-settled network of five producers, and the site, from a release bundle, in about five minutes.
# Nothing public is read or written, and no key of the machine's owner is used.
#
#   scripts/demo-network.sh up     --bundle DIR --dir DIR [--port 14800] [--rpc-port 8899] [--solana-bin DIR] [--web DIR] [--name TEXT]
#   scripts/demo-network.sh status --dir DIR
#   scripts/demo-network.sh down   --dir DIR [--erase]
#
# The bundle is a release's: bin/solana-squared, programs/, artifacts/, web/, node/, pw/ and tree/scripts/stage-helius-devnet.sh, which does the work here as it does on Devnet.
# --web is another build of the page over the same node and modules. The site is at http://127.0.0.1:<port + 147>. To look at it from another machine, forward that port and the RPC's:
#   ssh -N -L 4393:127.0.0.1:14947 -L 8899:127.0.0.1:8899 HOST      and open http://localhost:4393 (a passkey needs a name: localhost, and not 127.0.0.1)
# It wants a systemd user session that stays (`loginctl enable-linger`), and solana-test-validator (Agave 4.x) on PATH or in --solana-bin. Walk it with dreggference/web/scripts/first-visit.mjs.
set -euo pipefail
umask 077

die() { echo "demo-network: $*" >&2; exit 1; }
say() { echo "$(date +%T) $*"; }
usage() { sed -n '3,16s/^# \{0,1\}//p' "$0"; exit "${1:-2}"; }

CMD="${1:-}"; [[ $# -gt 0 ]] && shift
BUNDLE="" DIR="" PORT=14800 RPC_PORT=8899 SOLANA_BIN="" WEB="" NAME="Solana² demo" ERASE=0
while [[ $# -gt 0 ]]; do case "$1" in
  --bundle) BUNDLE="$2"; shift 2 ;; --dir) DIR="$2"; shift 2 ;; --port) PORT="$2"; shift 2 ;; --rpc-port) RPC_PORT="$2"; shift 2 ;;
  --solana-bin) SOLANA_BIN="$2"; shift 2 ;; --web) WEB="$2"; shift 2 ;; --name) NAME="$2"; shift 2 ;; --erase) ERASE=1; shift ;;
  *) usage ;;
esac; done
case "$CMD" in up|status|down) ;; -h|--help|help) usage 0 ;; *) usage ;; esac
[[ -n "$DIR" ]] || die "name the demo's directory with --dir"
DIR="$(realpath -m "$DIR")"; SET="$DIR/demo.settings"
export XDG_RUNTIME_DIR="${XDG_RUNTIME_DIR:-/run/user/$(id -u)}"
# The units of a user are one namespace: a second demo is a second user's.
CHAIN=ssq-demo-solana
units() { systemctl --user list-units 'ssqnew-*' "$CHAIN.service" --plain --no-legend --state=active | awk '{print $1}'; }

if [[ "$CMD" != up ]]; then
  [[ -r "$SET" ]] || die "no demo in $DIR"
  # shellcheck disable=SC1090
  source "$SET"
fi

status() {
  local s; s="$(curl -fsS -m 10 "http://127.0.0.1:$((PORT + 147))/node/status")" || die "the site does not answer at http://127.0.0.1:$((PORT + 147))"
  python3 -I -c 'import json, sys
s = json.load(sys.stdin)["ok"]; v = s["vault"]
print("build", s["build"][:12], "settled by", s["settled_by"], "| certified", s["certified_seq"], "settled", (s["l1_seq"] or 0) - 1, "| solvent", v["solvent"], "frozen", v["frozen"])
sys.exit(v["frozen"] or not v["solvent"] or s["settled_by"] != "proof")' <<< "$s"
}

down() {
  systemctl --user stop 'ssqnew-*' "$CHAIN.service" 2>/dev/null || true
  local left; left="$(units | wc -l)"; [[ "$left" == 0 ]] || die "$left units still run"
  # The chain is in the directory, and the network means nothing without it: both or neither.
  if [[ "$ERASE" == 1 ]]; then rm -rf "$DIR/chain" "$DIR/deploy" "$DIR/logs" "$DIR/tmp" "$DIR/operator.env" "$SET"; say "stopped and erased"; else say "stopped"; fi
}

up() {
  [[ -n "$BUNDLE" ]] || die "name the release bundle with --bundle"
  BUNDLE="$(realpath "$BUNDLE")"; local need stage="$BUNDLE/tree/scripts/stage-helius-devnet.sh"
  for need in bin/solana-squared programs/solana_squared_sbf.so programs/dsig_solana_sbf.so programs/trampoline.so artifacts/sem_vm/solana_squared_l1 web/index.html node/bin/node pw/node_modules tree/scripts/stage-helius-devnet.sh; do
    [[ -e "$BUNDLE/$need" ]] || die "the bundle lacks $need"
  done
  [[ -z "$SOLANA_BIN" ]] || export PATH="$SOLANA_BIN:$PATH"
  command -v solana-test-validator > /dev/null || die "no solana-test-validator: name its directory with --solana-bin"
  systemctl --user show-environment > /dev/null 2>&1 || die "no systemd user session: loginctl enable-linger $(id -un), and log in again"
  [[ ! -e "$SET" ]] || die "there is a demo in $DIR: take it down with --erase first"
  [[ -z "$(units)" ]] || die "this user runs a staged network already: $(units | head -n 1)"
  [[ "$PORT" =~ ^[0-9]{4,5}$ && "$RPC_PORT" =~ ^[0-9]{4,5}$ ]] || die "ports are numbers"
  local p; for p in "$RPC_PORT" "$PORT" $((PORT + 1)) $((PORT + 2)) $((PORT + 147)) $((PORT + 190)); do
    ! (exec 3<> "/dev/tcp/127.0.0.1/$p") 2>/dev/null || die "something listens on 127.0.0.1:$p: choose another --port or --rpc-port"
  done
  mkdir -p "$DIR"/{logs,tmp,deploy/keys}; chmod 755 "$DIR"
  local rev; rev="$(sed -n 's/^commit \([0-9a-f]\{9\}\).*/\1/p' "$BUNDLE/SOURCE" 2>/dev/null | head -n 1)"; rev="${rev:-release}"
  printf 'BUNDLE=%q\nPORT=%q\nRPC_PORT=%q\nREV=%q\n' "$BUNDLE" "$PORT" "$RPC_PORT" "$rev" > "$SET"
  export TMPDIR="$DIR/tmp"
  local rpc="http://127.0.0.1:$RPC_PORT" funder="$DIR/deploy/keys/funder.json" net="$DIR/deploy/net-$rev" bin="$DIR/deploy/bin/$rev/solana-squared"

  say "a Solana of its own at $rpc"
  solana-keygen new -s --no-bip39-passphrase -o "$funder" > /dev/null
  systemctl --user reset-failed "$CHAIN.service" 2>/dev/null || true
  systemd-run --user -q --unit "$CHAIN" -p Restart=no "$(command -v solana-test-validator)" --quiet --ledger "$DIR/chain" --mint "$(solana-keygen pubkey "$funder")" --rpc-port "$RPC_PORT" --limit-ledger-size 50000000
  for ((p = 0; ; p++)); do ! solana -u "$rpc" slot > /dev/null 2>&1 || break; [[ $p -lt 60 ]] || die "the validator does not answer: journalctl --user -u $CHAIN"; sleep 1; done

  mkdir -p "$DIR/deploy/bin/$rev" "$DIR/deploy/web"; cp "$BUNDLE/bin/solana-squared" "$bin"; cp -r "${WEB:-$BUNDLE/web}" "$DIR/deploy/web/$rev"; chmod -R a+rX "$DIR/deploy/web"
  # Producers in turn on demand, one slot of L1 to each of the ledger's: a visitor's act is in a batch at once, and nothing is made while nobody comes.
  {
    printf '%s=%q\n' SSQ_DEPLOY_DIR "$DIR/deploy" SSQ_REV "$rev" SSQ_WEB_TAG "$rev" SSQ_BUNDLE "$BUNDLE" SSQ_NETWORK_NAME "$NAME" SSQ_VAULT checks \
      SSQ_CHECKS_SO "$BUNDLE/programs/solana_squared_sbf.so" DSIG_SOLANA_SBF_SO "$BUNDLE/programs/dsig_solana_sbf.so" SOLANA_SQUARED_TRAMPOLINE_SO "$BUNDLE/programs/trampoline.so" \
      VAULT_NODE_SO "$BUNDLE/programs/vault_node.so" SOLANA_SQUARED_STAKE_SO "$BUNDLE/programs/stake.so" SSQ_L1_DIR "$BUNDLE/artifacts/sem_vm/solana_squared_l1" SSQ_FLOOR_DIR "$BUNDLE/artifacts" \
      SSQ_USE_GPU 0 SSQ_LOTTERY_ONLY 0 SSQ_SLOT_LEN 1 SSQ_PRODUCER_HOURS 18 SSQ_BASE_PORT "$PORT" SSQ_READY_SECONDS 900 SSQ_BEHIND_PROXIES 127.0.0.1 \
      SSQ_STAGE_BIND_ADDR "127.0.0.1:$((PORT + 147))" SSQ_STAGE_FAUCET_ADDR "127.0.0.1:$((PORT + 190))" SSQ_STAGE_EXPLORER_ADDR "127.0.0.1:$((PORT + 192))" SSQ_STAGE_ONION_GW_ADDR "127.0.0.1:$((PORT + 195))" \
      SSQ_PUBLIC_FAUCET_ADDR "127.0.0.1:$((PORT + 1190))" SSQ_PUBLIC_EXPLORER_ADDR "127.0.0.1:$((PORT + 1192))" SSQ_PUBLIC_BIND_ADDR "127.0.0.1:$((PORT + 1147))" SSQ_PUBLIC_URL "http://127.0.0.1:$((PORT + 1147))/node" \
      SOLANA_SQUARED_L1_RPC_URL "$rpc" SSQ_L1_RPC_PUBLIC "$rpc" HELIUS_API_KEY_FILE /nonexistent SSQ_FUNDER_KEY "$funder" SOLANA_BIN_DIR "$(dirname "$(command -v solana)")" \
      PLAYWRIGHT_NODE_MODULES "$BUNDLE/pw/node_modules" SSQ_NODE "$BUNDLE/node/bin/node" SSQ_TELL_CMD "cat >> $DIR/logs/trouble.txt"
  } > "$DIR/operator.env"

  local s t; for s in network program bootstrap up stage journey maker; do
    t=$SECONDS; if ! bash "$stage" --env-file "$DIR/operator.env" --execute-stage "$s" > "$DIR/logs/$s.log" 2>&1; then tail -n 6 "$DIR/logs/$s.log" >&2; die "$s failed: $DIR/logs/$s.log"; fi
    say "$s in $((SECONDS - t)) s"
  done

  # A visitor who is to deposit needs more on Solana than a deposit leaves there (its fee, its record's rent, the least of an address: some 0.0034 SOL). The purse is the validator's mint.
  local faucet; faucet="$(python3 -I - "$net/keys/faucet.key" <<'P'
import subprocess, sys
s = bytes.fromhex(open(sys.argv[1]).read().strip()[:64])
k = subprocess.check_output(["openssl", "pkey", "-inform", "DER", "-pubout", "-outform", "DER"], input=bytes.fromhex("302e020100300506032b657004220420") + s)[-32:]
a, n, o = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz", int.from_bytes(k, "big"), ""
while n: n, r = divmod(n, 58); o = a[r] + o
print("1" * (32 - len(k.lstrip(b"\0"))) + o)
P
)"
  solana -u "$rpc" -k "$funder" transfer --allow-unfunded-recipient "$faucet" 5000 > /dev/null
  systemctl --user stop ssqnew-faucet; systemctl --user reset-failed ssqnew-faucet 2>/dev/null || true
  systemd-run --user -q --unit ssqnew-faucet -p Restart=always -p RestartSec=2 -p EnvironmentFile="$net/node.env" "$bin" faucet --network "$net/network.toml" --key-file "$net/keys/faucet.key" \
    --ledger "$net/faucet-paid.txt" --bind-addr "127.0.0.1:$((PORT + 190))" --here 200000000 --above 200000000 --daily 5000
  sleep 2; systemctl --user -q is-active ssqnew-faucet || die "the faucet does not run: journalctl --user -u ssqnew-faucet"
  status; say "the site is at http://127.0.0.1:$((PORT + 147))"
}
"$CMD"
