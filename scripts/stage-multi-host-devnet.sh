#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Put the nodes of a Solana² network on several machines, so that any one of them can be lost for good with its disk.
# docs/guide/multi-host-ha.md is the runbook. scripts/stage-helius-devnet.sh makes the network, its programs and its vault
# (network, program, bootstrap). This one takes over where that one would run `up`.
#
# Nothing here touches another machine without --execute-stage but to look, and nothing makes or ends one.
set -euo pipefail
umask 077

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
EXECUTE=0
HOSTS="${SSQ_HOSTS:-}"
NET_DIR="${SSQ_NET_DIR:-}"
BIN="${SOLANA_SQUARED_BIN:-}"
SEND="${SSQ_SEND_BIN:-}"
OUT="${SSQ_ROLLOUT_DIR:-}"
PRODUCERS="${SSQ_PRODUCERS:-30,25,20,15,10}"
PROVERS="${SSQ_PROVERS:-2}"
RELAYS="${SSQ_RELAYS:-2}"
SSH_OPTS=(-o BatchMode=yes -o ConnectTimeout=10 -o ServerAliveInterval=15 -o ServerAliveCountMax=3)

usage() {
  cat <<'EOF'
Usage: scripts/stage-multi-host-devnet.sh [OPTIONS] <subcommand>

  example    Write a sample six-machine hosts.toml to standard output.
  check      (default) Whether the machines in --hosts carry a network of --producers and --provers, and what is
             left when each place is lost. Reads one file. No network has to be made yet.
  prepare    The same for the network in --net-dir, and write its units, configurations and rollout.sh to --out.
             Everything stays on this machine.
  disks      Ask each machine what its nodes' directories are on. It ends badly for one that keeps nothing.
  rollout    Send the nodes to their machines and start them, one after another: disks first, then the relays and
             nodes. Needs --execute-stage. `rollout NAME...` sends only those.
  status     Ask each node, on its own machine, whether it is ready.
  rows       Ask each seat for its rows of the newest batch that all have, and count the stake of those that give
             them: whether the batch could be made again if the heaviest machine were lost now.

Options:
  --hosts FILE       The machines (`scripts/stage-multi-host-devnet.sh example > hosts.toml` writes a template).
  --net-dir DIR      What `keygen` made: cluster.toml, network.toml, keys/.
  --bin FILE         `solana-squared` of the release, for this machine.
  --send FILE        The one that goes to the machines, where theirs is another system. Without it that of --bin.
  --out DIR          Default: NET_DIR/rollout.
  --producers CSV    Stakes, for `check` (default 30,25,20,15,10).
  --provers N        Provers, for `check` (default 2).
  --no-relays        For `check`: a network that keygen makes with --relays 0.
  --execute-stage    Do what `rollout` says it would.
EOF
}
die() { printf 'error: %s\n' "$*" >&2; exit 1; }
note() { printf '[multi-host] %s\n' "$*"; }

SUBCMD=""
NAMES=()
while (( $# )); do
  case "$1" in
    --hosts|--net-dir|--bin|--send|--out|--producers|--provers)
      (( $# >= 2 )) || die "$1 needs a value"
      case "$1" in
        --hosts) HOSTS="$2" ;; --net-dir) NET_DIR="$2" ;; --bin) BIN="$2" ;; --send) SEND="$2" ;;
        --out) OUT="$2" ;; --producers) PRODUCERS="$2" ;; --provers) PROVERS="$2" ;;
      esac
      shift 2 ;;
    --no-relays) RELAYS=0; shift ;;
    --execute-stage) EXECUTE=1; shift ;;
    --dry-run) EXECUTE=0; shift ;;
    -h|--help|help) usage; exit 0 ;;
    -*) die "unknown option $1" ;;
    *) if [[ -z "$SUBCMD" ]]; then SUBCMD="$1"; else NAMES+=("$1"); fi; shift ;;
  esac
done
SUBCMD="${SUBCMD:-check}"
(( ${#NAMES[@]} == 0 )) || [[ "$SUBCMD" == rollout ]] || die "$SUBCMD takes no names"
if [[ -n "$NET_DIR" ]]; then
  [[ -d "$NET_DIR" ]] || die "no such directory: $NET_DIR"
  NET_DIR="$(cd -- "$NET_DIR" && pwd)"
fi
OUT="${OUT:-${NET_DIR:+$NET_DIR/rollout}}"

need_bin() {
  [[ -n "$HOSTS" && -r "$HOSTS" ]] || die "name the machines: --hosts FILE (`scripts/stage-multi-host-devnet.sh example` writes one)"
  [[ -n "$BIN" && -x "$BIN" ]] || die "name the release's program for this machine: --bin FILE"
}
need_out() { [[ -n "$OUT" && -s "$OUT/cluster-inventory.json" ]] || die "nothing is prepared: run prepare first"; }

cmd_example() {
  cat <<'EXAMPLE_EOF'
# SPDX-License-Identifier: AGPL-3.0-or-later
# Machines of a network of five producers with stakes 30,25,20,15,10, two provers and two relays.
#   scripts/stage-multi-host-devnet.sh --bin solana-squared --hosts hosts.toml check
# Copy it, and put your own machines in. docs/guide/multi-host-ha.md says what each line is for.

[[hosts]]
ssh_host = "ssq-a"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "10.77.0.1"
operator = "us"
site = "home"
gpu = true
runs = ["seat-0", "prover-0"]

[[hosts]]
ssh_host = "ssq-b"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "10.77.0.2"
operator = "us"
site = "falkenstein"
runs = ["seat-1", "light-client"]

[[hosts]]
ssh_host = "ssq-c"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "10.77.0.3"
operator = "us"
site = "helsinki"
runs = ["seat-2", "prover-1"]

[[hosts]]
ssh_host = "ssq-d"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "10.77.0.4"
operator = "us"
site = "ashburn"
runs = ["seat-3", "seat-4", "watchtower"]

# The relays are other people's, or they hide nothing.
[[hosts]]
ssh_host = "relay-one"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "203.0.113.10"
operator = "somebody else"
runs = ["relay-first"]

[[hosts]]
ssh_host = "relay-two"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "203.0.113.20"
operator = "a third person"
runs = ["relay-second"]
EXAMPLE_EOF
}

cmd_check() {
  need_bin
  local args=(place --hosts "$HOSTS" --producers "$PRODUCERS" --provers "$PROVERS")
  [[ "$RELAYS" != 0 ]] || args+=(--no-relays)
  "$BIN" "${args[@]}"
}

cmd_prepare() {
  need_bin
  [[ -n "$NET_DIR" && -s "$NET_DIR/cluster.toml" ]] || die "no cluster.toml in --net-dir: make the network first (scripts/stage-helius-devnet.sh network)"
  local send="${SEND:-$BIN}"
  [[ -s "$send" ]] || die "no program at $send"
  mkdir -p "$OUT"
  # What was prepared before is no answer to what is asked now: an empty inventory is none.
  : > "$OUT/cluster-inventory.json"
  "$BIN" place --hosts "$HOSTS" --manifest "$NET_DIR/cluster.toml" --out "$OUT/cluster.toml" --binary "$send"
  "$BIN" deploy-systemd --manifest "$OUT/cluster.toml" --out-dir "$OUT" > /dev/null
  bash -n "$OUT/rollout.sh"
  note "ready to send: $OUT/rollout.sh. Its keys come from $NET_DIR/keys, to each machine those of its own nodes"
}

# A line for each node: name, role, member, ssh target, directory, address of /ready.
nodes() {
  python3 -I -c 'import json, sys
for n in json.load(open(sys.argv[1]))["nodes"]:
    m = n["member_index"]
    print(n["name"], n["role"], "-" if m is None else m, n["ssh"], n["remote_dir"], n["ready"], sep="\t")' "$OUT/cluster-inventory.json"
}
on() { local target="$1"; shift; ssh -n "${SSH_OPTS[@]}" "$target" "$@"; }

# What a directory is on, by the nearest one above it that is there. The last word is `ok`, or why nothing is safe there.
DISK='d=@DIR@; while [ ! -d "$d" ]; do d=$(dirname "$d"); done
set -- $(findmnt -n -o SOURCE,FSTYPE,OPTIONS -T "$d")
why=ok
case "$2" in
  tmpfs|ramfs|overlay) why="$2 is gone with the machine" ;;
  zfs) [ "$(zfs get -H -o value sync "$1" 2>/dev/null)" != disabled ] || why="sync=disabled: ZFS says that it wrote what it did not" ;;
  ext3|ext4|xfs|btrfs) case ",$3," in *,nobarrier,*|*,barrier=0,*) why="no write barriers: a power cut loses what was called written" ;; esac ;;
  *) why="$2 is not known here to keep what fsync says it has" ;;
esac
echo "$1 $2 $why"'

cmd_disks() {
  need_out
  local name role member target dir ready said bad=0
  while IFS=$'\t' read -r name role member target dir ready; do
    said="$(on "$target" "${DISK/@DIR@/$dir}")" || { note "$name  $target does not answer"; bad=1; continue; }
    note "$name  $target:$dir  $said"
    [[ "$said" == *" ok" ]] || bad=1
  done < <(nodes)
  (( bad == 0 )) || die "a member signs when its rows are on the disk. Where the disk keeps nothing, its signature is worth nothing after a power cut"
}

cmd_rollout() {
  need_out
  [[ -n "$NET_DIR" ]] || die "--net-dir has the keys"
  if (( ! EXECUTE )); then
    note "without --execute-stage nothing is sent. It would run:"
    printf '  KEYS_DIR=%q %q' "$NET_DIR/keys" "$OUT/rollout.sh"
    if (( ${#NAMES[@]} )); then printf ' %q' "${NAMES[@]}"; fi
    printf '\n'
    # From the script itself, so in its order and with the relays.
    awk -F"'" '/^deploy(_relay)? /{ printf "  %-14s %s:%s\n", $2, $4, $6 }' "$OUT/rollout.sh"
    return
  fi
  cmd_disks
  KEYS_DIR="$NET_DIR/keys" bash "$OUT/rollout.sh" ${NAMES[@]+"${NAMES[@]}"}
}

cmd_status() {
  need_out
  local name role member target dir ready bad=0
  while IFS=$'\t' read -r name role member target dir ready; do
    if on "$target" "curl -fsS --max-time 12 '$ready' > /dev/null"; then note "$name  ready"; else note "$name  NOT READY on $target"; bad=1; fi
  done < <(nodes)
  (( bad == 0 )) || die "not every node is ready"
}

cmd_rows() {
  need_out
  local name role member target dir ready newest="" n seq="" has=""
  while IFS=$'\t' read -r name role member target dir ready; do
    [[ "$role" == committee ]] || continue
    n="$(on "$target" "curl -fsS --max-time 12 '${ready%/ready}/status'" 2>/dev/null | python3 -I -c 'import json, sys
s = json.load(sys.stdin)
print(s["l1_seq"] + s["certified_unsettled"] - 1)' 2>/dev/null)" || { note "$name does not say which batches it has"; continue; }
    newest="$n"
    if [[ -z "$seq" ]] || (( n < seq )); then seq="$n"; fi
  done < <(nodes)
  [[ -n "$newest" ]] && (( seq >= 0 )) || die "no seat says that a batch is certified"
  while IFS=$'\t' read -r name role member target dir ready; do
    [[ "$role" == committee ]] || continue
    if on "$target" "curl -fsS --max-time 30 -o /dev/null '${ready%/ready}/da/zoda/$seq/sample'"; then
      note "batch $seq: $name has its rows"
      has+=" $member"
    else
      note "batch $seq: $name gives none"
    fi
  done < <(nodes)
  # shellcheck disable=SC2086
  python3 -I -c 'import json, sys, tomllib
out, seq, has = sys.argv[1], sys.argv[2], {int(i) for i in sys.argv[3:]}
stakes = [p["stake"] for p in tomllib.load(open(out + "/network.toml", "rb"))["producers"]["list"]]
host = {n["member_index"]: n["ssh"] for n in json.load(open(out + "/cluster-inventory.json"))["nodes"] if n["role"] == "committee"}
total, of = sum(stakes), lambda seats: sum(stakes[i] for i in seats)
worst = max(sorted(set(host.values())), key=lambda h: of(i for i in has if host[i] == h))
left = of(i for i in has if host[i] != worst)
print(f"[multi-host] batch {seq}: seats with {of(has) / total:.1%} of the stake have their rows. Without {worst} it is {left / total:.1%}, and more than a third is needed")
sys.exit(0 if 3 * left > total else "error: if that machine were lost now, the batch could not be made again from the rows")' "$OUT" "$seq" $has
}

case "$SUBCMD" in
  example|check|prepare|disks|rollout|status|rows) "cmd_$SUBCMD" ;;
  *) usage >&2; exit 2 ;;
esac
