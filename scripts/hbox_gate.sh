#!/usr/bin/env bash
# Run scripts/fast_gate.sh on hbox against the pushed tree plus the files you changed, in the ONE
# shared warm tree there. Use this instead of building a test tree of your own: a private copy
# costs about 20 GB and a cold build each time, and several lanes were doing that side by side.
#
#   scripts/hbox_gate.sh <lane-name> [paths you changed ...]
#
# Paths are relative to the repository root, files or directories (name a directory if you
# deleted files in it). With no paths it gates origin/main alone. The gate sees exactly
# origin/main plus those paths, so another lane's half-finished edits in this checkout cannot
# fail it. One gate runs at a time (xbus lock `hbox-gate`); the source is synced by checksum
# without touching timestamps, so cargo rebuilds only what differs from the last gate.
#
# Shared on hbox: /home/hbox/lanes/dww-shared-gate/{src,target}. Do not build anything else in it,
# and do not delete it. Timings need their own small release build elsewhere; this is not for them.

set -euo pipefail
cd "$(dirname "$0")/.."
LANE=${1:?usage: scripts/hbox_gate.sh <lane-name> [paths you changed ...]}
shift || true
D=/home/hbox/lanes/dww-shared-gate
XBUS="$HOME/.dww-xbus/xbus.mjs"
SSH=(ssh -o ConnectTimeout=10 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 hbox)

STAGE=$(mktemp -d "${TMPDIR:-/tmp}/dww-gate.XXXXXX")
RENEW=""
cleanup() {
  [ -n "$RENEW" ] && kill "$RENEW" 2>/dev/null || true
  rm -rf "$STAGE"
  node "$XBUS" release "$LANE" hbox-gate >/dev/null 2>&1 || true
}
trap cleanup EXIT

git fetch -q origin
BASE=$(git rev-parse --short origin/main)
git archive --format=tar origin/main | tar -x -C "$STAGE"
for p in "$@"; do
  if [ -d "$p" ]; then
    mkdir -p "$STAGE/$p"
    rsync -a --delete --exclude target/ --exclude .lake/ "$p/" "$STAGE/$p/"
  elif [ -f "$p" ]; then
    mkdir -p "$STAGE/$(dirname "$p")"
    cp -p "$p" "$STAGE/$p"
  else
    rm -rf "${STAGE:?}/$p"   # a path you removed
  fi
done

out=$(node "$XBUS" lock "$LANE" hbox-gate --ttl-s 600 2>&1 | head -1)
case "$out" in
  *"LOCKED [hbox-gate]"*) ;;
  *) echo "hbox_gate: could not take the hbox-gate lock: $out" >&2; exit 3 ;;
esac
# Keeps the lock while the gate runs. Its output is detached so that a caller piping this script
# does not wait on it after the gate ends.
( while sleep 240; do node "$XBUS" lock "$LANE" hbox-gate --ttl-s 600 || true; done ) >/dev/null 2>&1 </dev/null &
RENEW=$!

"${SSH[@]}" "mkdir -p $D/src $D/target"
rsync -rlzc --no-times --delete --exclude /target/ -e "ssh -o ServerAliveInterval=15" "$STAGE/" "hbox:$D/src/"
echo "hbox_gate: origin/main $BASE plus $# path(s), for $LANE"
rc=0
"${SSH[@]}" "cd $D/src && CARGO_TARGET_DIR=$D/target RUSTC_WRAPPER=sccache SWARM_MEM_MAX=32G swarm-build bash scripts/fast_gate.sh" || rc=$?
if [ "$rc" -ne 0 ]; then
  mkdir -p target
  scp -q "hbox:$D/src/target/fast-gate.log" target/hbox-fast-gate.log 2>/dev/null \
    && echo "hbox_gate: full log copied to target/hbox-fast-gate.log"
fi
exit "$rc"
