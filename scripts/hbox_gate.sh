#!/usr/bin/env bash
# Run scripts/fast_gate.sh on hbox against the pushed tree plus the files you changed, in the ONE
# shared warm tree there. Use this instead of building a test tree of your own: a private copy
# costs about 20 GB and a cold build each time, and several lanes were doing that side by side.
#
#   scripts/hbox_gate.sh <lane-name> [--head] [--dry-run] [--run '<command>'] [--as <file> <path>]... [--patch <file>]... [paths you changed ...]
#
# Paths are relative to the repository root, files or directories (name a directory if you
# deleted files in it). With no paths it gates origin/main alone. The gate sees exactly
# origin/main plus those paths, so another lane's half-finished edits in this checkout cannot
# fail it.
#
# When a file you changed also holds another lane's uncommitted hunks, do not copy this script:
#   --as <file> <path>   gate <path> with the contents of <file> (your version of it, kept in
#                        your scratch directory with only your own change)
#   --patch <file>       apply a patch (-p1, as `git diff` writes it) to the exported tree,
#                        after the paths are laid over it
#   --head               gate the committed tree at HEAD instead of origin/main (commits you have
#                        not pushed), plus the paths
#   --dry-run            stage only: print which files the gate would see differently from
#                        origin/main, and stop without taking the lock or touching hbox
#   --run '<command>'    run this one command in the synced tree instead of scripts/fast_gate.sh
#                        (a filtered `cargo test -p <crate> --lib -- <names>`, never a bare suite):
#                        the narrowest test that could refute your change, on the warm target
#
# This is for a measurement, or a question you need answered before you can go on. A commit does not
# wait for it: scripts/integrator.py runs every registered test on origin/main, in a tree of its own.
# One gate runs at a time (xbus lock `hbox-gate`); the source is synced by checksum
# without touching timestamps, so cargo rebuilds only what differs from the last gate.
#
# Shared on hbox: /home/hbox/lanes/dww-shared-gate/{src,target}. Do not build anything else in it,
# and do not delete it. Timings need their own small release build elsewhere; this is not for them.

set -euo pipefail
cd "$(dirname "$0")/.."
LANE=${1:?usage: scripts/hbox_gate.sh <lane-name> [--dry-run] [--as <file> <path>]... [--patch <file>]... [paths ...]}
shift || true
DRY=0; RUN=""; REV=origin/main; PATHS=(); AS_SRC=(); AS_DST=(); PATCHES=()
while [ $# -gt 0 ]; do
  case "$1" in
    --head) REV=HEAD; shift ;;
    --dry-run) DRY=1; shift ;;
    --run) [ $# -ge 2 ] || { echo "hbox_gate: --run needs a command" >&2; exit 2; }
          RUN=$2; shift 2 ;;
    --as) [ $# -ge 3 ] || { echo "hbox_gate: --as needs <file> <path>" >&2; exit 2; }
          AS_SRC+=("$2"); AS_DST+=("$3"); shift 3 ;;
    --patch) [ $# -ge 2 ] || { echo "hbox_gate: --patch needs <file>" >&2; exit 2; }
          PATCHES+=("$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"); shift 2 ;;
    --*) echo "hbox_gate: unknown option $1" >&2; exit 2 ;;
    *) PATHS+=("$1"); shift ;;
  esac
done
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
BASE=$(git rev-parse --short "$REV")
git archive --format=tar "$REV" | tar -x -C "$STAGE"
# The generated artifacts are not in Git (scripts/artifacts.tsv): the gate builds against this
# checkout's, as they are on disk (run scripts/emit-all <job> first for one you changed).
bash scripts/emit-all --stage "$STAGE" > /dev/null
for p in ${PATHS[@]+"${PATHS[@]}"}; do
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
i=0
while [ "$i" -lt "${#AS_SRC[@]}" ]; do
  [ -f "${AS_SRC[$i]}" ] || { echo "hbox_gate: --as: no such file ${AS_SRC[$i]}" >&2; exit 2; }
  mkdir -p "$STAGE/$(dirname "${AS_DST[$i]}")"
  cp -p "${AS_SRC[$i]}" "$STAGE/${AS_DST[$i]}"
  i=$((i + 1))
done
for q in ${PATCHES[@]+"${PATCHES[@]}"}; do
  ( cd "$STAGE" && git apply -p1 --whitespace=nowarn "$q" ) \
    || { echo "hbox_gate: patch does not apply to origin/main plus your paths: $q" >&2; exit 2; }
done
NCHANGED=$(( ${#PATHS[@]} + ${#AS_SRC[@]} + ${#PATCHES[@]} ))

if [ "$DRY" -eq 1 ]; then
  REF=$(mktemp -d "${TMPDIR:-/tmp}/dww-gate-ref.XXXXXX")
  git archive --format=tar "$REV" | tar -x -C "$REF"
  bash scripts/emit-all --stage "$REF" > /dev/null
  echo "hbox_gate (dry run): $REV $BASE; files the gate would see differently:"
  diff -rq "$REF" "$STAGE" | sed -e "s#$REF/##g" -e "s#$STAGE/##g" -e "s#$REF##g" -e "s#$STAGE##g" || true
  rm -rf "$REF"
  exit 0
fi

# One gate at a time. When another lane holds the lock, wait for it (up to HBOX_GATE_WAIT_S seconds,
# default 1800) instead of failing: a refused lock used to end the script with no message.
waited=0
while :; do
  out=$(node "$XBUS" lock "$LANE" hbox-gate --ttl-s 600 2>&1 | head -1) || true
  case "$out" in
    *"LOCKED [hbox-gate]"*) break ;;
  esac
  if [ "$waited" -ge "${HBOX_GATE_WAIT_S:-1800}" ]; then
    echo "hbox_gate: could not take the hbox-gate lock after ${waited}s: $out" >&2; exit 3
  fi
  [ "$waited" -eq 0 ] && echo "hbox_gate: the hbox-gate lock is held ($out); waiting" >&2
  sleep 30; waited=$((waited + 30))
done
# Keeps the lock while the gate runs. Its output is detached so that a caller piping this script
# does not wait on it after the gate ends.
( while sleep 240; do node "$XBUS" lock "$LANE" hbox-gate --ttl-s 600 || true; done ) >/dev/null 2>&1 </dev/null &
RENEW=$!

"${SSH[@]}" "mkdir -p $D/src $D/target"
# The shared target once reached 155 GB of a 455 GB disk in two hours and filled it. 67 GB of that
# was incremental state, which a tree synced from origin/main never reuses and which keeps sccache
# from caching the workspace's own crates; 45 GB was 33 test binaries of 2 GB each, nearly all of
# it full debug information. So: no incremental state, and line tables only (a backtrace still
# names file and line). The gate also refuses to start on a disk that is nearly full.
FREE_GB=$("${SSH[@]}" "df -BG --output=avail / | tail -1 | tr -dc 0-9")
if [ "${FREE_GB:-0}" -lt 30 ]; then
  echo "hbox_gate: hbox / has ${FREE_GB:-?} GB free; not starting a build under 30 GB. Tell ember." >&2
  exit 75
fi
GATE_ENV="CARGO_TARGET_DIR=$D/target RUSTC_WRAPPER=sccache SWARM_MEM_MAX=32G CARGO_INCREMENTAL=0"
for prof in DEV TEST MEASURE; do GATE_ENV="$GATE_ENV CARGO_PROFILE_${prof}_DEBUG=line-tables-only"; done
rsync -rlzc --no-times --delete --exclude /target/ -e "ssh -o ServerAliveInterval=15" "$STAGE/" "hbox:$D/src/"
echo "hbox_gate: $REV $BASE plus $NCHANGED change(s), for $LANE"
rc=0
if [ -n "$RUN" ]; then
  printf '%s\n' "$RUN" | "${SSH[@]}" "cat > $D/run-$LANE.sh"
  "${SSH[@]}" "cd $D/src && $GATE_ENV swarm-build bash $D/run-$LANE.sh" || rc=$?
  exit "$rc"
fi
"${SSH[@]}" "cd $D/src && $GATE_ENV swarm-build bash scripts/fast_gate.sh" || rc=$?
if [ "$rc" -ne 0 ]; then
  mkdir -p target
  scp -q "hbox:$D/src/target/fast-gate.log" target/hbox-fast-gate.log 2>/dev/null \
    && echo "hbox_gate: full log copied to target/hbox-fast-gate.log"
fi
exit "$rc"
