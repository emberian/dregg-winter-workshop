#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Poll only on the machine that receives the smoke-tested bundles. The
# executable WORKER queues one job, waits for it and propagates its status:
#   WORKER immutable-bundle-directory commit new-evidence-directory public|private
# This process never owns a build slot while idle. One append-only result
# per (release, walk), including failed attempts. Use a fresh state directory
# for an intentional repeat after fixing a runner.
set -euo pipefail
umask 077
[[ $# == 4 && $4 =~ ^[0-9]+$ && -x $3 ]] || {
  echo "Usage: watch-release-walks.sh RELEASE_ROOT STATE_DIR WORKER DURATION_SECONDS" >&2
  exit 2
}
releases=$(realpath -e "$1")
mkdir -p "$2"
state=$(realpath -e "$2")
worker=$(realpath -e "$3")
exec 9>"$state/watcher.lock"
flock -n 9 || { echo "Another watcher owns $state" >&2; exit 2; }
end=$((SECONDS + 10#$4))
record() {
  printf '%s\t%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$pin" "$mode" "$1" "$2" | tee -a "$state/results.tsv"
}
inspect() {
  local src pin mode dir result rc
  src=$(realpath -e "$releases/current" 2>/dev/null) || return 0
  [[ -r $src/COMMIT ]] || return 0
  pin=$(cat "$src/COMMIT")
  [[ $pin =~ ^[0-9a-f]{40}$ && $src == "$releases/${pin:0:9}" ]] || {
    echo "Ignoring a release with an inconsistent path or commit" >&2
    return 0
  }
  # A handover may already be running the initially published revision.
  [[ "$pin" != "${RELEASE_WALK_AFTER:-}" ]] || return 0
  for mode in public private; do
    dir="$state/$pin/$mode"
    mkdir -p "$state/$pin"
    [[ ! -e $dir/result ]] || continue
    if ! mkdir "$dir" 2>/dev/null; then
      # No automatic second network on interruption or a lost connection.
      [[ -d $dir ]] || return 1
      echo "interrupted" > "$dir/result"
      record interrupted 2
      continue
    fi
    rc=0
    "$worker" "$src" "$pin" "$dir/evidence" "$mode" >"$dir/worker.log" 2>&1 || rc=$?
    result=failed
    if ((rc == 0)); then
      if [[ -s $dir/evidence/verified.json ]]; then result=passed; else rc=2; fi
    fi
    echo "$result" > "$dir/result"
    record "$result" "$rc"
  done
}
# A duration of zero inspects the current link exactly once.
while :; do
  inspect
  ((SECONDS < end)) || break
  pause=$((end - SECONDS))
  ((pause > 0)) || break
  sleep "$((pause < 300 ? pause : 300))"
done
