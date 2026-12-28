#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Run on the release receiver. WORKER queues one job through the scheduler,
# waits and returns its exit status. Its arguments are the reserved bundle,
# full pin, new evidence directory and public or private.
# RELEASE_WALK_SCOPE=public schedules just the six-step walk. By default
# both walks run. A narrower scope never completes an unrequested row.
# DURATION_SECONDS bounds discovery. Already scheduled work drains under
# the worker's time limit. Use 0 for a single inspection. RELEASE_WALK_AFTER
# excludes the exact revision already being exercised during a handover.
set -euo pipefail
umask 077
[[ $# == 4 && $4 =~ ^[0-9]+$ && -x $3 ]] || {
  echo "Usage: watch-release-walks.sh RELEASE_ROOT STATE_DIR WORKER DURATION_SECONDS" >&2
  exit 2
}
mkdir -p "$2"
# The supervisor alone owns the lock, including while the worker launches
# processes whose lifetimes may outlast the test.
exec flock -n -o "$2/watcher.lock" node "$(dirname "$0")/watch-release-walks.mjs" "$@"
