#!/bin/bash
# Runs every line of the job file $1 (output json, then clen_train.py arguments), $2 at a time, each in its own
# memory-capped scope at nice 15 with its own PID file (<out>.pid). A job whose output json is non-empty is
# skipped. driver.pid holds the PID of xargs itself (the driver execs it). Stop everything: kill $(cat driver.pid)
# first, so no new job starts, then kill $(cat pauser.pid) and each <out>.pid.
#
# PAUSE=HHMM-HHMM (UTC) stops running jobs with SIGSTOP inside that window and holds new ones until it ends,
# for a box whose nightly needs it quiet.
cd "$(dirname "$0")"
echo $$ > driver.pid   # same PID after the exec below
export THREADS=${THREADS:-4}
in_window() {
  [ -z "$PAUSE" ] && return 1
  local now=$(date -u +%H%M) a=${PAUSE%-*} b=${PAUSE#*-}
  [ "$now" \> "$a" ] || [ "$now" = "$a" ] || return 1
  [ "$now" \< "$b" ]
}
export -f in_window
if [ -n "$PAUSE" ]; then
  ( while sleep 20; do
      sig=CONT; in_window && sig=STOP
      for p in */*.pid; do j=${p%.pid}.json; [ -s "$j" ] || kill -$sig "$(cat "$p")" 2>/dev/null; done
    done ) &
  echo $! > pauser.pid
fi
run() {
  set -- $1; out=$1; shift
  [ -s "$out" ] && exit 0
  while in_window; do sleep 30; done
  systemd-run --scope --quiet -p MemoryMax=3G -p MemorySwapMax=0 nice -n 15 \
    .venv/bin/python clen_train.py --threads "$THREADS" --out "$out" "$@" > "${out%.json}.log" 2>&1 &
  echo $! > "${out%.json}.pid"; wait $!
}
export -f run
exec xargs -P "${2:-3}" -I{} bash -c 'run "$@"' _ {} < "$1"
