#!/bin/bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# A sweep of scenarios (scenario.rs) with the integrator's last test executable, on persvati, with no build. From the Mac:
#
#     sweep.sh start <committee|producers> <first>..<past the last> [threads (8)] [minutes (170)]
#     sweep.sh show  <committee|producers>        how far it is, and what failed, each with the scenario to run again by CHAOS_SCENARIO=<file>
#     sweep.sh stop  <committee|producers>
set -euo pipefail
case ${2:-} in
  committee) t=chaos_netsim;;
  producers) t=samasika_consensus;;
  *) sed -n 3,9p "$0"; exit 2;;
esac
at=persvati dir=mdpool/node-sweep w=${2}
case $1 in
  start)
    range=$3 threads=${4:-8} minutes=${5:-170}
    here=$(mktemp -d ~/claude-tmp/node-sweep.XXXXXX); trap 'rm -r "$here"' EXIT
    # The integrator's machine for the light tests has their executables, and beside them the programs that they put on L1.
    light=$(sed -n 's/.*"ssh": *"\([^"]*\)".*/\1/p' ~/swarm/integrator-light.json 2>/dev/null || true); light=${light:-dregg-forge}
    ssh "$light" "gzip -1 -c \$(ls -t /srv/lanes/dww-integ/batch/target/debug/build/solana-squared-node/*/out/$t-* | grep -v '\\.d\$' | head -1)" > "$here/$t.gz"
    scp -q "$light":/srv/lanes/dww-integ/sbf/current/solana_squared_sbf.so "$here/"
    ssh $at "mkdir -p $dir/tmp; ! kill -0 \$(cat $dir/$w.pid 2>/dev/null || echo x) 2>/dev/null" || { echo "one runs already: $0 stop $w"; exit 1; }
    scp -q "$here"/* "$at:$dir/"
    ssh $at "cd $dir && gunzip -f $t.gz && chmod +x $t && { TMPDIR=\$PWD/tmp SOLANA_SQUARED_SBF_SO=\$PWD/solana_squared_sbf.so CHAOS_SEEDS=$range CHAOS_THREADS=$threads SWARM_MEM_MAX=16G nohup setsid timeout ${minutes}m swarm-build ./$t storm::sweep --ignored --nocapture > $w.log 2>&1 < /dev/null & echo \$! > $w.pid; }"
    echo "started: $range on $at:$dir, log $w.log";;
  show)
    ssh $at "cd $dir && echo \"\$(grep -c '^seed [0-9]*: [A-Za-z]*, [0-9]* steps' $w.log || true) came to rest\"; grep -A1 '^[0-9]* scenarios in\\|^FAILED' $w.log | cut -c1-300; grep '^{\"seed\"' $w.log || true";;
  stop)
    ssh $at "cd $dir && ps -o args= -p \$(cat $w.pid) | grep -q storm::sweep && kill -- -\$(cat $w.pid) && echo stopped";;
  *) sed -n 3,9p "$0"; exit 2;;
esac
