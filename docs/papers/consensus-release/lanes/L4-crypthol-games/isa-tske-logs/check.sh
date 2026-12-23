#!/bin/bash
# usage: check.sh <tag> [wait-seconds]  — wait (bounded) for rc file, then print filtered log
TAG=${1:?tag}; W=${2:-0}
OUT=/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c55-f724-72e3-96cf-5045f8881bd7/scratchpad/isa-tske
SSH="ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o ConnectTimeout=15"
$SSH hbox "for i in \$(seq 1 $((W/10+1))); do [ -e /home/hbox/lanes/isa-tske/logs/rc-$TAG ] && break; sleep 10; done; if [ -e /home/hbox/lanes/isa-tske/logs/rc-$TAG ]; then echo rc=\$(cat /home/hbox/lanes/isa-tske/logs/rc-$TAG); else echo RUNNING; grep -c waited /home/hbox/lanes/isa-tske/logs/build-$TAG.log; fi; cat /home/hbox/lanes/isa-tske/logs/build-$TAG.log" > $OUT/build-$TAG.log
head -1 $OUT/build-$TAG.log
grep -v "^swarm-slot\|^  slot-" $OUT/build-$TAG.log | grep -v "SQLITE_READONLY\|Isabelle.export" | grep -n "^\*\*\*\|Finished\|FAILED\|Timeout\|rc=" | cut -c1-${3:-500} | head -80
