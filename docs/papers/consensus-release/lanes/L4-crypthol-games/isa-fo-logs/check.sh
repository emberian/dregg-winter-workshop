#!/bin/bash
# usage: check.sh <tag> [wait-seconds] [width] [context] [maxlines]
TAG=${1:?tag}; W=${2:-0}
OUT=/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad/fo
R=/home/ember/mdpool/isabelle/work/isa-fo
SSH="ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o ConnectTimeout=15"
$SSH persvati-lan "for i in \$(seq 1 $((W/5+1))); do [ -e $R/logs/rc-$TAG ] && break; sleep 5; done; if [ -e $R/logs/rc-$TAG ]; then echo rc=\$(cat $R/logs/rc-$TAG); else echo RUNNING; fi; cat $R/logs/build-$TAG.log" > $OUT/logs/build-$TAG.log
head -1 $OUT/logs/build-$TAG.log
grep -n -A${4:-12} "^\*\*\*\|Finished\|FAILED\|Timeout" $OUT/logs/build-$TAG.log | grep -v "SQLITE_READONLY\|Isabelle.export" | cut -c1-${3:-400} | head -${5:-120}
