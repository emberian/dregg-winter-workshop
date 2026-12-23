#!/bin/bash
# usage: check.sh <tag> [wait-seconds] [width] [context] [lines]
TAG=${1:?tag}; W=${2:-0}
OUT="/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad/tkc"
R=/home/ember/mdpool/isabelle/work/tske-compose
SSH="ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o ConnectTimeout=15"
$SSH persvati-lan "for i in \$(seq 1 $((W/10+1))); do [ -e $R/logs/rc-$TAG ] && break; sleep 10; done; if [ -e $R/logs/rc-$TAG ]; then echo rc=\$(cat $R/logs/rc-$TAG); else echo RUNNING; fi; cat $R/logs/build-$TAG.log" > "$OUT/build-$TAG.log"
head -1 "$OUT/build-$TAG.log"
grep -n -A${4:-14} "^\*\*\*\|Finished\|FAILED\|Timeout\|Running" "$OUT/build-$TAG.log" | grep -v "SQLITE_READONLY\|Isabelle.export" | cut -c1-${3:-420} | head -${5:-110}
