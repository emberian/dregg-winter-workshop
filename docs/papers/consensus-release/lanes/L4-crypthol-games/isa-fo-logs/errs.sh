#!/bin/bash
# usage: errs.sh <session> [width] [maxlines]
SSH="ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o ConnectTimeout=15"
$SSH persvati-lan "cd /home/ember/mdpool/isabelle/work/isa-fo/isabelle && env USER_HOME=/home/ember/mdpool/isabelle/home /home/ember/mdpool/isabelle/Isabelle2026/bin/isabelle build_log -H Error $1 2>&1" > logs/errs-$1.log
grep -v "^$" logs/errs-$1.log | cut -c1-${2:-300} | head -${3:-200}
