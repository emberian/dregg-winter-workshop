#!/bin/bash
# usage: launch.sh <tag> <sessions...> : sync the stage to persvati and start a detached build (private heap store, real session names)
set -o pipefail
TAG=${1:?tag}; shift; SESS="$*"
S=/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad/te
R=/home/ember/mdpool/isabelle/work/tske-e2e
SSH="ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o ConnectTimeout=15"
rsync -a --delete -e "$SSH" $S/snap/ persvati-lan:$R/isabelle/ || exit 90
[ "$TAG" = sync ] && exit 0
timeout 40 $SSH persvati-lan "cd $R/isabelle || exit 1; rm -f ../logs/rc-$TAG; SWARM_MEM_MAX=16G nohup setsid timeout 120m bash -c '/home/ember/.local/bin/swarm-build env USER_HOME=$R/home /home/ember/mdpool/isabelle/Isabelle2026/bin/isabelle build -v -d . -o threads=6 $SESS; echo \$? > $R/logs/rc-$TAG' > $R/logs/build-$TAG.log 2>&1 < /dev/null & echo \$! > $R/logs/job-$TAG.pid; cat $R/logs/job-$TAG.pid"
