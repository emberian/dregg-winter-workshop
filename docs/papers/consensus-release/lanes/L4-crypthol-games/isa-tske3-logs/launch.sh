#!/bin/bash
# usage: launch.sh <tag> [session] : stage sources under lane-private session names, sync, start a detached build
set -o pipefail
TAG=${1:?tag}; SESS=${2:-TKC_Compose}
SRC=/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle
OUT="/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad/tkc"
R=/home/ember/mdpool/isabelle/work/tske-compose
SSH="ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o ConnectTimeout=15"
REN='s/Threshold_MLKEM_Release\./TKC_Threshold./g; s/Consensus_Coupling\.(Coupled_Release|Dispute|Tendermint_Model|Coupled_ROM|Round_Key)/TKC_Coupling.$1/g; s/MPC_Adaptive\./TKC_Adaptive./g; s/MPC_Active\./TKC_Active./g; s/Release_E2E\./TKC_E2E./g'
mkdir -p "$OUT/stage"
if [ ! -d "$OUT/stage/threshold_mlkem" ]; then
  rsync -a $SRC/threshold_mlkem $SRC/coupling $SRC/mpc_adaptive $SRC/mpc_active $SRC/e2e "$OUT/stage/" || exit 89
  perl -pi -e "$REN" "$OUT"/stage/coupling/*.thy "$OUT"/stage/mpc_adaptive/*.thy "$OUT"/stage/mpc_active/*.thy "$OUT"/stage/e2e/*.thy
fi
rsync -a --delete $SRC/tske_compose "$OUT/stage/" || exit 89
perl -pi -e "$REN" "$OUT"/stage/tske_compose/*.thy
cp "$OUT/ROOT.lane" "$OUT/stage/ROOT"
$SSH persvati-lan "mkdir -p $R/isabelle $R/logs"
rsync -a --delete -e "$SSH" "$OUT/stage/" persvati-lan:$R/isabelle/ || exit 90
[ "$TAG" = sync ] && exit 0
$SSH persvati-lan "cd $R/isabelle && rm -f ../logs/rc-$TAG && SWARM_MEM_MAX=16G nohup setsid timeout 90m bash -c '/home/ember/.local/bin/swarm-build env USER_HOME=/home/ember/mdpool/isabelle/home /home/ember/mdpool/isabelle/Isabelle2026/bin/isabelle build -v -d . -o threads=6 $SESS; echo \$? > $R/logs/rc-$TAG' > $R/logs/build-$TAG.log 2>&1 < /dev/null & echo \$! > $R/logs/job-$TAG.pid; cat $R/logs/job-$TAG.pid"
