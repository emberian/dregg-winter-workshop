#!/bin/bash
# usage: launch.sh <tag> [session]  — stage sources under lane-private session names, sync to persvati, start a detached build
set -o pipefail
TAG=${1:?tag}; SESS=${2:-TK2_TSKE}
SRC=/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle
OUT=/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c55-f724-72e3-96cf-5045f8881bd7/scratchpad/tske2
R=/home/ember/mdpool/isabelle/work/isa-tske2
SSH="ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o ConnectTimeout=15"
mkdir -p $OUT/stage
# parents: frozen copy taken once (other lanes edit them); own files: from the lane's work dir
if [ ! -d $OUT/stage/threshold_mlkem ]; then
  rsync -a $SRC/threshold_mlkem $SRC/coupling $OUT/stage/ || exit 89
  perl -pi -e 's/Threshold_MLKEM_Release\./TK2_Threshold./g; s/Consensus_Coupling\.(Coupled_Release|Consensus_Coupling|Tendermint_Model|Dispute|Coupled_ROM)/TK2_Coupling.$1/g' $OUT/stage/coupling/*.thy
fi
rsync -a --delete $OUT/work/tske $OUT/work/lattice $OUT/stage/ || exit 89
perl -pi -e 's/Threshold_MLKEM_Release\./TK2_Threshold./g; s/Consensus_Coupling\.(Coupled_Release|Consensus_Coupling|Tendermint_Model|Dispute|Coupled_ROM)/TK2_Coupling.$1/g; s/Lattice_Assumptions\.(Lattice_Assumptions|Lattice_Hints)/TK2_Lattice.$1/g' $OUT/stage/tske/*.thy $OUT/stage/lattice/*.thy
cp $OUT/work/ROOT.lane $OUT/stage/ROOT
$SSH persvati-lan "mkdir -p $R/isabelle $R/logs"
rsync -a --delete -e "$SSH" $OUT/stage/ persvati-lan:$R/isabelle/ || exit 90
[ "$TAG" = sync ] && exit 0
$SSH persvati-lan "cd $R/isabelle && rm -f ../logs/rc-$TAG && SWARM_MEM_MAX=16G nohup setsid timeout 90m bash -c '/home/ember/.local/bin/swarm-build env USER_HOME=/home/ember/mdpool/isabelle/home /home/ember/mdpool/isabelle/Isabelle2026/bin/isabelle build -v -d . -o threads=6 $SESS; echo \$? > $R/logs/rc-$TAG' > $R/logs/build-$TAG.log 2>&1 < /dev/null & echo \$! > $R/logs/job-$TAG.pid; cat $R/logs/job-$TAG.pid"
