#!/bin/bash
# usage: launch.sh <tag> <session>  — stage sources under lane-private session names, sync to persvati, start a detached build
set -o pipefail
TAG=${1:?tag}; SESS=${2:?session}
SRC=/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle
OUT=/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad/fo
R=/home/ember/mdpool/isabelle/work/isa-fo
SSH="ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o ConnectTimeout=15"
REN='s/Threshold_MLKEM_Release\./FOL_Threshold./g; s/Consensus_Coupling\.(Coupled_Release|Consensus_Coupling|Tendermint_Model|Dispute|Coupled_ROM)/FOL_Coupling.$1/g; s/Lattice_Assumptions\.(Lattice_Assumptions|Lattice_Hints)/FOL_Lattice.$1/g; s/TSKE_Release\.(TSKE_KEM|TSKE_Release)/FOL_TSKEBase.$1/g; s/FO_Transform\.FO_Transform/FOL_FO.FO_Transform/g'
if [ ! -d $OUT/stage/threshold_mlkem ]; then
  rsync -a $SRC/threshold_mlkem $SRC/coupling $SRC/lattice $SRC/tske $OUT/stage/ || exit 89
  perl -pi -e "$REN" $OUT/stage/coupling/*.thy $OUT/stage/tske/*.thy $OUT/stage/lattice/*.thy
fi
mkdir -p $OUT/stage/fo $OUT/stage/cca
cp $OUT/work/fo/*.thy $OUT/stage/fo/ 2>/dev/null
rm -f $OUT/stage/cca/*.thy; cp $OUT/work/tske/*.thy $OUT/stage/cca/ 2>/dev/null
mkdir -p $OUT/stage/tske_cca; rm -f $OUT/stage/tske_cca/*.thy; cp $OUT/work/tske/*.thy $OUT/work/chain/*.thy $OUT/stage/tske_cca/; perl -pi -e "$REN" $OUT/stage/tske_cca/*.thy
mkdir -p $OUT/stage/chain; cp $OUT/work/chain/*.thy $OUT/stage/chain/ 2>/dev/null
perl -pi -e "$REN; s/^  imports TSKE_CCA /  imports FOL_CCA.TSKE_CCA /" $OUT/stage/chain/*.thy 2>/dev/null
perl -pi -e "$REN" $OUT/stage/fo/*.thy $OUT/stage/cca/*.thy 2>/dev/null
cp $OUT/${ROOTF:-ROOT.lane} $OUT/stage/ROOT
$SSH persvati-lan "mkdir -p $R/isabelle $R/logs"
rsync -a --delete -e "$SSH" $OUT/stage/ persvati-lan:$R/isabelle/ || exit 90
[ "$TAG" = sync ] && exit 0
timeout 40 $SSH persvati-lan "cd $R/isabelle || exit 1; rm -f ../logs/rc-$TAG; SWARM_MEM_MAX=16G nohup setsid timeout 90m bash -c '/home/ember/.local/bin/swarm-build env USER_HOME=/home/ember/mdpool/isabelle/home /home/ember/mdpool/isabelle/Isabelle2026/bin/isabelle build -v -d . -o threads=6 $SESS; echo \$? > $R/logs/rc-$TAG' > $R/logs/build-$TAG.log 2>&1 < /dev/null & echo \$! > $R/logs/job-$TAG.pid; cat $R/logs/job-$TAG.pid"
