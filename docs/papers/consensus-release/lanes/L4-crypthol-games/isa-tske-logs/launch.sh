#!/bin/bash
# usage: launch.sh <tag>  — stage sources under lane-private session names, sync to hbox, start a detached build
set -o pipefail
TAG=${1:?tag}
SRC=/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle
OUT=/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c55-f724-72e3-96cf-5045f8881bd7/scratchpad/isa-tske
SSH="ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o ConnectTimeout=15"
mkdir -p $OUT/stage
rsync -a --delete $SRC/threshold_mlkem $SRC/coupling $SRC/tske $SRC/lattice $OUT/stage/ || exit 89
awk -v RS= -v ORS='\n\n' '/^session (Threshold_MLKEM_Release|Consensus_Coupling|Lattice_Assumptions|TSKE_Release) /' $SRC/ROOT > $OUT/stage/ROOT
# lane-private session names, so that no other lane's build replaces these heaps
perl -pi -e 's/Threshold_MLKEM_Release\./TK_Threshold./g; s/Consensus_Coupling\.(Coupled_Release|Consensus_Coupling|Tendermint_Model|Dispute|Coupled_ROM)/TK_Coupling.$1/g; s/Lattice_Assumptions\.Lattice_Assumptions/TK_Lattice.Lattice_Assumptions/g' $OUT/stage/coupling/*.thy $OUT/stage/tske/*.thy
perl -pi -e 's/^session Threshold_MLKEM_Release in/session TK_Threshold in/; s/= Threshold_MLKEM_Release \+/= TK_Threshold +/; s/^session Consensus_Coupling in/session TK_Coupling in/; s/= Consensus_Coupling \+/= TK_Coupling +/; s/^session Lattice_Assumptions in/session TK_Lattice in/; s/^    Lattice_Assumptions$/    TK_Lattice/ if $insess; $insess = 1 if /^  sessions/; $insess = 0 if /^  theories/; s/^session TSKE_Release in/session TK_TSKE in/' $OUT/stage/ROOT
# the C1 lane's theory in the shared lattice session is not this lane's to build
perl -ni -e 'print unless /^    Lattice_Sampling$/' $OUT/stage/ROOT
$SSH hbox 'mkdir -p /home/hbox/lanes/isa-tske/isabelle /home/hbox/lanes/isa-tske/logs'
rsync -a --delete -e "$SSH" $OUT/stage/ hbox:/home/hbox/lanes/isa-tske/isabelle/ || exit 90
[ "$TAG" = sync ] && exit 0
$SSH hbox "cd /home/hbox/lanes/isa-tske/isabelle && rm -f ../logs/rc-$TAG && nohup setsid timeout 100m bash -c 'SWARM_MEM_MAX=24G ~/.local/bin/swarm-slot --lane isa-tske timeout 20m /home/hbox/tools/Isabelle2026/Isabelle2026/bin/isabelle build -v -d . -o threads=6 TK_TSKE; echo \$? > /home/hbox/lanes/isa-tske/logs/rc-$TAG' > /home/hbox/lanes/isa-tske/logs/build-$TAG.log 2>&1 < /dev/null & echo \$! > /home/hbox/lanes/isa-tske/logs/job-$TAG.pid; cat /home/hbox/lanes/isa-tske/logs/job-$TAG.pid"
