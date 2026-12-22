#!/bin/bash
# build.sh <tag> : convert sources, sync the lane copy to the build host, build both lane sessions
S=<scratch>
tag=$1
for f in $S/src/threshold_mlkem/*.thy; do [ -e "$f" ] && python3 $S/u2i.py "$f" $S/isabelle/threshold_mlkem/$(basename $f); done
for f in $S/src/coupling/*.thy; do [ -e "$f" ] && python3 $S/u2i.py "$f" $S/isabelle/coupling/$(basename $f); done
rsync -a --delete -e "ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3" $S/isabelle/ the build host:/home/the build host/lanes/isa-chain/isabelle/ || exit 1
ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3 the build host 'cd /home/the build host/lanes/isa-chain/isabelle && sed -i "s/Threshold_MLKEM_Release\./IC_Threshold./g" coupling/*.thy && SWARM_MEM_MAX=24G timeout 25m ~/.local/bin/swarm-slot --lane isa-chain /home/the build host/tools/Isabelle2026/Isabelle2026/bin/isabelle build -v -D . -o threads=6 '"$2" > $S/logs/build-$tag.log 2>&1
echo "rc=$?" >> $S/logs/build-$tag.log
grep -n "^\*\*\*\|Finished\|rc=\|FAILED\|Timeout\|waiting" $S/logs/build-$tag.log | cut -c1-600 | head -${3:-120}
ssh -o ServerAliveInterval=15 -o ServerAliveCountMax=3 the build host 'cd /home/the build host/lanes/isa-chain/isabelle && for s in IC_Threshold IC_Coupling; do timeout 120 /home/the build host/tools/Isabelle2026/Isabelle2026/bin/isabelle build_log -H Error $s 2>&1; done' > $S/logs/err-$tag.txt 2>&1
echo "--- distinct error sites:"; grep -n "At command\|^\*\*\* Failed to\|exception\|Inner syntax\|Type unification\|Undefined\|Unknown\|Bad " $S/logs/err-$tag.txt | sort -t: -k2 -u | cut -c1-200 | head -60
