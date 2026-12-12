#!/bin/bash
# lane-sealed-runs, on hbox: time1.sh "<threads list>" "<sizes>" <runs> <mem>
# Waits for the 1-minute load to read under 1.5 (at most 10 minutes) before each size and prints it.
D=/home/hbox/lanes/dww-lane-sealed-runs
threads=$1; sizes=$2; runs=${3:-3}; mem=${4:-48G}
for th in $threads; do
  for n in ${sizes//,/ }; do
    for w in $(seq 1 60); do l=$(cut -d' ' -f1 /proc/loadavg); awk "BEGIN{exit !($l < 1.5)}" && break; sleep 10; done
    echo "LOAD threads=$th pt=$n loadavg=$(cut -d' ' -f1-3 /proc/loadavg)"
    DSIG_THREADS=$th SEALED_SIZES=$n SEALED_RUNS=$runs SEALED_PROFILE=128 SWARM_MEM_MAX=$mem \
      /usr/bin/time -f "RSS threads=$th pt=$n maxrss_kb=%M wall_s=%e" swarm-build $D/target/release/examples/sealed_record_bench 2>&1 | grep -E '^(SHAPE|RUN|RSS)|panicked|Killed|error'
  done
done
echo TIMING-DONE
