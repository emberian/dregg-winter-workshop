export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:$PATH
#TIMING
export PATH=$HOME/.cargo/bin:$PATH
set -e
cd ~/hfhss-df; git fetch -q origin; git checkout -q 9855543; test "$(git rev-parse --short HEAD)" = 9855543 || { echo "checkout failed"; exit 1; }; cd crates/dark-pouw
O=/tmp/dfstudy; rm -rf $O; mkdir -p $O; S=$O/summary.txt; : > $S
CARGO_BUILD_JOBS=12 SWARM_MEM_MAX=32G swarm-build cargo test -q --release --bin bonsai27b_full_layer0_3proc pcgcorr::tests > $O/unit.log 2>&1 && echo "unit: ok" >> $S || echo "unit: FAILED" >> $S
grep -E "test result|panicked" $O/unit.log >> $S
RUSTFLAGS="-C target-cpu=native" SWARM_MEM_MAX=48G swarm-build cargo build -q --release --bin bonsai27b_full_layer0_3proc
set +e
B=./target/release/bonsai27b_full_layer0_3proc
run() { # name tokens args...
  name=$1; t=$2; shift 2
  /usr/bin/time -v $B --mode a --t $t --threads 4 "$@" --json $O/$name.json > $O/$name.log 2> $O/$name.time
  echo "$name rc=$? :: $(grep -m1 -E '== mode a: wall' $O/$name.log) :: $(grep -m1 'Maximum resident' $O/$name.time)" >> $S
}
used() { python3 -c "import json,sys; c=json.load(open(sys.argv[1]))['modes'][0]['custodians'][0]; print(','.join(map(str,c['masks_used'])))" $1; }
run dealer_t2 2 --spline-dual
run free_t2 2 --dealer-free
BONSAI3P_MASK_PREFILL=$(used $O/free_t2.json) run free_t2_pre 2 --dealer-free
run dealer_t8 8 --spline-dual
run free_t8 8 --dealer-free
BONSAI3P_MASK_PREFILL=$(used $O/free_t8.json) run free_t8_pre 8 --dealer-free
# 1 ms one-way latency per message: preprocessed dealer-free (online delay only, the preprocessing is before input)
# against the dealer arm with every message delayed (its dealing happens inline)
BONSAI3P_MASK_PREFILL=$(used $O/free_t8.json) BONSAI3P_DELAY_ONLINE_US=1000 run free_t8_pre_don 8 --dealer-free
BONSAI3P_DELAY_ONLINE_US=1000 BONSAI3P_DELAY_OFFLINE_US=1000 run dealer_t8_dboth 8 --spline-dual
cat $S
