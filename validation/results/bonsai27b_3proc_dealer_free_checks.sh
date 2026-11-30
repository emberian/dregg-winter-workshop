export PATH=$HOME/.cargo/bin:$HOME/.elan/bin:$PATH
set -e
cd ~/hfhss-df && git fetch -q origin && git checkout -q 2f3cda4 && cd crates/dark-pouw
O=/tmp/dfchecks; rm -rf $O; mkdir -p $O; S=$O/summary.txt; : > $S
CARGO_BUILD_JOBS=8 RAYON_NUM_THREADS=4 SWARM_MEM_MAX=32G swarm-build cargo test -q --release --bin bonsai27b_full_layer0_3proc pcgcorr::tests > $O/unit.log 2>&1 && echo "unit: ok" >> $S || echo "unit: FAILED" >> $S
grep -E "^test |test result|panicked" $O/unit.log | head -20 >> $S
RUSTFLAGS="-C target-cpu=native" SWARM_MEM_MAX=48G swarm-build cargo build -q --release --bin bonsai27b_full_layer0_3proc
set +e
run() {
  name=$1; shift
  timeout 1500 ./target/release/bonsai27b_full_layer0_3proc --mode a --t 2 --threads 4 --dealer-free "$@" --json $O/$name.json > $O/$name.log 2>&1
  rc=$?
  echo "$name rc=$rc fired=$(grep -c TAMPER $O/$name.log) completed=$(grep -c '== mode a: wall' $O/$name.log) :: $(grep -m1 -E '== mode a: wall' $O/$name.log) :: $(grep -m1 -E 'assertion|rejected|failed' $O/$name.log | cut -c1-170)" >> $S
}
run honest
run oracle_new --deviate pcg_oracle:1:range,dual
run oracle_old --deviate pcg_oracle:1:range,dual,pcg_verify
run rush_new --deviate pcg_rush:1:range,dual
run rush_old --deviate pcg_rush:1:range,dual,pcg_order
run dfbit_new --deviate dfbit_pair:1
run dfbit_weak --deviate dfbit_pair:1:mac,range,dual
run trunc_dual_refused --trunc-dual
run handoff_new --deviate pcg_handoff:0
run reshare_new --deviate pcg_reshare:1
run desync_new --deviate pcg_desync:1
cat $S
cd ~/hfhss-df/lean && SWARM_MEM_MAX=24G swarm-build lake build Hfhss.AuditAxioms > $O/lean.txt 2>&1; tail -3 $O/lean.txt >> $S; tail -3 $O/lean.txt
