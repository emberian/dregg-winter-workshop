#!/bin/bash
# lane-sealed-runs: release build of the record bench example at ea1652e6 (git archive) + the example file
D=/home/hbox/lanes/dww-lane-sealed-runs
cd $D/src || exit 2
export CARGO_TARGET_DIR=$D/target RUSTFLAGS='-C target-cpu=native' RUSTC_WRAPPER=sccache
SWARM_MEM_MAX=24G swarm-build cargo build --release -p panzk-zktls --example sealed_record_bench 2>&1 | tail -15
echo BUILD_RC=${PIPESTATUS[0]}
