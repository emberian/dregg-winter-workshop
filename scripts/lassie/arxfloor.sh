#!/usr/bin/env bash
# arxfloor on the borrowed measurement box: the batched hash floor (ArxCo for BLAKE3 and SHA-256,
# KeccakCo for Keccak-f) before and after the opening's first-stage change (05eb10a06), its thread
# scaling, hiding mode, the WordAndCo scaling bench, and Flock and Plonky3's STARK at the same
# thread counts. Run after scripts/lassie/setup.sh, from a clone at a pinned commit:
#
#   EMBER_PERF_ROOT=/home/fab/ember-perf scripts/lassie/arxfloor.sh [CPUS] [THREADS] [BEFORE]
#
#   CPUS     CPUs in the order threads take them (default 0-31,64-95: one socket's cores, then
#            their SMT siblings; every run here moves gigabytes, so the default stays on one socket)
#   THREADS  thread counts, comma separated (default 1,2,4,8,16,32,64); 1 runs pinned to the first CPU
#   BEFORE   the commit measured as "before" (default 05eb10a06~1)
#
# Time bound: about 3 hours on a 2 x 32-core EPYC (builds about 30 minutes; each floor run is under
# 2 minutes at one thread; Flock and Plonky3 about 20 minutes). Every run has its own `timeout`.
#
# Writes only under $EMBER_PERF_ROOT: arxfloor/src-before (a `git archive` of BEFORE with this
# clone's generated artifacts staged in), arxfloor/target-before, arxfloor/p3 and arxfloor/p3-target
# (Plonky3 0d803737, the revision this repository's Cargo.lock pins: copied from cargo's git
# checkout of it, which `cargo fetch --locked` makes; fetched from https://github.com/Plonky3/Plonky3
# only when that checkout is missing), and results/arxfloor/<stamp>/: one TSV per run
# (`<run>.tsv`: a header and one row), the run's raw log and its `perf stat` output.
#
# Nothing here assumes a CPU feature: our binaries choose their kernels at run time; Plonky3 is
# built with `-C target-cpu=native` as its benchmarks are. The CPU model and flags are recorded.
set -uo pipefail
ROOT=${EMBER_PERF_ROOT:?set EMBER_PERF_ROOT}
CPUS=${1:-0-31,64-95}
THREADS=${2:-1,2,4,8,16,32,64}
BEFORE=${3:-05eb10a06~1}
REPO=$(cd "$(dirname "$0")/../.." && pwd)
export RUSTUP_HOME=$ROOT/rustup CARGO_HOME=$ROOT/cargo ELAN_HOME=$ROOT/elan
export CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=${JOBS:-32}
export PATH=$CARGO_HOME/bin:$ELAN_HOME/bin:$PATH
W=$ROOT/arxfloor
STAMP=$(date -u +%Y%m%dT%H%M%SZ)
OUT=$ROOT/results/arxfloor/$STAMP
mkdir -p "$W" "$OUT"
say() { printf '%s  %s\n' "$(date -u +%H:%M:%SZ)" "$*" | tee -a "$OUT/arxfloor.log"; }

# The CPU list expanded in order, so that N threads take its first N entries.
expand() {
  local part a b
  for part in ${1//,/ }; do
    if [[ $part == *-* ]]; then a=${part%-*}; b=${part#*-}; seq "$a" "$b"; else echo "$part"; fi
  done
}
mapfile -t CPU_ORDER < <(expand "$CPUS")
cpus_for() { local n=$1; local IFS=,; echo "${CPU_ORDER[*]:0:$n}"; }
HAVE_PERF=0
perf stat -e instructions:u,cycles:u true >/dev/null 2>&1 && HAVE_PERF=1

{
  echo "repo $(git -C "$REPO" rev-parse HEAD) before $(git -C "$REPO" rev-parse "$BEFORE")"
  echo "cpu $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2-)"
  echo "flags $(grep -m1 '^flags' /proc/cpuinfo | grep -o 'avx[^ ]*\|gfni\|vpclmulqdq\|pclmulqdq\|sha_ni' | sort -u | tr '\n' ' ')"
  echo "nproc $(nproc) cpus $CPUS threads $THREADS perf $HAVE_PERF"
  lscpu 2>/dev/null | grep -E 'Socket|NUMA node[0-9]|Thread\(s\)|Core\(s\)'
} > "$OUT/machine.txt"
say "arxfloor start: $(head -1 "$OUT/machine.txt")"

# --- builds ---------------------------------------------------------------------------------------
bench_bin() {   # <source dir> <target dir> <test name> [cargo args]: prints the test executable
  local src=$1 tgt=$2 test=$3; shift 3
  (cd "$src" && CARGO_TARGET_DIR=$tgt cargo test --locked -p dsig-slab --test "$test" --no-run "$@" 2>&1) \
    | tee -a "$OUT/build.log" | sed -n "s/.*Executable tests\/$test.rs (\(.*\))/\1/p" | tail -1
}
say "build after ($(git -C "$REPO" rev-parse --short HEAD))"
AFTER_FLOOR=$(bench_bin "$REPO" "$ROOT/target" arx_floor_bench)
AFTER_SLAB=$(bench_bin "$REPO" "$ROOT/target" slab_floor_bench)
say "build before ($BEFORE)"
rm -rf "$W/src-before" && mkdir -p "$W/src-before"
git -C "$REPO" archive "$BEFORE" | tar -xf - -C "$W/src-before"
(cd "$REPO" && scripts/emit-all --stage "$W/src-before" dsig >>"$OUT/build.log" 2>&1)
BEFORE_FLOOR=$(bench_bin "$W/src-before" "$W/target-before" arx_floor_bench)
say "binaries: after $AFTER_FLOOR, before $BEFORE_FLOOR, slab $AFTER_SLAB"

say "build Flock and Plonky3 0d803737"
(cd "$REPO" && cargo fetch --locked >>"$OUT/build.log" 2>&1)
P3SRC=$(ls -d "$CARGO_HOME"/git/checkouts/plonky3-*/0d80373 2>/dev/null | head -1)
if [ ! -d "$W/p3" ]; then
  if [ -n "$P3SRC" ]; then cp -r "$P3SRC" "$W/p3"
  else git clone -q https://github.com/Plonky3/Plonky3.git "$W/p3" && git -C "$W/p3" checkout -q 0d803737b681774186cd283b1fd2d8e493655c82; fi
fi
(cd "$W/p3" && CARGO_TARGET_DIR=$W/p3-target RUSTFLAGS="-C target-cpu=native" \
  cargo build --release --features parallel --example prove_hash -p p3-flock \
  && CARGO_TARGET_DIR=$W/p3-target RUSTFLAGS="-C target-cpu=native" \
  cargo build --release --features parallel --example prove_prime_field_31 -p p3-examples) >>"$OUT/build.log" 2>&1 \
  || say "Plonky3 build FAILED (build.log); its runs are skipped"
FLOCK=$W/p3-target/release/examples/prove_hash
P3STARK=$W/p3-target/release/examples/prove_prime_field_31

# --- one run: pinned to the first N CPUs, perf stat around it, one TSV ------------------------------
# run <name> <threads> <log parser> <command...>; the parser turns the log into "key<TAB>value" lines.
run() {
  local name=$1 n=$2 parse=$3; shift 3
  local cpus; cpus=$(cpus_for "$n")
  local log=$OUT/$name.log perf=$OUT/$name.perf
  echo "# $name threads $n cpus $cpus load $(cut -d' ' -f1-3 /proc/loadavg)" > "$log"
  local wrap=(taskset -c "$cpus")
  [ "$HAVE_PERF" = 1 ] && wrap+=(perf stat -e instructions:u,cycles:u -o "$perf")
  timeout 30m env DSIG_THREADS="$n" RAYON_NUM_THREADS="$n" "${wrap[@]}" "$@" >> "$log" 2>&1
  local rc=$?
  {
    printf 'run\tthreads\tcpus\trc\tinstructions\tcycles'
    "$parse" "$log" | cut -f1 | sed 's/^/\t/' | tr -d '\n'; echo
    printf '%s\t%s\t%s\t%s\t%s\t%s' "$name" "$n" "$cpus" "$rc" \
      "$(awk '/instructions/ {gsub(",","",$1); print $1}' "$perf" 2>/dev/null)" \
      "$(awk '/cycles/ {gsub(",","",$1); print $1}' "$perf" 2>/dev/null)"
    "$parse" "$log" | cut -f2 | sed 's/^/\t/' | tr -d '\n'; echo
  } > "$OUT/$name.tsv"
  say "$name: rc $rc $(grep -m1 -E '^floor|^BENCH|k/s' "$log" | cut -c1-160)"
}
# Ours: "floor <prim> 2^n threads T [...] table 2^b bits: X us/instance (...) = witness a + commit b
# + run c + open d us; prove P s, verify V ms, opening B B", one line per primitive.
parse_floor() {
  grep -E '^floor ' "$1" | head -1 | sed -E \
    's/^floor ([a-z0-9]+) 2\^([0-9]+) .*table 2\^([0-9]+) bits: ([0-9.]+) us\/instance.*= witness ([0-9.]+) \+ commit ([0-9.]+) \+ run ([0-9.]+) \+ open ([0-9.]+) us; prove ([0-9.]+) s, verify ([0-9.]+) ms, opening ([0-9]+) B.*/prim\t\1\nlog_n\t\2\ntable_bits\t\3\nus_per_instance\t\4\nwitness_us\t\5\ncommit_us\t\6\nrun_us\t\7\nopen_us\t\8\nprove_s\t\9/'
}
parse_bench() { grep -m1 -E '^BENCH' "$1" | tr ' ' '\n' | grep '=' | sed 's/=/\t/'; }
parse_flock() {
  grep -m1 -E 'ANDs\): witness' "$1" | sed -E \
    's/^([a-z0-9]+) 2\^([0-9]+) .*witness ([0-9.]+[mu]?s), prove ([0-9.]+[mu]?s), total ([0-9.]+[mu]?s), ([0-9]+) k\/s, verify ([0-9.]+[mu]?s), proof ([0-9]+ KiB).*/prim\t\1\nlog_n\t\2\nwitness\t\3\nprove\t\4\ntotal\t\5\nk_per_s\t\6\nverify\t\7\nproof\t\8/'
}
parse_raw() { printf 'tail\t%s\n' "$(grep -vE '^\s*$|^#' "$1" | tail -3 | tr '\t\n' '  ')"; }

FLOOR_ARGS=(arx_floor_batches --exact --include-ignored --nocapture --test-threads=1)
# --- the runs ----------------------------------------------------------------------------------
for n in ${THREADS//,/ }; do
  for which in before after; do
    bin=$BEFORE_FLOOR; [ "$which" = after ] && bin=$AFTER_FLOOR
    [ -x "$bin" ] || { say "no $which floor binary"; continue; }
    for prim in blake3:16 sha256:15 keccak:14; do
      run "floor-$which-${prim%:*}-t$n" "$n" parse_floor env ARX_FLOOR="$prim" ARX_FLOOR_TRIALS=3 "$bin" "${FLOOR_ARGS[@]}"
      run "floor-$which-${prim%:*}-r2-t$n" "$n" parse_floor env ARX_FLOOR="$prim" ARX_FLOOR_RATE=1 ARX_FLOOR_TRIALS=3 "$bin" "${FLOOR_ARGS[@]}"
    done
    run "floor-$which-blake3-hiding-t$n" "$n" parse_floor env ARX_FLOOR=blake3:14 ARX_FLOOR_MODE=hiding ARX_FLOOR_TRIALS=3 "$bin" "${FLOOR_ARGS[@]}"
  done
  [ -x "$AFTER_SLAB" ] && run "wordand-t$n" "$n" parse_bench env SLAB_BENCH_REPS=3 "$AFTER_SLAB" bench_word_and_scaling --exact --include-ignored --nocapture --test-threads=1
  if [ -x "$FLOCK" ]; then
    for item in "blake3 16" "sha256 15" "keccak 14"; do
      run "flock-${item% *}-t$n" "$n" parse_flock "$FLOCK" $item 3
    done
  fi
  if [ -x "$P3STARK" ]; then
    run "p3stark-blake3-t$n" "$n" parse_raw "$P3STARK" --field koala-bear --objective blake3-permutations --log-trace-length 16 \
      --discrete-fourier-transform radix-2-dit-parallel --merkle-hash poseidon2
    run "p3stark-keccak-t$n" "$n" parse_raw "$P3STARK" --field koala-bear --objective keccak-f-permutations --log-trace-length 18 \
      --discrete-fourier-transform radix-2-dit-parallel --merkle-hash poseidon2
  fi
done
say "arxfloor done: $(ls "$OUT"/*.tsv 2>/dev/null | wc -l) runs in $OUT"
