#!/usr/bin/env bash
# intmul on the borrowed measurement box: thread scaling of the integer multiplier (IntMulCo,
# dsig-v2/crates/dsig-slab/src/intmul.rs) in the proofs that use it most: one Ed25519 signature
# (dsig-curves tests/ed25519.rs measure_ed25519_proof, two row groups over 2^13 rows) and the
# chains of 32 and 128 multiplications mod 2^255-19 (tests/unit_costs.rs
# measure_field_multiplications, both chains in one run). Run after scripts/lassie/setup.sh, from a
# clone at a pinned commit:
#
#   EMBER_PERF_ROOT=/home/fab/ember-perf scripts/lassie/intmul.sh [CPUS] [THREADS] [REPS]
#
#   CPUS     CPUs in the order threads take them (default 0-31,64-95: one socket's cores, then
#            their SMT siblings, so 64 threads is one socket with SMT)
#   THREADS  thread counts, comma separated (default 1,2,4,8,16,32,64); 1 runs pinned to the first CPU
#   REPS     runs per (proof, thread count) (default 3)
#
# Time bound: builds about 15 minutes after setup.sh (two test binaries in its target); an Ed25519
# run is about 3 s at one thread here on a Zen 5 core with VPCLMULQDQ, so allow 20 s on a core
# without it; the chains about 1 s. All runs together are well under an hour. Every run has its
# own `timeout`.
#
# Writes only under $EMBER_PERF_ROOT: the cargo target of setup.sh and results/intmul/<stamp>/:
# one TSV per run (`<run>.tsv`: a header and one row: run, threads, cpus, rc, instructions:u,
# cycles:u, page faults, the proof's own numbers, then every [slab] trace phase in ms, summed over
# the run: over the coprocessor instances of the Ed25519 proof; over every proof of the chain run,
# both chains and their repetitions), the run's raw log and its `perf stat` output.
#
# Nothing here assumes a CPU feature: the field kernels are chosen at run time (AVX-512 with
# VPCLMULQDQ, else PCLMULQDQ with AVX2). The CPU model and flags are recorded in machine.txt.
set -uo pipefail
ROOT=${EMBER_PERF_ROOT:?set EMBER_PERF_ROOT}
CPUS=${1:-0-31,64-95}
THREADS=${2:-1,2,4,8,16,32,64}
REPS=${3:-3}
REPO=$(cd "$(dirname "$0")/../.." && pwd)
export RUSTUP_HOME=$ROOT/rustup CARGO_HOME=$ROOT/cargo ELAN_HOME=$ROOT/elan
export CARGO_TARGET_DIR=$ROOT/target CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=${JOBS:-32}
export PATH=$CARGO_HOME/bin:$ELAN_HOME/bin:$PATH
STAMP=$(date -u +%Y%m%dT%H%M%SZ)
OUT=$ROOT/results/intmul/$STAMP
mkdir -p "$OUT"
say() { printf '%s  %s\n' "$(date -u +%H:%M:%SZ)" "$*" | tee -a "$OUT/intmul.log"; }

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
perf stat -e instructions:u,cycles:u,page-faults true >/dev/null 2>&1 && HAVE_PERF=1

{
  echo "repo $(git -C "$REPO" rev-parse HEAD)"
  echo "cpu $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2-)"
  echo "flags $(grep -m1 '^flags' /proc/cpuinfo | grep -o 'avx[^ ]*\|gfni\|vpclmulqdq\|pclmulqdq' | sort -u | tr '\n' ' ')"
  echo "nproc $(nproc) cpus $CPUS threads $THREADS reps $REPS perf $HAVE_PERF"
  echo "thp $(cat /sys/kernel/mm/transparent_hugepage/enabled 2>/dev/null)"
  lscpu 2>/dev/null | grep -E 'Socket|NUMA node[0-9]|Thread\(s\)|Core\(s\)'
} > "$OUT/machine.txt"
say "intmul start: $(head -1 "$OUT/machine.txt")"

# --- builds ---------------------------------------------------------------------------------------
test_bin() {   # <test name>: prints the dsig-curves test executable
  (cd "$REPO" && cargo test --locked -p dsig-curves --test "$1" --no-run 2>&1) \
    | tee -a "$OUT/build.log" | sed -n "s/.*Executable tests\/$1.rs (\(.*\))/\1/p" | tail -1
}
say "build ($(git -C "$REPO" rev-parse --short HEAD))"
ED=$(test_bin ed25519)
UC=$(test_bin unit_costs)
say "binaries: ed25519 $ED, unit_costs $UC"
[ -x "$ED" ] && [ -x "$UC" ] || { say "build FAILED (build.log)"; exit 1; }

# The count of event <name> in a `perf stat` output file.
count() { awk -v k="$1" '$0 ~ k {gsub(",","",$1); print $1; exit}' "$2" 2>/dev/null; }

# --- one run: pinned to the first N CPUs, perf stat around it, one TSV ------------------------------
# run <name> <threads> <log parser> <command...>; the parser turns the log into "key<TAB>value" lines.
run() {
  local name=$1 n=$2 parse=$3; shift 3
  local cpus; cpus=$(cpus_for "$n")
  local log=$OUT/$name.log perf=$OUT/$name.perf
  echo "# $name threads $n cpus $cpus load $(cut -d' ' -f1-3 /proc/loadavg)" > "$log"
  local wrap=(taskset -c "$cpus")
  [ "$HAVE_PERF" = 1 ] && wrap+=(perf stat -e instructions:u,cycles:u,page-faults -o "$perf")
  # The tests read their artifacts relative to the crate directory.
  (cd "$REPO/dsig-v2/crates/dsig-curves" && timeout 20m env DSIG_THREADS="$n" DSIG_SLAB_TRACE=1 "${wrap[@]}" "$@") >> "$log" 2>&1
  local rc=$?
  {
    printf 'run\tthreads\tcpus\trc\tinstructions\tcycles\tpage_faults'
    "$parse" "$log" | cut -f1 | sed 's/^/\t/' | tr -d '\n'; echo
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s' "$name" "$n" "$cpus" "$rc" "$(count instructions "$perf")" "$(count cycles "$perf")" "$(count page-faults "$perf")"
    "$parse" "$log" | cut -f2 | sed 's/^/\t/' | tr -d '\n'; echo
  } > "$OUT/$name.tsv"
  say "$name: rc $rc $(grep -m1 -E '^ed25519: prove|multiplication mod' "$log" | cut -c1-160)"
}
# Every "[slab]   12.345 ms  <label>  ..." trace line, summed by label (the label up to its first
# double space, made a column name).
parse_phases() {
  grep -E '^\[slab\] +[0-9.]+ ms  ' "$1" | sed -E 's/^\[slab\] +([0-9.]+) ms  (.*)$/\1\t\2/' \
    | awk -F'\t' '{ split($2, p, "  "); k = p[1]; gsub(/[^A-Za-z0-9]+/, "_", k); sub(/_+$/, "", k);
                    if (!(k in s)) o[++m] = k; s[k] += $1 }
                  END { for (i = 1; i <= m; i++) printf "ms_%s\t%.3f\n", o[i], s[o[i]] }'
}
# "ed25519: prove P s, verify V s, proof B B"
parse_ed() {
  grep -m1 -E '^ed25519: prove' "$1" | sed -E \
    's/^ed25519: prove ([0-9.]+) s, verify ([0-9.]+) s, proof ([0-9]+) B.*/prove_s\t\1\nverify_s\t\2\nproof_bytes\t\3/'
  parse_phases "$1"
}
# "...: n=32: prove P ms, verify V ms, proof B B, table 2^T bits | n=128: ... | marginal per ...:
# prove U us, proof M B | ..."
parse_chain() {
  grep -m1 -E 'multiplication mod 2\^255-19' "$1" | sed -E \
    's/.*n=32: prove ([0-9.]+) ms, verify ([0-9.]+) ms, proof ([0-9]+) B, table 2\^([0-9]+) bits \| n=128: prove ([0-9.]+) ms, verify ([0-9.]+) ms, proof ([0-9]+) B, table 2\^([0-9]+) bits \| marginal per field multiplication: prove ([0-9.-]+) us, proof ([0-9.-]+) B.*/c32_prove_ms\t\1\nc32_verify_ms\t\2\nc32_proof_bytes\t\3\nc32_table_bits\t\4\nc128_prove_ms\t\5\nc128_verify_ms\t\6\nc128_proof_bytes\t\7\nc128_table_bits\t\8\nmarginal_prove_us\t\9/'
  parse_phases "$1"
}

ED_ARGS=(measure_ed25519_proof --exact --include-ignored --nocapture --test-threads=1)
UC_ARGS=(measure_field_multiplications --exact --include-ignored --nocapture --test-threads=1)
# --- the runs ----------------------------------------------------------------------------------
for n in ${THREADS//,/ }; do
  for rep in $(seq 1 "$REPS"); do
    run "ed25519-t$n-r$rep" "$n" parse_ed "$ED" "${ED_ARGS[@]}"
    run "chain-t$n-r$rep" "$n" parse_chain "$UC" "${UC_ARGS[@]}"
  done
done
say "intmul done: $(ls "$OUT"/*.tsv 2>/dev/null | wc -l) runs in $OUT"
