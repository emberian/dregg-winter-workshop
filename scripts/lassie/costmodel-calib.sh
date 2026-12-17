#!/usr/bin/env bash
# The cost model's calibration and thread-scaling runs of the binary-field opening, on the borrowed
# measurement box. Run after scripts/lassie/setup.sh, from the same clone:
#
#   EMBER_PERF_ROOT=/home/fab/ember-perf scripts/lassie/costmodel-calib.sh <cpus> [threads...]
#
#   <cpus>      CPUs to run on, a taskset list ("2" or "2-33" or "0,2,4,6"); the calibration runs on
#               the first, a T-thread run on the first T of the list.
#   [threads]   thread counts of the scaling runs (default: 1 2 4 8 16 32).
#
# What it does, all results under $EMBER_PERF_ROOT/costmodel/<UTC stamp>/:
#   rows.txt     the rows, printed by the Lean chooser (`cost-model best`): 2^20..2^30 bits, rates
#                1/2..1/64 (2^30 up to 1/16), no grinding; 2^24..2^26 at rates 1/2..1/16 with 16 and 24
#                grinding bits. Same rows as Dsig.Cost.Timing.run20261217.
#   calib.tsv    one line per row and stop (setup, commit, open, all): perf stat instructions:u,
#                cycles:u, task-clock of a one-row, one-thread run stopped after that phase
#                (tests/opening_timing.rs, CALIB_STOP), and the harness's own `calib` line. A phase's
#                counts are the difference of two stops; Dsig/Cost/Timing.lean is fitted from them.
#   ops.tsv      field products and Keccak permutations per row and phase (--features opcount).
#   scale.tsv    per thread count and scaling row: the `calib` lines (least of 3 runs) and perf stat
#                totals over all threads.
#   env.txt      box, CPU model, kernel, governor, load, commit.
set -uo pipefail
ROOT=${EMBER_PERF_ROOT:?set EMBER_PERF_ROOT}
CPUS=${1:?usage: costmodel-calib.sh <cpus> [threads...]}; shift
THREADS=${*:-1 2 4 8 16 32}
REPO=$(cd "$(dirname "$0")/../.." && pwd)
export RUSTUP_HOME=$ROOT/rustup CARGO_HOME=$ROOT/cargo ELAN_HOME=$ROOT/elan
export CARGO_TARGET_DIR=$ROOT/target CARGO_INCREMENTAL=0
export PATH=$CARGO_HOME/bin:$ELAN_HOME/bin:$PATH
OUT=$ROOT/costmodel/$(date -u +%Y%m%dT%H%M%SZ)
mkdir -p "$OUT"
say() { printf '%s  %s\n' "$(date -u +%H:%M:%SZ)" "$*" | tee -a "$OUT/run.log"; }

# The CPU list expanded, so the first T CPUs can be taken.
cpulist=()
IFS=, read -ra parts <<< "$CPUS"
for p in "${parts[@]}"; do
  if [[ $p == *-* ]]; then for ((c=${p%-*}; c<=${p#*-}; c++)); do cpulist+=("$c"); done; else cpulist+=("$p"); fi
done
first=${cpulist[0]}
firstn() { local IFS=,; echo "${cpulist[*]:0:$1}"; }

{
  echo "host $(hostname)"; echo "commit $(git -C "$REPO" rev-parse --short HEAD) dirty=$(git -C "$REPO" status --porcelain | wc -l)"
  echo "cpu $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2-)"; echo "kernel $(uname -r)"
  echo "governor $(cat /sys/devices/system/cpu/cpu$first/cpufreq/scaling_governor 2>/dev/null)"
  echo "load $(cut -d' ' -f1-3 /proc/loadavg)"; echo "cpus $CPUS threads $THREADS"
} > "$OUT/env.txt"
say "costmodel calibration into $OUT"

# The rows, from the Lean chooser.
( cd "$REPO/dsig-v2/lean" && lake build cost-model > "$OUT/lake.log" 2>&1 ) || { say "FAILED: lake build cost-model (lake.log)"; exit 1; }
CM=$REPO/dsig-v2/lean/.lake/build/bin/cost-model
{
  for n in 20 24 26 28; do for r in 1 2 3 4 5 6; do "$CM" best "$n" "$n" c "$r" 0; done; done
  for r in 1 2 3 4; do "$CM" best 30 30 c "$r" 0; done
  for r in 1 2 3 4; do "$CM" best 24 26 c "$r" 16 24; done
} | awk -F'\t' '$4 ~ /^binpcs /{print $4}' > "$OUT/rows.txt"
say "rows: $(wc -l < "$OUT/rows.txt")"

# The two harness binaries: timing, and counting (--features opcount).
cd "$REPO" || exit 1
bin() {
  cargo test --locked -p dsig-binfield "$@" --test opening_timing --no-run --message-format=json 2>>"$OUT/build.log" \
    | grep -o '"executable":"[^"]*opening_timing[^"]*"' | tail -1 | cut -d'"' -f4
}
T=$(bin); O=$(bin --features opcount)
[ -x "$T" ] && [ -x "$O" ] || { say "FAILED: harness build (build.log)"; exit 1; }
ARGS=(opening_time_at_the_calibration_rows --ignored --nocapture --test-threads=1)
pstat() { perf stat -x, -e instructions:u,cycles:u,task-clock -o "$OUT/p.csv" "$@"; }
field() { awk -F, -v e="$1" '$3 ~ e {print $1; exit}' "$OUT/p.csv"; }

# Calibration: one thread, one row a process, four stops.
say "calibration on CPU $first"
i=0
while read -r row; do
  i=$((i+1)); echo "$row" > "$OUT/row.txt"
  for stop in setup commit open all; do
    s=$stop; [ "$s" = all ] && s=
    line=$(CALIB_ROWS=$OUT/row.txt CALIB_REPS=1 CALIB_STOP=$s DSIG_THREADS=1 RAYON_NUM_THREADS=1 \
      pstat taskset -c "$first" "$T" "${ARGS[@]}" 2>&1 | grep -P '^calib\t\d')
    printf 'perf\t%s\tstop=%s\tinstructions=%s\tcycles=%s\ttask_ms=%s\t%s\n' "$row" "$stop" \
      "$(field instructions)" "$(field cycles)" "$(field task-clock)" "$line" >> "$OUT/calib.tsv"
  done
done < "$OUT/rows.txt"
say "calibration: $(wc -l < "$OUT/calib.tsv") lines"

# Operation counts (box-independent; any CPU).
CALIB_ROWS=$OUT/rows.txt CALIB_REPS=1 DSIG_THREADS=1 RAYON_NUM_THREADS=1 taskset -c "$first" \
  "$O" "${ARGS[@]}" 2>&1 | grep -P '^ops\t' > "$OUT/ops.tsv"
say "ops: $(wc -l < "$OUT/ops.tsv") lines"

# Thread scaling at rates 1/2, 1/4 and 1/8, 2^26 to 2^30 bits, no grinding.
grep -P 'n=(26|28|30) .*rate=[123] .*pow=0 ' "$OUT/rows.txt" > "$OUT/scale-rows.txt"
for t in $THREADS; do
  [ "$t" -le "${#cpulist[@]}" ] || { say "skip $t threads: only ${#cpulist[@]} CPUs given"; continue; }
  say "scaling: $t threads on CPUs $(firstn "$t")"
  CALIB_ROWS=$OUT/scale-rows.txt CALIB_REPS=3 DSIG_THREADS=$t RAYON_NUM_THREADS=$t \
    pstat taskset -c "$(firstn "$t")" "$T" "${ARGS[@]}" 2>&1 | grep -P '^calib\t\d' \
    | sed "s/^/threads=$t\t/" >> "$OUT/scale.tsv"
  printf 'threads=%s\ttotal\tinstructions=%s\tcycles=%s\ttask_ms=%s\n' "$t" "$(field instructions)" "$(field cycles)" \
    "$(field task-clock)" >> "$OUT/scale.tsv"
done
rm -f "$OUT/p.csv" "$OUT/row.txt"
say "done: $OUT"
