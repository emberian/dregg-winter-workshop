#!/usr/bin/env bash
# The RISC-V end-to-end table: per guest, plan emission, key derivation, witness, prove and receive,
# each timed, with instructions, cycles, peak memory and bytes. Run on persvati, holding the bench
# lock (node ~/.dww-xbus/xbus.mjs lock <you> bench:persvati-iso, from the Mac). Builds nothing.
#
#   RV_BIN=<dir with rv-arx, rv-key and rv-wit> RV_TEST=<measure binary of dsig-slab test rv_key> \
#   RV_ELF=<guest ELF directory> RV_OUT=<work directory> RV_COMMIT=<commit> \
#     scripts/rv_bench.sh [guest ...]            (default: every ELF in RV_ELF)
#   RV_THREADS="1 16"  RV_MODE=transparent|hiding  RV_TARGET=common128  RV_DEST=offchain  RV_TRIALS=3  RV_BJ=<TSV rows to append>
#
# Writes $RV_OUT/rv.tsv, one row per guest and phase:
#   commit system guest threads phase seconds instructions cycles peak_kb bytes status
# `instructions`, `cycles` and `peak_kb` are of the whole process a phase runs in (all its trials):
# rv-arx (plan), rv-key (key), rv-wit (free-words; the private input is $RV_INPUTS/<guest>.bin when there is one), guest_proves (prover-key-load, witness, prove), guest_receives
# (key-load, receive-first, receive); they stand on the process's first row only. `bytes` is the
# proof's on `receive` and the key's on `key-load`. `system` is `ours` or `binary-jolt`; `status` is
# `ok` or the first line of what the failing process said.
set -uo pipefail
: "${RV_BIN:?}" "${RV_TEST:?}" "${RV_ELF:?}" "${RV_OUT:?}" "${RV_COMMIT:?}"
bench=/home/ember/mdpool/trjitt-bench/bin/bench-mode
export RV_MODE=${RV_MODE:-transparent} RV_TARGET=${RV_TARGET:-common128} RV_DEST=${RV_DEST:-offchain} RV_TRIALS=${RV_TRIALS:-3} DSIG_HUGE_PAGES=0
mkdir -p "$RV_OUT"
tsv=$RV_OUT/rv.tsv
printf 'commit\tsystem\tguest\tthreads\tphase\tseconds\tinstructions\tcycles\tpeak_kb\tbytes\tstatus\n' > "$tsv"
guests=("$@")
[ ${#guests[@]} -gt 0 ] || guests=($(ls "$RV_ELF"))

# measured <log prefix> <threads> <command...>: runs it, on isolated core 2 for one thread
measured() {
  local log=$1 thr=$2; shift 2
  local wrap=()
  [ "$thr" = 1 ] && wrap=("$bench" exec --cpu 2 --)
  DSIG_THREADS=$thr RAYON_NUM_THREADS=$thr "${wrap[@]}" /usr/bin/time -v -o "$log.time" \
    perf stat -x, -e instructions:u,cycles:u -o "$log.perf" -- "$@" > "$log.out" 2> "$log.err"
}
count() { awk -F, -v e="$2" '$3 ~ e {print $1; exit}' "$1.perf"; }
peak() { awk -F': ' '/Maximum resident/ {print $2}' "$1.time"; }
wall() { awk '/Elapsed/ {n = split($NF, t, ":"); s = 0; for (i = 1; i <= n; i++) s = 60 * s + t[i]; print s}' "$1.time"; }
row() { printf '%s\tours\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$RV_COMMIT" "$@" >> "$tsv"; }
why() { grep -hv '^\s*$\|^#' "$1.err" "$1.out" | head -1 | tr '\t' ' ' | cut -c1-200; }
sec() { awk -v p="$2" '$1 == "phase" && $2 == p {print $3}' "$1.out"; }

for g in "${guests[@]}"; do
  d=$RV_OUT/$g; mkdir -p "$d"
  extra=(); case $g in fib|fibonacci_u64) extra=(--unroll 37);; esac
  l=$d/plan
  input=-; [ -e "${RV_INPUTS:-}/$g.bin" ] && input=$RV_INPUTS/$g.bin && extra+=(--input "$input")
  if ! measured "$l" 1 "$RV_BIN/rv-arx" whole "$RV_ELF/$g" "$d/plan-dir" "${extra[@]}"; then
    row "$g" 1 plan - - - - - "$(why "$l")"; continue
  fi
  row "$g" 1 plan "$(wall "$l")" "$(count "$l" instructions)" "$(count "$l" cycles)" "$(peak "$l")" - ok
  l=$d/key
  if ! measured "$l" 1 "$RV_BIN/rv-key" "$RV_ELF/$g" "$d/plan-dir" "$d/key-dir"; then
    row "$g" 1 key - - - - - "$(why "$l")"; continue
  fi
  row "$g" 1 key "$(wall "$l")" "$(count "$l" instructions)" "$(count "$l" cycles)" "$(peak "$l")" "$(stat -c %s "$d/key-dir/guest.slcl")" ok
  l=$d/wit
  if ! measured "$l" 1 "$RV_BIN/rv-wit" "$RV_ELF/$g" "$d/plan-dir" "$input" "$d/wit-dir"; then
    row "$g" 1 free-words - - - - - "$(why "$l")"; continue
  fi
  row "$g" 1 free-words "$(wall "$l")" "$(count "$l" instructions)" "$(count "$l" cycles)" "$(peak "$l")" - ok
  for thr in ${RV_THREADS:-1 16}; do
    for side in proves receives; do
      l=$d/$side-t$thr
      if ! RV_KEY=$d/key-dir RV_WIT=$d/wit-dir measured "$l" "$thr" "$RV_TEST" "guest_$side" --exact --ignored --nocapture --test-threads 1; then
        row "$g" "$thr" "$side" - - - - - "$(why "$l")"; break
      fi
      i=$(count "$l" instructions) c=$(count "$l" cycles) k=$(peak "$l")
      while read -r _ phase s; do
        b=-
        [ "$phase" = receive ] && b=$(awk '$1 == "bytes" {print $2}' "$l.out")
        [ "$phase" = key-load ] && b=$(awk '$1 == "bytes" {print $3}' "$l.out")
        row "$g" "$thr" "$phase" "$s" "$i" "$c" "$k" "$b" ok
        i=- c=- k=-
      done < <(grep -o 'phase [a-z-]* [0-9.]*' "$l.out")  # libtest puts the first on its own line's tail
    done
    p=$d/proves-t$thr r=$d/receives-t$thr
    [ -n "$(sec "$r" receive 2>/dev/null)" ] && awk -v g="$g" -v t="$thr" -v plan="$(wall "$d/wit")" -v w="$(sec "$p" witness)" \
      -v pr="$(sec "$p" prove)" -v rc="$(sec "$r" receive)" -v b="$(awk '$1 == "bytes" {print $2}' "$r.out")" \
      'BEGIN {printf "%s, %d thread(s): a run %.3f s = free words %.3f + witness %.3f + prove %.3f; receive %.4f s; proof %d B\n", g, t, plan + w + pr, plan, w, pr, rc, b}'
  done
done
[ -n "${RV_BJ:-}" ] && cat "$RV_BJ" >> "$tsv"
echo "$tsv (load $(cut -d' ' -f1-3 /proc/loadavg))"
