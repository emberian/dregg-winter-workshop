#!/usr/bin/env bash
# Sweep the committed Twist argument over trace length, memory size and digit count.
#
#   bench/run-twist-sweep.sh <out.jsonl> "<thread counts>" [max_log_t] [max_log_t_single_thread]
#
# One JSON object per line (see crates/dsig-twist/examples/twist_bench.rs). Run from the
# repository root on an otherwise idle machine. The build enables the host's carryless
# multiply (without it GF(2^64) multiplication is bit-serial and the harness refuses to run).
set -euo pipefail
out=$1
threads_list=${2:-"$(nproc)"}
max_log_t=${3:-22}
max_log_t_single=${4:-20}

export RUSTFLAGS="-C target-cpu=native"
cargo build --release -p dsig-twist --example twist_bench
bin=target/release/examples/twist_bench
: > "$out"
{ nproc; grep -m1 'model name' /proc/cpuinfo || true; git rev-parse HEAD; } >&2

for threads in $threads_list; do
  limit=$max_log_t
  [ "$threads" -gt 1 ] || limit=$max_log_t_single
  for log_t in 16 18 20 22; do
    [ "$log_t" -le "$limit" ] || continue
    # (log_k, d): one-bit digits, then one-hot digits of four or five bits.
    for cfg in "10 10" "10 2" "16 16" "16 4" "20 20" "20 4"; do
      echo "threads=$threads log_t=$log_t cfg=$cfg" >&2
      if DSIG_THREADS=$threads /usr/bin/time -f '{"max_rss_kb":%M}' -o "$out.rss" "$bin" "$log_t" $cfg classical > "$out.line" \
        && [ -s "$out.line" ] && [ -s "$out.rss" ]; then
        paste -d' ' "$out.line" "$out.rss" | sed 's/} {/,/' >> "$out"
      else
        echo "run failed: threads=$threads log_t=$log_t cfg=$cfg" >&2
      fi
    done
  done
done
rm -f "$out.line" "$out.rss"
