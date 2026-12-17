#!/usr/bin/env bash
# First job on the borrowed measurement box: toolchains, generated artifacts, and the benchmark
# binaries, all inside one directory. Run from a clone of this repository at a pinned commit:
#
#   EMBER_PERF_ROOT=/home/fab/ember-perf JOBS=32 nice -n 10 scripts/lassie/setup.sh
#
# Writes only under $EMBER_PERF_ROOT (rustup, cargo, elan, the cargo target, logs) and inside this
# clone (the artifacts scripts/emit-all installs, ignored by Git). Idempotent: a rerun reuses what
# is there. It measures nothing; it is safe to run while the box is busy.
set -uo pipefail
ROOT=${EMBER_PERF_ROOT:?set EMBER_PERF_ROOT}
JOBS=${JOBS:-32}
REPO=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$ROOT/logs"
export RUSTUP_HOME=$ROOT/rustup CARGO_HOME=$ROOT/cargo ELAN_HOME=$ROOT/elan
export CARGO_TARGET_DIR=$ROOT/target CARGO_BUILD_JOBS=$JOBS CARGO_INCREMENTAL=0
export LAKE_JOBS=$JOBS
export PATH=$CARGO_HOME/bin:$ELAN_HOME/bin:$PATH
say() { printf '%s  %s\n' "$(date -u +%H:%M:%SZ)" "$*" | tee -a "$ROOT/logs/setup.log"; }

say "setup start: repo $(git -C "$REPO" rev-parse --short HEAD), jobs $JOBS"
if ! command -v rustup >/dev/null; then
  curl -sSf https://sh.rustup.rs | sh -s -- -y --no-modify-path --profile minimal --default-toolchain none \
    >>"$ROOT/logs/rustup.log" 2>&1 || { say "FAILED: rustup install (logs/rustup.log)"; exit 1; }
fi
if ! command -v elan >/dev/null; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --no-modify-path --default-toolchain none \
    >>"$ROOT/logs/elan.log" 2>&1 || { say "FAILED: elan install (logs/elan.log)"; exit 1; }
fi
cd "$REPO" || exit 1
say "rust: $(cargo --version 2>&1)"            # rust-toolchain.toml pins and installs the compiler
say "lean: $(cd dsig-v2/lean && lean --version 2>&1 | head -1)"

# Generated artifacts, one family at a time so one family's missing tool (wasm, the Solana SBF
# toolchain) does not stop the others. Each family's log is kept.
# qsag/capfold only, not the qsag family: its two oracle jobs (qsag/pack256-oracle, qsag/external-oracle)
# are declared at 4 GiB and grew past 700 GB on this box on 2026-12-17; nothing measured here reads them.
for fam in dsig qsag/capfold panzk solift dregg consensus; do
  say "emit-all $fam ..."
  if scripts/emit-all -j 8 "$fam" >"$ROOT/logs/emit-${fam//\//-}.log" 2>&1; then say "emit-all $fam: ok"
  else say "emit-all $fam: FAILED jobs (logs/emit-$fam.log): $(grep -c -i 'fail' "$ROOT/logs/emit-${fam//\//-}.log") lines mention failure"; fi
done

# The measuring binaries, built and not run.
for spec in "dsig-binfield" "dsig-slab" "dsig-curves" "dsig-sidecar" "dsig-sheetpan" "panzk-zkvm"; do
  say "cargo test --no-run -p $spec ..."
  if cargo test --locked --no-run -p "$spec" >"$ROOT/logs/build-$spec.log" 2>&1; then say "build $spec: ok"
  else say "build $spec: FAILED (logs/build-$spec.log): $(grep -E '^error|undefined (symbol|reference)|No such file' "$ROOT/logs/build-$spec.log" | sort -u | head -4 | tr '\n' ' ' | cut -c1-400)"; fi
done
say "disk: $(du -sh "$ROOT" 2>/dev/null | cut -f1) under $ROOT"
say "setup done"
