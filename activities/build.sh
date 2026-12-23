#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case ${1:---check} in --check|--write) ;; *) echo 'use --check or --write' >&2; exit 2;; esac
out="$PWD/build"
mkdir -p "$out/program"
src=../dreggference/crates/dreggference-lease/src
target="$src/program/generated.rs"
settlement=../panzk/crates/solana-squared-node/src/l1_settlement.rs
# Every activity module, its audits and the `activity` compiler, from this Lake project.
lake build ActivityAudit activity
bin=.lake/build/bin/activity
"$bin" emit > "$out/program/generated.rs"
"$bin" report
"$bin" paths > "$out/paths"
# The check below reads the settlement where its crate has it.
if [[ ${1:-} == --write ]]; then "$bin" emit-settlement > "$settlement"; else "$bin" emit-settlement | cmp "$settlement" -; fi
if [[ ${1:-} != --write ]]; then cmp "$target" "$out/program/generated.rs"; fi
cp "$src/program.rs" "$out/"
(
  export CARGO_MANIFEST_DIR="$(cd "$src/.." && pwd)"
  export DWW_ACTIVITY_CHECK_DIR="$out"
  # This project first: its Main is not the only one on the path.
  LEAN_PATH=$PWD/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)
  export LEAN_PATH
  cd "$out"
  rustc --edition=2021 --test -Dwarnings program.rs -o check-rust
  ./check-rust --nocapture
)
if [[ ${1:-} == --write ]]; then
  mkdir -p "$src/program"
  cp "$out/program/generated.rs" "$target"
fi
cmp "$target" "$out/program/generated.rs"
echo "Lean rechecked native Rust call trees, labels, budgets and capacity boundaries."
