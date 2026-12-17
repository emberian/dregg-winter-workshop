#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case ${1:---check} in --check|--write) ;; *) echo 'use --check or --write' >&2; exit 2;; esac
v=+leanprover/lean4:v4.37.0-rc2
out="$PWD/build"
mkdir -p "$out/Dsig/Tactics" "$out/program"
export LEAN_PATH="$out"
src=../dreggference/crates/dreggference-lease/src
target="$src/program/generated.rs"
(cd ../dsig-v2/lean && lean "$v" -j2 -o "$out/Dsig/Tactics/StdAxioms.olean" Dsig/Tactics/StdAxioms.lean)
objects=()
build() {
  local dir=$1 name=$2
  (cd "$dir" && lean "$v" -j2 -o "$out/$name.olean" -c "$out/$name.c" "$name.lean")
  leanc "$v" -O1 -c "$out/$name.c" -o "$out/$name.o"
  objects+=("$out/$name.o")
}
for m in ExitLiquidity RecoveryRights; do build ../docs/notes "$m"; done
for m in Core Native Lease Resources Projection Delivery Main; do build . "$m"; done
leanc "$v" -O1 -o "$out/activity" "${objects[@]}"
"$out/activity" emit > "$out/program/generated.rs"
"$out/activity" report
"$out/activity" paths > "$out/paths"
if [[ ${1:-} != --write ]]; then cmp "$target" "$out/program/generated.rs"; fi
for m in Safety Recovery Handoff Conditional ChargedLease Statement; do lean "$v" -j2 -o "$out/$m.olean" "$m.lean"; done
lean "$v" -j2 Audit.lean
lean "$v" -j2 ConditionalAudit.lean
lean "$v" -j2 ChargedLeaseAudit.lean
lean "$v" -j2 LeaseArguments.lean
lean "$v" -j2 StatementAudit.lean
cp "$src/program.rs" "$out/"
(
  export CARGO_MANIFEST_DIR="$(cd "$src/.." && pwd)"
  export DWW_ACTIVITY_CHECK_DIR="$out"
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
