#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-"$PWD/build"}
mkdir -p "$out"
out=$(cd "$out" && pwd)
export LEAN_PATH="$out"
v=+leanprover/lean4:v4.37.0-rc2
build() {
    local dir="$1" m="$2"
    (cd "$dir" && lean "$v" -j2 -o "$out/$m.olean" -c "$out/$m.c" "$m.lean")
    leanc "$v" -O1 -c "$out/$m.c" -o "$out/$m.o"
}
here=$PWD
for m in ExitLiquidity RecoveryRights; do build ../../docs/notes "$m"; done
build "$here" Exit
for m in Explain Disclosure Coordination Portfolio Coverage Remedy Live Finish Main; do build "$here" "$m"; done
leanc "$v" -O1 -o "$out/recovery" "$out/Main.o" "$out/Exit.o" "$out/Explain.o" "$out/Disclosure.o" "$out/Coordination.o" "$out/Portfolio.o" "$out/Coverage.o" "$out/Remedy.o" "$out/Live.o" "$out/Finish.o" "$out/RecoveryRights.o" "$out/ExitLiquidity.o"
