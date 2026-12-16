#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p "${1:-build}"
out=$(cd "${1:-build}" && pwd)
export LEAN_PATH="$out"
v=+leanprover/lean4:v4.37.0-rc2
for mod in Disclosure Message Dispatch PolicyHistory Retention; do
    lean "$v" -j2 -o "$out/$mod.olean" -c "$out/$mod.c" "$mod.lean"
    leanc "$v" -O1 -c "$out/$mod.c" -o "$out/$mod.o"
done
(cd ../retention && lean "$v" -j2 -c "$out/Select.c" Select.lean)
leanc "$v" -O1 -o "$out/select" "$out/Select.c" "$out/Retention.o"
leanc "$v" -O1 -o "$out/message" "$out/Message.o" "$out/Disclosure.o"
leanc "$v" -O1 -o "$out/dispatch" "$out/Dispatch.o"
leanc "$v" -O1 -o "$out/policy" "$out/PolicyHistory.o"
