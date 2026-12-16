#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case ${1:---check} in --check|--write) ;; *) echo 'use --check or --write' >&2; exit 2;; esac
v=+leanprover/lean4:v4.37.0-rc2
out="$PWD/build"
mkdir -p "$out"
export LEAN_PATH="$out"
objects=()
build() {
  local dir=$1 name=$2
  (cd "$dir" && lean "$v" -j2 -o "$out/$name.olean" -c "$out/$name.c" "$name.lean")
  leanc "$v" -O1 -c "$out/$name.c" -o "$out/$name.o"
  objects+=("$out/$name.o")
}
for m in ExitLiquidity RecoveryRights; do build ../docs/notes "$m"; done
for m in Core Lease Resources Projection Delivery Main; do build . "$m"; done
leanc "$v" -O1 -o "$out/activity" "${objects[@]}"
"$out/activity" emit > "$out/lease_program.py"
"$out/activity" report
"$out/activity" paths > "$out/paths"
target=../dreggference/web/ops/lease_program.py
if [[ ${1:-} != --write ]]; then cmp "$target" "$out/lease_program.py"; fi
for m in Safety Recovery Handoff; do lean "$v" -j2 -o "$out/$m.olean" "$m.lean"; done
lean "$v" -j2 Audit.lean > "$out/axioms"
python3 - "$out/axioms" <<'PY'
from pathlib import Path
import re
import sys
checks = re.findall(r'^#print axioms (\S+)', Path("Audit.lean").read_text(), re.M)
audit = Path(sys.argv[1]).read_text()
for name in checks:
    result = re.search(r"'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", audit)
    if not result or set((result[1] or '').replace(',', ' ').split()) - {'Classical.choice', 'Quot.sound', 'propext'}:
        sys.exit("unexpected or missing proof dependencies for " + name)
print(f"Checked {len(checks)} theorem dependencies.")
PY
python3 reflect.py "$out/lease_program.py" > "$out/Artifact.lean"
(cd "$out" && lean "$v" -j2 Artifact.lean)
if [[ ${1:-} == --write ]]; then cp "$out/lease_program.py" "$target"; fi
cmp "$target" "$out/lease_program.py"
echo "Rechecked delivered table entries, labels, observation map and budgets."
