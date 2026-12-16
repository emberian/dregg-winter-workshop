#!/bin/bash
set -euo pipefail
d=$1
for i in $(seq "$2" "$3"); do
    agave-ledger-tool -l "$d/ledger" accounts --include-sysvars --no-snapshot --halt-at-slot "$i" --output json >"$d/$i.json" 2>"$d/$i.log"
done
