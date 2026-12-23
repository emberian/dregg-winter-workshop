#!/bin/bash
# usage: audit-run.sh <test filter> [mutant ...]   (no mutant: the unmutated code)
set -o pipefail
filter=$1; shift
run() {
  local m=$1
  echo "=== PK_MUT=${m:-none} filter=$filter"
  if [ -n "$m" ]; then export PK_MUT=$m; else unset PK_MUT; fi
  if [ "$filter" = ALL ]; then fa="--skip tests_audit"; else fa="$filter"; fi
  cargo test --release -p pqtr-mpc --lib -- $fa --nocapture 2>&1 | grep -E "^test .*(FAILED|failed)|^test result|AUDIT|panicked at|^error|^warning: unused|could not compile|running [0-9]+ tests"
  echo "=== exit $? (grep status; see test result line)"
}
if [ $# -eq 0 ]; then run ""; else for m in "$@"; do run "$m"; done; fi
