#!/usr/bin/env bash
# Fast gate: the named quick checks that would have caught each red found on 2026-12-11
# (sheetpan broken by a Keccak wire change, nine stale layerless-spine tests, a wrong grant test)
# and since.
# Run it from the repository root after a push, or before one:  scripts/fast_gate.sh
#
# It runs in the working tree, so while other agents are mid-edit a failure may be theirs.
# Every test is named: this is not a crate's whole suite and must not become one. A check
# belongs here if it runs in seconds on a warm tree and guards something another crate imports.
# Not here, because they are heavy: sheetpan's end-to-end tests (about 37 GB; hbox or bb2 only),
# the Lean builds (bb2's shared tree), and `dsig-kats` (about 6 minutes).
#
# Output: one line per check, the full log in target/fast-gate.log, exit 1 if any check failed.

set -u
cd "$(dirname "$0")/.." || exit 2
LOG=target/fast-gate.log
mkdir -p target
: > "$LOG"
fail=0

run() { # name, command...
  local name=$1; shift
  local t0=$SECONDS
  echo "=== $name :: $*" >> "$LOG"
  if "$@" >> "$LOG" 2>&1; then
    printf 'ok    %4ds  %s\n' $((SECONDS - t0)) "$name"
  else
    printf 'FAIL  %4ds  %s\n' $((SECONDS - t0)) "$name"
    fail=1
  fi
}

run "lean spec lock" python3 scripts/check_lean_spec_lock.py --check

run "compile, all targets" cargo check --all-targets \
  -p dsig-field -p dsig-binfield -p dsig-keccak-gkr -p dsig-slab -p dsig-twist -p dsig-agg \
  -p dsig-compress -p dsig-sheetpan -p panzk-zkvm -p dark-pouw

# A dsig-field item used only under one feature broke this crate's default build on 2026-12-12
# (warnings are errors) while every crate above still compiled.
run "compile, qsag-cred without and with cap-fold" bash -c \
  'cargo check -p qsag-cred && cargo check -p qsag-cred --features cap-fold'

run "thread pool" cargo test -p dsig-field --lib -- par::
run "opening, plan table, verifier cases" cargo test -p dsig-binfield --lib -- pcs:: pcs_plan::
run "plan table against Lean" cargo test -p dsig-binfield --test lean_binpcs_plan
run "slab: field rows, links, in-place Keccak, hidden values" cargo test -p dsig-slab --lib -- binext_mul adjacent_link keccak_in_place hidden::
run "slab: word rows, transparent and hiding" cargo test -p dsig-slab --lib -- \
  word_and_co ragged_outer word_ops::tests::the_ word_ops::tests::a_ \
  word_ops::tests::lean_wprg_word_and_mul_codec_roundtrip_and_negative_checks
run "slab end to end" cargo test -p dsig-slab --test slab
run "lattice wrap" cargo test -p dsig-compress --test wrap
# Skipped between Phase F and S3 (2026-12-12, dsig-v2/notes/wire.md 9.3): S3 re-lays sheetpan's
# in-circuit recursive verifier for the word duplex and dual 48B/50B node shapes.
# run "sheetpan: VK build, gadgets, Keccak layers" cargo test -p dsig-sheetpan --lib -- \
#   step_vk_build_and_genesis_witness_check keccak_gkr::tests \
#   all_compact_gadgets_match_ground_truth_verifiers measure_vm_demand
run "sem_vm scenarios" cargo test -p panzk-zkvm --test sem_vm_v2
run "sem_vm field rows" cargo test -p panzk-zkvm --test sem_vm_fields
run "sem_vm ports" cargo test -p panzk-zkvm --test sem_vm_ports
# sem_vm::query_tests and sem_vm::transcript_tests are skipped between Phase F and S2 (2026-12-12,
# dsig-v2/notes/wire.md 9.3): S2 re-emits the verifier program's books for the word duplex and canopy paths.
run "sem_vm library, layerless spine, grant merge" cargo test -p panzk-zkvm --lib -- \
  sem_vm:: perm_chain layerless_spine::tests \
  bushel_host::tests::grant_slices_merge_only_when_exactly_adjacent \
  --skip sem_vm::query_tests --skip sem_vm::transcript_tests
run "passkey: Lean pin, hiding, proof size ceiling" bash -c \
  'cargo test -p dsig-circle-p256 --test lean_concrete_security && cargo test -p panzk-passkey --test hiding && cargo test -p panzk-passkey --test proof_budget'
run "work-ticket chain" cargo test -p dark-pouw --lib -- chain::

if [ "$fail" -ne 0 ]; then
  echo "fast gate: FAILED (see $LOG)"
  exit 1
fi
echo "fast gate: all checks passed"
