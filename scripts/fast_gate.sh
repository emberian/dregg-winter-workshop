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
# the Lean builds, and Lean's known answers, which the integrator runs (`lean_known_answers` of dsig-piop).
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
run "generated files: declared, ignored, emitted by something" scripts/check-artifacts
run "documentation: links, and names and paths that the tree has" python3 scripts/check_docs.py
run "the files and names that the Manual cites" python3 scripts/check_manual_sources.py
run "the Lean that Rust cites and the Rust that Lean cites" python3 scripts/check_cited_names.py

run "no crate of the workspace has a native build count its field products" bash -c \
  't=$(cargo tree --locked --workspace --target x86_64-unknown-linux-gnu -e features) && ! grep opcount <<< "$t"'
run "compile, all targets" cargo check --all-targets \
  -p dsig-field -p dsig-binfield -p dsig-keccak-gkr -p dsig-slab -p dsig-twist -p dsig-agg \
  -p dsig-compress -p dsig-sheetpan -p panzk-zkvm -p dark-pouw

# A dsig-field item used only under one feature broke this crate's default build on 2026-12-12
# (warnings are errors) while every crate above still compiled.
run "compile, panzk-zkvm without and with cap-fold" bash -c \
  'cargo check -p panzk-zkvm --no-default-features && cargo check -p panzk-zkvm --no-default-features --features cap-fold'
run "ML-DSA against the NIST vectors" cargo test -p dsig-mldsa --lib

# The test-vector features: no other check turns them on, and the verifier's trace stopped compiling
# on 2026-12-18 without one.
run "compile, test-vector features" cargo check -p dreggference-wire --all-targets --features row-lab,evm-fixtures

run "thread pool" cargo test -p dsig-field --lib -- par::
run "opening, plan table, verifier cases" cargo test -p dsig-binfield --lib -- pcs:: pcs_plan::
run "plan table against Lean" cargo test -p dsig-binfield --test lean_binpcs_plan
run "slab: field rows, links, in-place Keccak, hidden values" cargo test -p dsig-slab --lib -- binext_mul adjacent_link keccak_in_place hidden::
run "slab: word rows, transparent and hiding" cargo test -p dsig-slab --lib -- \
  word_and_co ragged_outer word_ops::tests::the_ word_ops::tests::a_ \
  word_ops::tests::lean_wprg_word_and_mul_codec_roundtrip_and_negative_checks
run "slab end to end" cargo test -p dsig-slab --test slab
run "lattice wrap" cargo test -p dsig-compress --test wrap
run "sheetpan: VK build, gadgets, Keccak layers" cargo test -p dsig-sheetpan --lib -- \
  step_vk_build_and_genesis_witness_check keccak_gkr::tests \
  all_compact_gadgets_match_ground_truth_verifiers measure_vm_demand
run "sem_vm scenarios" cargo test -p panzk-zkvm --test sem_vm_v2
run "sem_vm field rows" cargo test -p panzk-zkvm --test sem_vm_fields
run "sem_vm ports" cargo test -p panzk-zkvm --test sem_vm_ports
run "sem_vm library, layerless spine, grant merge" cargo test -p panzk-zkvm --lib -- \
  sem_vm:: perm_chain layerless_spine::tests \
  bushel_host::tests::grant_slices_merge_only_when_exactly_adjacent
# One call, so a failing pin does not keep the other two from running.
run "passkey: Lean pin, hiding, proof size ceiling" cargo test --no-fail-fast \
  -p dsig-sidecar -p panzk-passkey --test lean_concrete_security --test hiding --test proof_budget
run "work-ticket chain" cargo test -p dark-pouw --lib -- chain::

# Who may answer the wallet's questions, permissions, the vault, pins and what a site is told of a credential. They read TypeScript, which Node does from 23 on.
if node -e 'process.exit(process.features.typescript ? 0 : 1)' 2>/dev/null; then
  run "the wallet's own tests" node --test dreggference/web/wallet-ext/tests/*.test.mjs
else
  echo "NOT RUN     the wallet's own tests: they need Node 23 or later"
fi

if [ "$fail" -ne 0 ]; then
  echo "fast gate: FAILED (see $LOG)"
  exit 1
fi
echo "fast gate: all checks passed"
