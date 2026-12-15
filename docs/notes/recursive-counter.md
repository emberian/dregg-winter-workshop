# A counter with a verified parent proof

The SCTR0001 adapter uses Sheetpan's fixed recursive step key. Each
step verifies the preceding Sheetpan proof inside its arithmetic relation
and processes 64 receipt slots. A final verifier reconstructs the key
and genesis from the caller's four starting words, count and endpoint.

Every slot strictly increases a 400-bit integer. The genesis integer is
the four initial words shifted above a zero low 64-bit limb. The final
integer is pinned to genesis + 64 × steps. There are exactly 64 × steps
slots. Every gap must therefore be one. Projecting each block boundary
gives one checked increment of the first initial word. The other three
words stay fixed. The wrapper rejects a zero count, overflow and counts
above 2^20.

The receipt carries SCTR0001, the 320-byte terminal root opening and the
canonical SSP1 proof including both Merkle canopy vectors. Authenticated
balances and slot metadata remain existential. Keeping the full terminal
opening lets any accepted predecessor be carried into the next step,
including a predecessor with a nonzero balance. The updater receives
only this receipt and the independently supplied starting statement.

## Five processes

The local two-thread run used the same fixed key at all five steps.
Every append ran in a separate process and verified the preceding receipt.
A final sixth process independently verified the last receipt.

| Step | Complete receipt | Prove | Next process verifies |
|---|---:|---:|---:|
| 1 | 526,192 B | 59.28 s | 24.22 ms |
| 2 | 524,688 B | 88.50 s | 38.27 ms |
| 3 | 526,960 B | 75.24 s | 36.00 ms |
| 4 | 527,536 B | 76.12 s | 26.45 ms |
| 5 | 526,576 B | 49.79 s | 20.64 ms |

Independent key construction took 59–110 ms. The 328-byte header is
included in every number. SSP1's nominal verifier-proof byte helper
excludes canopies that the real verifier checks. The full receipt
exceeds that diagnostic helper by 24,920 bytes.

## Guarantees and assumptions

This is a specialized public counter under Sheetpan's transparent
Classical128 schedule. The schedule uses 28 bit variables, 116 queries,
20 grinding bits, and folds [6,4]. Its soundness accounting depends on
the history length. The operational ceiling does not turn a per-step
bound into a whole-history 128-bit guarantee.

The implementation uses the Rust-built Sheetpan parent verifier and
Lean-emitted receipt slot circuit. CounterContinuity.lean proves
saturation, the exact guarded increment relation and all projected block
boundaries. CounterSheetpan.lean connects this to the existing
receipt_ivc_knowledge_sound theorem, preserving its collision and
bad-event branches. Its step-system hypotheses include compiler and
parent-verifier linkage. The native unframed word transcript also needs
a correspondence argument to the framed-XOF model in the security proof.
These are formal refinement assumptions.

The hiding SemVM book follows a different relation. Its child query,
bank, transcript and PCS components are being integrated. A counter
proof through SCTR0001 establishes the rank projection of the recursive
Sheetpan receipt chain. Arbitrary SemVM computations and object tags
need their own complete relation.

## Reproduction

Use the workspace resource lock and DSIG_THREADS=2 for proving. The
commands below create a new directory and never overwrite receipts.

```sh
export DSIG_THREADS=2 CARGO_BUILD_JOBS=2
cargo build --offline --locked -j2 -p dsig-sheetpan --example recursive_counter
counter="$PWD/target/debug/examples/recursive_counter"
run_dir=$(mktemp -d /tmp/recursive-counter.XXXXXX)
"$counter" start 0,17,23,41 "$run_dir/1.bin"
for previous in 1 2 3 4; do
  next=$((previous + 1))
  "$counter" append 0,17,23,41 "$previous" "$run_dir/$previous.bin" "$run_dir/$next.bin"
done
"$counter" verify 0,17,23,41 5 5,17,23,41 "$run_dir/5.bin"
DWW_COUNTER_RECEIPT="$run_dir/5.bin" cargo test --offline --locked -j2 -p dsig-sheetpan --test counter_receipt -- --ignored --nocapture
DWW_COUNTER_PARENT="$run_dir/1.bin" cargo test --offline --locked -j2 -p dsig-sheetpan --test counter_parent -- --ignored --nocapture
cargo test --offline --locked -j2 -p dsig-sheetpan --lib counter::tests
```

The interface tests verify the public scope, four-word boundary, step
count, encoded tip, canonical proof and key. The parent-control regression
checks the existing recursive branch equation through a proof generated
from a changed witness. The lightweight adapter tests exercise a valid
64-slot chain with a skipped ordinal, authenticated nonzero balance
continuation, and arithmetic bounds.

The measured executable was linked from the current Sheetpan sources
against warm workspace dependencies using rustc opt-level 3 and two
codegen units. The commands above are the ordinary Cargo entry points.
