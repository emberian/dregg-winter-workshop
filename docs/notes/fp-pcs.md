# A child opening inside the recursive SemVM proof

The experimental 28-region book extends the 13-region fixed-point
verifier with a complete one-claim, Qrom148 uniform opening verifier for
the counter leaf. One producer created the base receipt, another process
verified it and appended a transition, and a third reopened the public
two-step receipt. The test path defers the native leaf PCS check to
the parent execution. The predecessor's own PCS still runs on the host.

| Integrated counter | Step one | Step two |
|---|---:|---:|
| Leaf bit variables | 20 | 20 |
| Parent bit variables | 28 | 29 |
| Parent Arena words after execution | 84,664 | 215,700 |
| Complete DRGFP002 receipt | 1,082,712 B | 1,219,776 B |

The second receipt included 521,464 opening bytes. The cold checker had
the compiled counter, the independently supplied experimental verifier
book and the receipt. It used no producer Arena or transcript plans.
The local unoptimized wrapper took 753 ms including registry setup.
The ordinary registered book rejected the same bytes. The test separately
changed the expected count and endpoint and required rejection.

The remaining induction obligations include deriving the folded bank
from all hidden equations inside the parent, authenticating the full
prefix and leaf matrix claims, and checking the predecessor opening.
In particular, the commitment to the folded bank does not prove how
its coefficients were obtained. No joint hiding conclusion follows
from the opening experiment.

## Checked statement

The [opening book](../../panzk/lean/PanZk/Zkvm/FpPcs.lean) reuses
`SemVmQueryPhase` for the aligned transcript, sampled queries, merged
Merkle paths, folds, final codeword, ring switching and ordinary field
advice. A replacement final region mirrors `SemVmQueryPhase.finSrc` with
the two additional terms in `dsig_binfield::pcs::verify_inner`. The
one-claim schedule adds η times the bank value to σ at the start and
η times the bank weight to W at the terminal equation. Both final
regions currently duplicate the common recurrence.

The book checks the weight using short equality tables computed from
the sumcheck challenges. It derives the address of every limb from the
registered layout. Start at row zero and column 2^pad_bits. After each
word advance the column, rolling over at the row boundary to the next
row's first unreserved column. The code index has the row in its low
f0 bits. Each mask slot has five consecutive words, including slots
that cross a reserved pad. Multiplying the equality factors by
1, Y, Y², Y³ and Y⁴ and summing them gives a single factor per slot.
The harness cross-checks the complete native sparse query, including
the five shifts and the physical indices. Suppressed slots receive zero.

Let D be the ordinary opening digest binding the parameter descriptor,
aligned 25-word state, commitment root, permuted evaluation point and
claimed value. Write H for TurboSHAKE256 with domain 0x2e, 32 output
bytes, and little-endian words. The extended digest is

```text
h₀     = H(0x324b4e4142504644 || D || bank.value || number_of_slots)
hᵢ₊₁   = H(hᵢ || coefficientᵢ)
result = h_number_of_slots
```

The [relocation pass](../../panzk/lean/PanZk/Zkvm/FpPcsLink.lean)
translates region IDs and Arena reads and passes a dynamic even cell
base through calls. It converts enabled allocator results back to
relative addresses and restores the absolute digest address at the
caller. The child region checks both D and the extended digest.
The extended digest feeds the existing salted VP accumulator after
the ordinary statement and opening digests. The three integrated
mutation controls change a bank digest limb, an opening lane word,
and the base alignment independently.

Each shape needs its own registered code. The Shift(0) transcript
template assumes one invocation per shape. The sequential leaf uses
the q20 book once. Source programs compiled with this optional check
have a different digest. The default 13-region book regenerated
byte-for-byte identically.

## What the bank compression buys

The previous verifier evaluated one complete equality product per physical
word. The new verifier carries one coefficient per logical slot and
reuses checked equality tables. These standalone executions and proofs
measure the opening component independently of the parent.

| Standalone Qrom148 | Counter leaf | First predecessor |
|---|---:|---:|
| Native bit variables | 20 | 25 |
| Fold schedule | 5 | 6, 3 |
| Queries | 190 | 187 |
| Physical terms | 2,815 | 39,820 |
| Logical slots | 563 | 7,964 |
| Equality table words | 1,536 | 2,304 |
| Earlier Arena words | 91,300 | 404,264 |
| Compact Arena words | 79,316 | 207,390 |
| Earlier hiding layout words | 8,388,608 | 134,217,728 |
| Compact hiding layout words | 4,194,304 | 16,777,216 |
| Compact layout committed variables | 27 | 29 |
| Example opening-verifier proof | 801,056 B | 977,704 B |
| Example proof time, two workers | 4.60 s | 24.71 s |
| Example verification time | 41.44 ms | 51.59 ms |

The predecessor here was produced by the original fixed-point book.
The opening verifier itself proved a q30 opening at the next layer.
Executing that q30 verifier took 10,087 logical slots, 292,934 Arena
words and a 33,554,432-word hiding layout with 30 committed variables.
The q30 opening execution succeeded. These observations cover two
successive shapes and give no general capacity bound. Arena sizes and
proof lengths vary with sampled paths.

## Reproduction

On the workshop Mac with a warm `panzk-zkvm-emit` response file,
run under the workshop Lean and Cargo locks. The [emitter
script](../../panzk/lean/PanZk/Zkvm/FpPcsEmit.sh) compiles the local
modules in a private directory and reuses warm dependencies.

```sh
D=$(mktemp -d /tmp/fp-pcs.XXXXXXXX)
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
panzk/lean/PanZk/Zkvm/FpPcsEmit.sh "$D"
"$D/emit-fp-pcs" --inline "$D" 20 190
```

The ordinary interpreter route after building the imported modules is
`lake env lean -j2 --run PanZk/Zkvm/FpPcs.lean --inline "$D" 20 190`
from `panzk/lean`. The Qrom148 schedule reuses the Qrom128 folds,
sets target tag 3 and recomputes the query count. The emitter takes
the native query count as input. The independent statement binds the
descriptor. The registered parameters must match the child.

Use the [test harness](../../panzk/crates/panzk-zkvm/src/fp_pcs.rs)
with a new directory for each receipt chain. Only test builds support
the experimental registry override. The test process chooses its book
once, before reading the receipt.

```sh
run_fp_test() {
  cargo test --offline --locked -j2 -p panzk-zkvm --lib -- "$1" --ignored --nocapture --test-threads=1
}
DWW_FP_PCS_INLINE="$D" DREGG_APPEND_PATH="$D/root" DREGG_APPEND_STEP=1 run_fp_test append_in_new_process
mv "$D/root.next" "$D/root"
DWW_FP_PCS_INLINE="$D" DREGG_APPEND_PATH="$D/root" DREGG_APPEND_STEP=2 run_fp_test append_in_new_process
mkdir "$D/cold"
cp "$D/fp_with_leaf.sembook" "$D/cold/"
DWW_FP_PCS_INLINE="$D/cold" DWW_FP_PCS_RECEIPT="$D/root.next" run_fp_test reopen_inline_counter_receipt
DWW_FP_PCS_RECEIPT="$D/root.next" run_fp_test reopen_inline_counter_receipt
```

For standalone differential execution, the ordinary q20 artifacts are
already present. The optional proof flag also proves the opening book
and verifies the canonical round trip and a changed expected root.

```sh
DWW_FP_PCS_DIR="$D" DWW_FP_PCS_PROVE=1 run_fp_test uniform_counter_child_opening
```

The standalone `--linked` emitter option adds a minimal caller at a
nonzero base. The standalone `DWW_FP_PCS_BITS` filter limits checks
to one child size. With `DWW_FP_PCS_NEST=1` and the proof flag, the
harness also executes the next opening. Emit its shape separately in
the same directory, for example `"$D/emit-fp-pcs" "$D" 30 186`.
