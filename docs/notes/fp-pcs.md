# A SemVM proof of a child opening with a hidden bank

The [opening book](../../panzk/lean/PanZk/Zkvm/FpPcs.lean) checks the
one-claim Qrom148 uniform-plan opening at the aligned child handoff. The
[differential harness](../../panzk/crates/panzk-zkvm/src/fp_pcs.rs) runs
it before the native PCS suffix in test builds. It consumes the real
counter child, including the bank query assembled by the hidden verifier.
The enclosing fixed-point book still needs to authenticate that query
and discharge the opening proof. This experiment measures one concrete
component of that task.

## Checked statement

The bound `SemVmQueryPhase` program supplies the transcript, sampled
queries, merged Merkle paths, folds, final codeword, ring switching,
and ordinary field advice. A replacement final region mirrors the
sumcheck in `SemVmQueryPhase.finSrc` with the two bank contributions
from `dsig_binfield::pcs::verify_inner`. The native one-claim schedule
adds η times the bank value to σ at the start and η times the multilinear
weight of the bank to W at the terminal equation. That weight is evaluated
at the sumcheck challenges in code order. The additional region reads
each code index and coefficient, checks that the index is outside both
the uniform rows and the reserved pads, accumulates its equality product,
and checks the total against the field advice. The two sumcheck regions
currently duplicate their common recurrence. Changes to the native
schedule require reviewing both.

The 32-byte statement digest starts with the ordinary opening digest D
binding the parameter descriptor, aligned 25-word state, root, permuted
evaluation point and value. Write H for TurboSHAKE256 with domain 0x2e
and 32 output bytes, with words encoded little-endian. The digest is

```text
h₀     = H(0x314b4e4142504644 || D || bank.value || term_count)
hᵢ₊₁   = H(hᵢ || code_indexᵢ || coefficientᵢ)
result = h_term_count
```

The harness independently constructs this digest in the same term order
as the native bank fold. Each term encodes one index and five coefficient
limbs. The book supports nonempty bank queries. A verifier must pin the
book and independently derive the expected digest. In particular, the
in-proof PCS transcript omits the bank query because it comes from the
prefix. Giving the producer control over the expected digest would lose
that link. This test keeps the bank terms private to the verifier
execution. Any new public digest disclosure needs joint hiding analysis.

## Measurements

Two local tests used two workers and warm dependencies. The smaller
opening came from an actual counter leaf. The larger one came from the
predecessor receipt consumed at the second step. The four changed-input
checks independently alter the bank value, its evaluated weight, the first
index and the first coefficient. Each must trap or change the expected
statement. Both shapes passed. The leaf's emitted execution was also
proved and reverified after encoding and decoding. The recursive
predecessor was executed only. Its large layout calls for separate
resource planning before attempting a proof.

| Child | Counter leaf | Predecessor at step two |
|---|---:|---:|
| Native bit variables | 20 | 25 |
| Fold schedule | 5 | 6, 3 |
| Queries | 190 | 187 |
| Word terms | 2,815 | 39,820 |
| Opening book regions | 14 | 16 |
| Example Arena words | 91,300 | 404,264 |
| Hiding layout words | 8,388,608 | 134,217,728 |
| Layout committed variables | 28 | 32 |

In one leaf run the additional standalone Qrom148 proof measured
845,632 bytes. Proving took 13.21 seconds and verification took 52.41 ms.
A repeat including a changed expected root rejected the substitution and
produced 851,016 bytes in 8.54 seconds, with verification taking 40.86 ms.
These are the costs of a separate opening proof. They cannot be added to
a terminal receipt and described as fixed-cost induction. Arena sizes
vary with the merged query paths.

## Reproduction

From the workspace root, under the workshop build locks, emit the
leaf and predecessor shapes into a temporary directory. This uses
the warm Lean environment, with no generated fixtures in Git.

```sh
D=$(mktemp -d /tmp/fp-pcs.XXXXXXXX)
export D
(
  cd panzk/lean
  export LEAN_NUM_THREADS=2
  lake env lean -j2 --run PanZk/Zkvm/FpPcs.lean "$D" 20 190
  lake env lean -j2 --run PanZk/Zkvm/FpPcs.lean "$D" 25 187
)
```

On the workshop Mac the native emitter is faster when
`panzk-zkvm-emit.rsp` and its dependencies are already warm. Its first
object must be the old emitter entry. Replace only that object in a
temporary response file. The native and interpreted leaf books matched
byte-for-byte.

```sh
(
  set -e
  cd panzk/lean
  export LEAN_NUM_THREADS=2
  lake env lean -j2 -c "$D/FpPcs.c" PanZk/Zkvm/FpPcs.lean
  lake env leanc -O1 -c -o "$D/FpPcs.o" "$D/FpPcs.c"
  rsp=.lake/build/bin/panzk-zkvm-emit.rsp
  head -1 "$rsp" | grep -q '/ZkvmEmit.c.o.export"'
  sed '1d' "$rsp" > "$D/native.rsp"
  MACOSX_DEPLOYMENT_TARGET=99.0 "$(lean --print-prefix)/bin/clang" \
    -o "$D/emit-fp-pcs" "$D/FpPcs.o" @"$D/native.rsp"
  "$D/emit-fp-pcs" "$D" 20 190
  "$D/emit-fp-pcs" "$D" 25 187
)
```

The native descriptor is authoritative. Qrom148 reuses the shipped
Qrom128 folds, but sets tag 3 and recomputes the query count. The
emitter takes the count as an argument. The test checks the native
parameters and the digest. New proof shapes require their own books.

```sh
export DSIG_THREADS=2
DWW_FP_PCS_DIR="$D" DWW_FP_PCS_PROVE=1 cargo test --offline --locked -j2 \
  -p panzk-zkvm --lib -- uniform_counter_child_opening --ignored --nocapture --test-threads=1
DREGG_APPEND_STEP=1 DREGG_APPEND_PATH="$D/root" cargo test --offline --locked -j2 \
  -p panzk-zkvm --lib -- append_in_new_process --ignored --nocapture --test-threads=1
mv "$D/root.next" "$D/root"
DWW_FP_PCS_DIR="$D" DWW_FP_PCS_BITS=25 DREGG_APPEND_STEP=2 DREGG_APPEND_PATH="$D/root" \
  cargo test --offline --locked -j2 -p panzk-zkvm --lib -- append_in_new_process --ignored --nocapture --test-threads=1
```

The optional bit filter restricts differential execution to the specified
child size. Check for a `bank-aware child PCS Ok` line at the requested
size when the surrounding book changes. The dedicated leaf test requires
unfiltered execution.
