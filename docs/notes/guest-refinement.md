# From counter execution to one inductive layer

[GuestRefinement.lean](../../panzk/lean/PanZk/Zkvm/GuestRefinement.lean)
specializes [guest induction](guest-induction.md) to the counter and its
sequential wrapper. The key premise of `counter_sound` is `extract`.
For each checked record in the root's dependency cone, the verifier must
supply one of two kinds of evidence. Neither requires the truth of a
parent claim.

## A transition

`Extracted.run` requires a successful evaluation of
[`counterStepSrc`](../../panzk/lean/PanZk/Zkvm/FixedPointSemVmVerifier.lean)
at zero arguments, heap-consistent replies, an aligned hash relation and
agreement between the returned digest and the digest of the claimed
endpoints. The hash is a parameter taking eight words to four.

`counter_return` unfolds the actual program. Success implies sufficient
fuel. The two reads and increment determine the query, the reply has
exactly four words, and the allocation stores them at the returned
pointer **p** and **p XOR 1**. This last distinction matters for odd
pointers. The trace realizes `Leaf` for the observed endpoints. If those
differ from the opened pair, `refine_or_clash` exhibits two different
inputs with equal hashes. It needs no general injectivity hypothesis.

## A wrapper

`Extracted.plan` requires the ordered imports and export to decode from
one heap satisfying `Guards`. These are the relevant projected checks
from `fpEntrySrc` and `fpChildPlanRowWith` in transition mode.

| Heap cells | Meaning |
| --- | --- |
| 4 | Number of children and descriptor base |
| 19 | Mode and step count |
| 20–21, 22–23 | Claimed initial and final boundaries |
| Descriptor + 0, first word | Recursive flag |
| Descriptor + 10–11, + 12–13 | Child boundaries |
| Descriptor + 17, second word | Child count |

Descriptors have stride 18 cells. Their four-word boundaries use
consecutive cells. `plan_layer` derives a single step import at count
one. Otherwise it derives an ordered recursive predecessor and a step
with a common middle boundary. The comparison of counts starts as a
64-bit addition. The mode check excludes zero, so `exact_count` proves
that the addition did not wrap. The resulting layer uses the exact
natural successor count.

## What a root proves

`counter_sound` applies `Log.sound` to the invocations actually checked
in the cone. The restriction is a proof device. A failed check there
implies failure of the original local check or child acceptance. The
other alternatives are a collision in the bus opening log, a hash clash
at a checked transition in this cone, or validity throughout the cone.
For a sequential root this gives a positive count, an exact increase of
the first word by that count and three unchanged words.

The following work remains before applying the theorem to receipt bytes.

* Prove that successful execution of the registered entry and planner
  implies `Guards`, including the carry across the adjacent call and the
  pointer path from the returned frontier to both claimed boundaries.
  The Lean decoder reads the documented offsets directly. It has no
  correspondence proof to those two emitted regions yet.
* Authenticate the ordered descriptors against child statements, their
  books, modes, counts, settled roots and accepted proofs. Bind a
  transition's settled digest to the allocated cells. Instantiate the
  aligned hash relation with the registered sponge.
* Obtain the ranked log and sound local checks from the receipt and
  bound local failures and both collision events. The proof supplies
  no probability estimates.

Other programs need their own local refinement. For instance, a HOL
import needs a decoded sequent and the registered theory. A proof of
equality of two digest words alone cannot supply that interpretation.

## Recheck

With current dependencies built, run the following from `panzk/lean`.

```sh
DSIG_THREADS=2 LEAN_NUM_THREADS=2 lake env lean -j2 PanZk/Zkvm/GuestRefinement.lean
```

If using the private overlay in [guest induction](guest-induction.md),
first compile `GuestInduction.lean` with
`-o "$D/PanZk/Zkvm/GuestInduction.olean"` and keep the same `LEAN_PATH`
for this file. The main theorems use `#assert_std_axioms`.
