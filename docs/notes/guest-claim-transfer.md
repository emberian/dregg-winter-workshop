# ClaimBatch from segment producers

[The transfer compiler](../../panzk/lean/PanZk/Zkvm/FpClaimTransfer.lean)
computes both public scalars of a hidden ClaimBatch. Its inputs are field
references produced in the child verifier, in the same order as
`visit_hidden!`. The first concrete producer takes its eleven coordinates
from the plain entry WordAnd inner reduction and its constant from masked
send 55. It checks the consecutive call numbers and absorbed ends from
the preceding challenge through the seal. Both plain entry books use
this schedule.

At registration time, run
[`reserved.segment_transfer(id)`](../../dsig-v2/crates/dsig-slab/src/layout/transfer.rs)
on the exact result of `resolve_uniform_plan`. Its rows can be passed to
Lean as a JSON array of arrays of natural numbers. Parse them with
`FpClaimTransfer.parse` and compile the resulting plan into the book.
The parser checks dimensions and alignment. The verifier registration
owns the segment IDs, completeness of the placement, reserved blocks and
bank size. Reusing a plan by width or accepting placement rows in the
proof would break that binding.

A lifted claim fixes all segment selector bits. Every other segment
therefore has selector weight zero. For each placed piece of this segment,
a free logical bit z consumes the next committed challenge r and contributes
1 + z + r. Fixed bits contribute z or 1 + z according to the axis offset.
A repeat axis contributes one plus the weight of the live prefix, computed
from high bits down. Remaining committed bits select the physical piece.
The six low bits contribute identical factors across pieces. This expansion
retains pieces with zero coefficient and works at Boolean challenges.

## Caller contract

* Produce `Claim` records from verified equations. For a full segment use
  the segment coordinates directly. For `Layout::lift_sub`, use `liftSub`
  with the producer's subcube index. For ragged WordAnd concatenate inner
  challenges and the region's lane slice of the shared outer point.
  Pointer links must build their own host and target points. Twist must
  resolve its column and subcube. The transfer handles placement once the
  producer has supplied those field references.
* Bind the transcript grammar and squeeze locators. In
  `fpChildPlanRowWith` the entry arguments are the enable mask,
  `pAbsorbed + run` in words, `pSqueezed` in cells, `entry[7]` and
  `childDraws`. The enclosing verifier must bind the run, seal index,
  registered system, shape and squeeze contents. Use an enabled producer
  for every claim included in the batch.
* Call `derive producers (pAbsorbed + start) gammaPtr bitVars` with the
  complete ordered list of plan and claim pairs. It checks the absorbed
  count, width and every repeated value, and reads γ followed by the
  six-word ρ records. Each claim advances the same power once for its
  value and its complete weight. Feed `initial` to the quadratic reduction
  and `terminal` to its final equation, independently of the opened value.
  For an incremental implementation use `beginBatch` and `push`, binding
  the count and stream progression in the caller.
* Check the hidden pad coefficients, residual, matrix and opening separately.
  The public constants alone do not bind the hidden linear forms.

The compiler is available for fixed registrations. It unrolls the pieces
at emission and does not change the existing recursive book. The standard
book still accepts a terminal weight input. Connecting every coprocessor,
charging the emitted field gates and establishing a self-fitting
registration remain open.

## Checks

The Rust test `registered_transfer_matches_lifted_claims` compares the
registration rows to native `ReservedLayout::terms` and `Term::weight_at`
for full and subcube lifts of four segments, including split and multipart
pieces and a repeated suffix. The Lean module can be checked independently
in a warm build with the following command.

```sh
cd panzk/lean
LEAN_NUM_THREADS=2 DSIG_THREADS=2 lake env lean -j2 PanZk/Zkvm/FpClaimTransfer.lean
```

A separate isolated execution used both embedded plain entry WordSystems
(24 and 23 words), the hidden WordAnd prover and verifier, and their
actual inner challenges and masked sends. It compiled the two placement
plans for a controlled 19-variable registration and compared the emitted
SemVM result with native evaluation. Both passed for the entry alone and
for a second, controlled subcube projection appended to exercise γ.
In the second check twelve independent word mutations per book trapped.
They covered the segment send, inner draw, three locators, claim count,
both absorbed values, expected weight, γ and two ρ limbs.
The locator metadata, reserved layout and batch challenges in this
diagnostic were constructed by the harness. This checks arithmetic and
routing in isolation. It does not demonstrate a recursive receipt.
