# Public routes for initial SemVM reads

[ReadProjection.lean](ReadProjection.lean) proves that the projected read
rows in [Heap::project](../../panzk/crates/panzk-zkvm/src/word_ivc/arena.rs)
implement bounded immutable reads. A public route proposes one optional
index per site. The verifier takes both cell words from its own image.
**For a fixed trace and image, some plan passes exactly when every site
obeys its arm guard and the bounded SemVM read rule.** This is
`ReadProjection.raw_projection`.

## What a plan can change

A missing or extra route fails. Every proposed index must fit the image,
even when its read is disabled. The arena has at most 2⁶⁴ cells, so the
checked natural index survives conversion to the circuit's 64-bit word.

The shared enable rows require the enable to be invariant under rotation
right by one bit and contained in its arm. `mask_iff` proves by induction
on bit positions that rotation leaves only zero and all ones. With
`some i`, the remaining three rows require

    enable & (address XOR i) = 0
    enable & image[i].fst   = reply.fst
    enable & image[i].snd   = reply.snd

An enabled read therefore pins the address even if two different cells
contain identical pairs. A disabled read returns two zero words and
leaves its address unconstrained. The route `none` pins the enable to
zero and uses zero for both image words. To construct a passing plan,
choose the actual address for each enabled read and `none` elsewhere.
A single fixed plan can exclude executions with other addresses.

## Connection to the evaluator

`raw_iff` and `normalize` relate actual Lean `WordAndRow.Sat` predicates
to the simpler per-site rows. The model repeats the enable guard at each
use. Deduplication preserves conjunction when the same enable has the
same arm and its mask and containment are already established.

`Site.Enabled` requires the [SemVmRefine.ReplyOk](../../panzk/lean/PanZk/Zkvm/SemVmRefine.lean)
predicate and an explicit bound. `read_step` executes `readOp` with the
selected reply, proves the exact appended output, and checks
[SemBookWP.EnvLogOk](../../panzk/lean/PanZk/Zkvm/SemBookWP.lean) on its
log entry. A disabled step consumes no reply and appends no log entry.

* `alias` proves equality of both words on repeated enabled reads, even
  across two separately compiled frames sharing an image.
* `compile_congr` gives identical normalized rows if equal-length
  images agree at the plan's in-bounds indices.
* `pass_congr` needs agreement only at the trace's enabled addresses.
  A changed cell named by a disabled site may change constants in the
  rows without changing whether that trace satisfies them.

This covers the initial image only. The input to the theorem is a
list of read ports with their wire indices and arm expressions.
Correct port extraction, reuse of previously checked guards, Rust
serialization, capacity checks, allocations, and binding the verifier's
chosen image to any external state root remain separate obligations.

## Bundled observations

[ObservationBatch.lean](ObservationBatch.lean) checks the interleaving in
[ArenaQuery::bundle](../../panzk/crates/panzk-zkvm/src/word_ivc/arena/projection.rs).
Local word j of observation i occupies j × n + i. The row loop skips
exhausted observations. For any positive count n, `bundle_iff` proves
that the resulting constraints and the head's external port check hold
exactly when every local trace satisfies its own rows and all four input
and four result bindings. A singleton relies on the external check alone
for those bindings. Larger batches repeat the head's pins alongside
every other observation's pins.

`bundle_exists` packs independent witnesses using remainder and quotient.
`lane_reads` transfers the bounded read rule to any lane containing the
normalized read rows. These statements concern the word equations and
public ports, assuming the row loop covers the longest part.
