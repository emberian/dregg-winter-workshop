# Scalar-only opening with 9,130 active words

A direct opening of the final bit evaluation P and folded bank value V
can dispense with the row projection, samples **and lane messages** if
its own proof reveals nothing further about the table. The
[fixed-coin regression](../../dsig-v2/crates/dsig-slab/tests/no_y_masks.rs)
replays the earlier hidden claim batch with 64 additional random words.
It uses the real allocator, hidden sumcheck and fields, synthetic segments
of 4,096 + 2,048 + 32 words and one synthetic hidden claim.

## Put the batch first

Use the [578 slots](separable-masks.md) in a different order. Reserve
the first 40 extension slots for the 20 pairs of batch pads. With
half-open word intervals and bank alignment 1 the layout is

| Positions | Contents |
|---|---|
| [0, 200) | Batch pads |
| [200, 264) | Independent random words |
| [264, 2954) | Other 538 bank slots |
| Elsewhere | 6,176 trace words |

This counts 9,130 active words. The allocator still addresses 16,384
words with a 20-variable bit evaluation. Inactive words can be fixed
to zero. A compact commitment would have to bind the public map from
active positions to that cube. Production uses a different bank order
and alignment.

Fix the batch point r. A bit change at position i changes P by
eq(r,i). Binary elimination on the first 56 control words gives rank
320 of 320 in the test. Choose a fixed right inverse. All these words
and all batch pads fit in the aligned first 256 words. A change supported
on this block that leaves P unchanged leaves **every clear batch pair**
unchanged, given full rank.

* In the first 14 rounds the claim weight vanishes throughout the block
  because the layout reads only trace positions. Each pair being folded
  stays within a block.
* After 14 rounds the block contributes one E element. Its coefficient
  in P is the equality weight of the six remaining high bits at zero.
  This is nonzero by full rank, so the change to that element is zero.
  All subsequent rounds see identical folded inputs.

First compensate the change in P from the trace and other bank slots.
Compute the resulting clear round differences at the fixed coins.
Write those differences into the batch pads and compensate their change
in P a second time. The block argument ensures this second operation
preserves the clear differences. The padded pairs and P now match.
For true hidden input claims the batch bank equation follows from the
sumcheck recurrence. The test also evaluates that equation directly.
Matching V for a complete execution additionally requires replaying
the earlier coprocessors and their bank queries.

## What the 64 words cannot do

The [row protocol](../../dsig-v2/crates/dsig-binfield/src/row_lab.rs)
sends 64 extension lanes before its five quadratic rounds. Their
[transpose](../../dsig-v2/crates/dsig-binfield/src/row_rank.rs)
has 320 base coordinates. Just 64 free base words give rank at most
64 on that map, even without samples or Y. The scalar test instead
controls 320 **bits** of P. It gives no support for keeping the old
lanes. A lattice opening that discloses additional projections needs a
joint test for those messages.

This experiment leaves the bad-point probability, full spend replay,
commitment hiding, adaptive Fiat–Shamir analysis and proof size open.
It changes no Standard128 settings. Run from the repository root with

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dsig-slab --test no_y_masks
```

## Connecting the private carry relation

The regression also pulls P + μV back to individual bits of the same physical
table. For word j, bit i, the P coefficient is the product of the word and
lane equality weights. For bank words add μ times the bank term coefficient
times the corresponding bit basis element in its five-word slot. Transpose
the resulting 64 columns of 320 bits to get packed masks. The test checks
all 320 integer carry identities on the replay and a nonzero control with
one changed bank bit. This replaces the GF64-linear mask shortcut for the
different scalar in [row-parity](row-parity.md). The bit-lane coefficients
here are general. The test uses a fixed mixing coin. A protocol needs to
bind both claims before mixing and the private carries before the
[late batch](carry-exact.md). The conditional error of mixing two fixed
scalar claims is at most 1/2^320 for a uniform μ.
