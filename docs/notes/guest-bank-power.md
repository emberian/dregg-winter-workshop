# Deriving the ClaimBatch scale in a registered guest

[The guest](../../panzk/lean/PanZk/Zkvm/FpBankPower.lean) uses a
schedule chosen when the verifier book is emitted. In the native
[bank fold](../../dsig-v2/crates/dsig-slab/src/zk.rs), query zero has
weight one. If there are q earlier sparse queries, ClaimBatch has weight
λ^q. Its last c₀ slot is fresh and has local coefficient one. Reading
that slot in the packed opening and comparing it with λ^q fixes the
initial scale of the reverse ClaimBatch walk, even at λ = 0.

## Why a schedule is necessary

The [hidden recorder](../../dsig-v2/crates/dsig-slab/src/hidden.rs)
publishes one block of max(1, sends + 3 × products) slots per run. It
appends no query for an entirely public zero check. In a native replay
of the original four-step counter, two runs even had the same family
tag and the same 137-slot block.

| Run | Family | Sends | Products | Queries |
|---|---:|---:|---:|---:|
| q20 leaf run 2, Arena pointer link | 3 | 122 | 5 | 20 |
| q28 predecessor run 25, wide execution link | 3 | 128 | 3 | 13 |

This rules out computing the query count from a single block length
and tag. The fixed leaf schedules below include the missing dimensions.
The parent reads the existing run descriptors and checks their order,
family, sends, products, uniform-plan pointer and exact offsets from
the first run through the start of ClaimBatch. The coprocessor chain
checks the corresponding blocks against the absorbed shape vector.
The child row also checks the total claims and mask count. No exponent
or independent bank copy is supplied by the prover.

## Registered leaf schedules

| Leaf | Runs in transcript order | Queries per run | q | Claims | Slots before batch |
|---|---|---|---:|---:|---:|
| Counter q20 | entry, regions, arena, exec, companion, aligned, wiring | 4, 4, 20, 13, 4, 2, 2 | 49 | 14 | 523 |
| UpgradeFloor q31 | entry, regions, Keccak, arena, hash, exec, wiring | 4, 43, 4, 351, 111, 285, 2 | 800 | 105 | 6,965 |
| HOL pair q27, each side | entry, regions, Keccak, arena, hash, exec, wiring | 4, 34, 4, 186, 50, 104, 2 | 384 | 75 | 3,661 |

Each product adds two equations at the end of a run. The last product's
α slot occurs only in the penultimate equation and its cross pad only in
the final equation. Both local coefficients are one. At every product
run the guest compares these two packed coefficients to the corresponding
powers of λ, then advances to the next run.

The entry and single SIMD systems require outer and inner checks.
The ragged system has one outer check and one inner per active region.
For [pointer links](../../dsig-v2/crates/dsig-slab/src/pointer_link.rs)
with h hosts, d chunks and t target parts, these schedules have
1 + 2dh products, t + 2h claims and 3 + h + t + 2h checks before
sealing. Those checks cover the index, two share sums, each host row
and each lifted claim. Aligned links check each claim. The single
touched wiring block checks its total and final evaluation.

The two counter and upgrade totals were measured by recording the
length of each native query list in `record_zk_child` immediately after
`run_coprocessor_verifier`. For HOL, both 2026 and 2033 certificates
were decoded separately. The payload field counts, product lengths
and pointer host, target and chunk counts agreed for every run.
The guest's static schedules assume these particular equations remain
hidden. If a different schedule or a degenerate transcript changes the
native count, the equality checks can reject that input. The counts
are not a theorem about every possible program or challenge.

## Predecessor boundary

The old counter registration gave q = 1,361, 2,497, 2,581 and 2,581
for its successive **outputs**. A new registration can change all four.
The dynamic predecessor path checks the terminal run is a product-bearing
channel ending at ClaimBatch, reads its final α and cross coefficients
a and t, and requires t = λa and c₀ = λt. This fixes the relative
weights, leaving the absolute predecessor exponent open. A coordinated
rescaling of that suffix would preserve these two equations. The remaining
work includes deriving all earlier query ordinals and residuals, checking
overlapping coefficients and proving that the authenticated transcript
and registered systems yield the hidden equations being counted.
