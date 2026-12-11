# The hiding-mode sponge: tiled systems as one block

In the hiding mode of `sem_vm` the lazy-Merkle Keccak sponge is a `WordSystem` (the pinned
Lean-authored single-instance `keccak256_64b.wprog`, 625 words) tiled over the instances by
`WordSystem::tile_lanes` and proved by `WordAndZkCo`. On `merkle 512` it was the largest cost
of hiding proving (0.9-1.4 s), and most of the verifier's time.

## 1. Why it was slow

`tile_lanes` replicated every row of the instance `2^lane_vars` times: 10,453,504 terms for 512
instances. `WordAndZkCo`'s inner sum-check takes its weights as word entries
(`WordInnerWeights`, streamed by `WordStreamOracle`), one entry per *term* of a flat row, so
every streamed round visited ten million entries; its verifier walked every term as well.
Phase times of the sponge's `WordAndZkCo` (merkle zk 512, one run, load ~40, after the regions
lane's small-value outer zerocheck): rows 26 ms, outer zerocheck 64 ms, weights 110 ms, inner
sum-check 774 ms.

## 2. Change

`tile_lanes` now writes the copies as one `UniformWordBlock`: the instance's rows are the
template, ref `w` is `Affine { off: w, stride }`, `count = 2^lane_vars`. The words sit where they
did (slot `r`'s word `w` at `(r << word_vars) + w`), so the segment size, the blinding quadrants
and the pointer links that read sponge records and region lanes are unchanged; `unrolled()`
gives the same rows. `WordAndZkCo` already handled blocks: the inner weights now hold one entry
per slot and *referenced word* (the template's shifts of a word fold into one 64-entry
profile), and the verifier evaluates the template once (`O(template + log count)`). The ZK
regions of `sem_vm` use `tile_lanes` too and get the same.

The system digest absorbed by `WordAndZkCo` changes, so hiding transcripts changed to
`panzk-zkvm/sem-vm/{zk,zk-oblivious}/v5` (now `v6`: `pointer-link.md` section 8).

Test: `tests/zk_slab.rs::tiled_lanes_are_one_block_with_the_rows_of_every_slot` (rows of
`unrolled` are the base rows on every slot; an honest tiled witness proves and verifies in
`WordAndZkCo`; one flipped bit of a constrained word in any of three slots is rejected; a
padding word is free). Mutation-checked: a block covering half the slots fails it.

## 3. Measurements (2026-12-10, M-series Mac, `--profile test`, `sem_vm_bus_profile`)

Before: the runs right after the claim batch (load 65-80); after: load 30-42. Wall times on this
box swing 2x between runs, so the structural numbers are the verify times and the sponge phases.
The after-runs also include the regions lane's small-value outer zerocheck (830d7ddc), which
accounts for much of the tree's prove time; the verify times and the sponge's weights and inner
sum-check are this change.

| workload      | sponge `WordAndZkCo` (ms) | hiding prove (ms)        | verify (ms)        | proof (B)                 |
|---------------|---------------------------|--------------------------|--------------------|---------------------------|
| tree zk 10    | (no sponge)               | 1040, 2062 -> 537        | 132, 160 -> 32     | 829,382 -> 829,862        |
| merkle zk 512 | 1370, 2272 -> 281, 384    | 2787, 3230 -> 1045, 1339 | 742, 830 -> 54, 55 | 1,177,574 -> 1,176,582    |

Sponge phases after: rows 35 ms, outer 67 ms, weights 15 ms, inner sum-check 271 ms.

## 4. A masked Keccak-GKR instead?

The transparent mode proves the sponge with Keccak-GKR (`KeccakSponge1BlockCo`). A hiding GKR
must hide every layer's claim, not only mask the sum-checks: the claims between layers are
evaluations of uncommitted intermediate states. `dsig-ring-switch`'s hiding GKR
(`bitz_gkr::prove_zk`, Lean `BitzZkGkr*`) does that for a grand product with randomized layer
extensions; Keccak's layers (theta, rho-pi, chi, iota, per round) would each need their
randomized extension, their masked sum-checks and a Lean HVZK argument of the
`BitzZkGkrCompose` kind. That is a construction, not a tuning step, and after the change above
the word-op sponge costs ~0.3 s; it is not done here.

## 5. What remains

* The inner sum-check over the whole tiled segment (271 ms) is now most of the sponge and of
  the ZK regions. A prover-only change with identical messages: run its early rounds on the
  table folded over the lanes (the weights are a sum over slots of one template profile times
  `eq(r_r, slot)`), checked by digesting the round messages before and after.
* `WordSystem::repeat_packed` (packed stride) has no caller left.
