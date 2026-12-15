# What survives the second round of proposals?

## How much freedom does a hidden opening actually need?

The [basis construction](basis-blind.md) solves a local inversion problem. It also needs to preserve the verifier's scalar claim. A fresh affine fold can repair that part. The [mask accounting](separable-masks.md) shows why we should keep the existing 578 slots while investigating the rows. The separable mask over a binary field cancels in early rounds. A suffix-product version restores fresh randomness but pays for each free coefficient.

There is another way to use the five-dimensional extension. Leave the existing row weights alone. After the 56 sampled evaluations are fixed, a retained row of 456 coefficients has 400 free coordinates. The five pivot rows can compensate a change to any other row while fixing the projected polynomial. Which directions can still vary the 64 lanes and five rounds of messages?

The [Rust regression](../../dsig-v2/crates/dsig-binfield/src/row_rank.rs) uses the actual field, pivot selection, evaluation map and elimination. There are 320 base coordinates for lanes and 50 for round messages. One extension equation is forced, so the full target is 365. The 578 slot weights are synthetic. Their five correlated limbs and location follow the [folded bank](../../dsig-v2/crates/dsig-slab/src/zk.rs#L280-L320) and [front allocation](../../dsig-v2/crates/dsig-slab/src/layout.rs#L701-L722). We used three deterministic seeds and the same 56 distinct sample positions in each.

| Adjustable coordinates after fixing samples and projection | Measured rank |
|---|---:|
| One free uniform row direction, all 400 coordinates | 350 |
| Same plus 5 coordinates of a second direction | 355 |
| Same plus 15 coordinates of a second direction | 365 |
| Same plus one remaining pad in each of 15 data rows | 365 |
| 24 × 16 data pads alone, adjusted via the five pivots | 365 |

The first three checks pass for all three available choices of first direction. The fourth uses the first direction. A preliminary dense surrogate with independent word weights gave 360 in the first line. Its apparent five-word gap disappeared when we substituted the correct bank structure, leaving a fifteen-word gap.

**Try six uniform rows with 72 pads before changing the commitment.** One direction plus 15 selected pads leaves 369 of the 384 data pad coordinates untouched in this test. Using only data pads would leave at most 19 independent kernel directions for earlier constraints. Try matching the earlier claim batch and the complete spend at fixed coins. This experiment restricts shifts inside the original 32 rows. Changing row roles changes weights, so repeat the rank calculation after repacking. Also account for the chance that a smaller uniform block fails to furnish five pivots. There is no new proof size or joint hiding theorem yet.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dsig-binfield --features row-lab --lib -- row_rank::tests --test-threads=1
```

## What is worth carrying across a cut?

* **Offline handoff.** For a fixed degree-455 row polynomial, 456 distinct evaluations determine the row. The important qualifier is whether the recipient can obtain that many evaluations of the *same encoding*. A completed local proof, an encoding of already masked information and a new outer argument have different interfaces. For [PikkuFold](pikku-handoff.md), price what the next prover reads. Even a perfectly masked response vector alone says nothing about hiding the other commitments, cross terms or the shared state. In this proposal Bob explicitly receives the shared state.
* **Ordered memory.** Exchanging bare event tuples loses order. The [existing hash ports](rv64-ordered-events.md) already include predecessor and successor digests. Using those ports once and enforcing continuity on Twist rows avoids duplicating the hashes. Explicit indices remain attractive if they let us remove the existing hashes entirely. [Vertical stacking](rv64-vertical.md) helps with padding but cannot retroactively absorb a caller's prior RAM commitment.
* **Open verification.** Push a linear Hadamard transform onto the probe only across linear operations. The [integer quantizer](quantizer-relation.md) has a precise signed tie rule at every coordinate including endpoints. A table over 16-bit input codes is exact only for the specified codes, scales and rounding policy. For draws based on a nonce modulo total mass, changing the total can also change the draw itself. Bounding prefixes around a fixed draw is insufficient unless the draw is independently fixed or its movement is bounded too.
* **Online inference.** A checkpoint after token release can choose fresh public challenges. It must retain or authenticate enough input, key and response information to answer them. A provisional token is different from a verified token. For a single output block of 4,096 field elements, 16 rows occupy 524,288 bytes using u64 storage, multiplied by the number of such blocks retained. This does not count keys, inputs or nonlinear state.
* **Packing.** [Blocked Horner](packing-bsgs.md) trades dependency depth for keys. The [adjoint calculation](packing-adjoint.md) independently removes intermediate public masks from the recurrence. Keep the existing digit width first, and test a registration proof with the centered-representative check and both index orders. The small exact calculation is independent of a future GPU schedule.
* **Ethereum.** [Tower-wire tests](tower-wire.md) separate conversion, representation and evaluation-domain costs. A smaller point domain bought the major execution saving. It requires new protocol validation before changing a production profile.

The next design question is which data each participant must retain **after the previous participant leaves**. Count token delivery, private verification, public finality and crash recovery separately.
