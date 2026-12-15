# The same PikkuFold step for 3.85M gas

On 15 December 2026 the [Lean EVM verifier](../../dreggference/lean/Dreggference/Evm/PikkuFoldVerifier.lean) accepted the four existing Standard128 fixture proofs on local Osaka Anvil. The new code leaves the proof, public statement, verifier key digest, field parameters, Fiat–Shamir schedule and ABI unchanged. A fixed bridge example also ran through funding, tip acceptance and payout.

## Whole receipts

The baseline is the checked-in bytecode from the [original cost run](verification-costs.md). I emitted the updated Lean program into a temporary directory, created both contracts on the same ephemeral chain, checked the deployed bytes, checked the returned verdicts and measured the actual transactions. Gas includes intrinsic fees and calldata. Dollar amounts use the earlier fixed scenario of $1,399.855 per ETH at 0.758122594 gwei.

| Fixture | Proof B | Calldata B | Original gas | Updated gas | Saved | Updated USD |
|---|---:|---:|---:|---:|---:|---:|
| s128_bridge_tip_dom1 | 12,366 | 12,516 | 11,666,989 | 3,853,456 | 67.0% | $4.09 |
| s128_lrp_v4 | 12,366 | 12,516 | 11,664,286 | 3,853,295 | 67.0% | $4.09 |
| s128_ttrp_v4 | 12,366 | 12,516 | 11,660,081 | 3,852,352 | 67.0% | $4.09 |
| s128_lrp_n28 | 17,070 | 17,220 | 12,949,738 | 4,477,507 | 65.4% | $4.75 |

The runtime grew from 16,740 to 24,123 bytes. That leaves 453 bytes below the 24,576-byte contract limit. Deployment gas increased from 3,653,888 to 5,241,720. The first use covers that increase in each fixture. The source and reproducer are the deliverables. The shared emitted artifacts and previous cost snapshot remain unchanged.

For the [fixed bridge control](../../dreggference/scripts/cost_host.py), domain funding used 70,545 gas, tip verification with state changes used 4,035,881, and the outbox payout used 115,761. Together they cost **4,222,187 gas ($4.48)**, previously 12,035,720. The recipient gained 1.5 local ETH and the outbox liability returned to zero. The [Rust generator](../../dsig-v2/crates/dsig-lattice-pcs/examples/emit_pikkufold_keccak_kats.rs) binds the tip's digest to a lattice step with independently chosen test weights. This prices the exact bridge callback and a real fold. It neither proves execution of the stated remote lane nor authorizes an arbitrary payment, inference result or state transition. The n28 case uses a repeated tile.

## Where the gas went

These phase measurements compare temporary images with gas counters around the same sections. Instrumentation changes code and memory use. Whole receipts above determine the final saving.

| Bridge fixture phase | Before | After |
|---|---:|---:|
| Six trace duals and final comparison | 6,063,272 | 2,230,244 |
| Draw and check six JL traces | 1,774,805 | 356,633 |
| Spectral test | 1,880,993 | 226,852 |
| CRT setup and forward transform | 612,327 | 356,520 |
| Commitment canonicality | 438,183 | 138,399 |
| JL norm and preparation | 213,655 | 72,139 |
| Kronecker core | 210,854 | 96,724 |

1. **Repeated linear work.** Every trace reads the same 544 signed JL values. Decode them once during the norm check and retain them in memory later overwritten by the trigonometric table. Represent each signed x as q + x. Each 32-term partial dot is below 2^104, so one modular multiplication by the group coefficient can handle the reduction. The four-lane sign lookup is also affine. Replicate the positive value in four lanes and add the difference times a precomputed lane mask. Expand the fixed DFT butterflies, sign selectors and transpose offsets at emission time.
2. **Four frequencies per lookup.** Conjugation preserves the spectral norm, so take odd representatives congruent to one modulo four. For k = 1, 5, …, 125, group k + 128j for j = 0, 1, 2, 3. Encode a negative sign by adding 256 to the exponent u. At angle a = ku mod 512 the low two bits already identify u mod 4. Each companion angle is a + 128j(a mod 4) modulo 512. One table read therefore supplies the four complex pairs. Bias each component by 65,536 and sum in 32-bit lanes. Even 80 maximal terms fit. The original integer threshold and trial selection are unchanged.
3. **Signed equality sums.** Each split sends vr to the new half and v − vr to the old half. The weights keep total one. A signed sum thus equals one minus twice the sum of negatively selected entries. With at most 16 entries the doubled packed sum still fits the existing reduction range. Mask out inactive positions in a partial final core.
4. **Limb decoding.** Two overlapping 25-byte windows cover eight consecutive 49-bit limbs. Reverse whole words, extract four lanes per window and test the carry into bit 49 after adding 2,911. This retains the strict canonicality check.

## Evidence and limits

Lean checks the angle identity, coverage up to conjugation, lane and norm bounds, and separation of the JL cache from the transcript buffer. These additions do not prove a full refinement theorem relating every emitted opcode to the cryptographic protocol. A separate kernel image exercises all 65,536 signed exponent and frequency combinations, 64 deterministic challenge trials with both verdicts, both DFT directions, mixed-sign JL values, all four core widths, sign lookup and limb boundaries. The uninstrumented images agreed on both entry points for the four proofs and rejected changed proof bytes, lengths and statements. Seven existing [Forge tests](../../dreggference/evm/test/PikkuFoldVerifier.t.sol) also passed against the new image in isolation.

Run from the workshop root with warm Lean dependencies, Python, Rust-generated fixtures and Foundry installed. Both runs use temporary files and loopback Anvil only.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
python3 -B dreggference/scripts/pikku_cost.py
python3 -B dreggference/scripts/pikku_cost.py --profile
```
