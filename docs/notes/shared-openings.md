# Sharing an opening while preserving every claim

*15 December 2026 · transparent fixed checkpoints and one-shot private tables*

**A single ordinary WHIR opening verified 16 distinct evaluations in 90,776 proof bytes.** The same committed table and the same 16 points needed 1,456,380 proof bytes across 16 openings. The weight owner can do this after receiving the individual evaluation requests. It needs its own checkpoint material, and no private activation tables from the requesters. The points and values themselves must be safe to disclose.

There are three distinct results. Batching is already in WHIR. The new production change shares work inside its prover while preserving proof bytes. The third result is a verifier-side identity tested in isolation.

## One committed table, one batch

I used a synthetic 2¹⁶-cell table of Fp61 words divided into 16 equal columns. Each claim evaluates a different column at a different public 12-dimensional extension point. Four additional Boolean coordinates select the column. Both measurements start with the same transparent commitment and a prepared prover state. They include cloning each required handle. Neither includes creating that state, evaluating the original claims, or proving how a caller obtained them.

| Everyday80, one CPU run | Serialized proofs | Opening time | Verification time |
|---|---:|---:|---:|
| 16 independent openings | 1,456,380 B | 775.980 ms | 22.381 ms |
| One opening of the same 16 claims | 90,776 B | 47.446 ms | 1.516 ms |

That saves 93.77% of the **proof** bytes. If the verifier needs every full point and value transmitted separately, add 16 × 17 × 40 = 10,880 bytes to each line before framing. Selector bits can be implicit in an agreed layout. At 256 claims on this table, a naive explicit list already takes 174,080 bytes versus 92,076 proof bytes. The next compression target is reconstructible claim descriptions and values already present in the certificate. Retaining every individual terminal value is an explicit service. If the client needs only a single linear aggregate, state and prove that narrower claim deliberately.

[WHIR](https://eprint.iacr.org/2024/1586) supports constrained Reed–Solomon proximity. In [this implementation](../../dsig-v2/crates/dsig-whir/src/verifier.rs), the parameters, commitment, claim count and every ordered point/value enter the transcript before out-of-domain queries. The prover absorbs the OOD answers before drawing γ. Then the initial claim and weight are the same ordered power combination of all application and OOD terms. The [calculator](../../dsig-v2/crates/dsig-whir/src/schedule.rs) accounts for a bounded number of terms. A schedule label alone does not certify a larger application or adaptive reuse policy.

A consumer should check its expected list and contexts independently. Withholding a leg, changing an application ID, or moving a request to a different model version must change the parent statement or violate the expected list. The benchmark rejects a changed value, deletion and permutation under the original proof. A fresh proof of a shorter list is still a valid proof for that shorter list.

### Where this helps now

* [Bonsai](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs) already shares one weight opening across a block. The larger opportunity is to close several outstanding block or job requests at the same public checkpoint. Expose the application transcript through the last weight claim of each job. Bind the ordered job contexts and claims into a common opening transcript. Only then release any effects conditional on those claims. The existing prover chains the weight transcript back before it finishes activation openings. A multi-job wrapper must respect this dependency or redefine the transcript and reprove it. Already completed independent proofs cannot simply have that segment spliced out.
* A witness-holding prover can form a private stack before committing and open it once. [Shout](../../dsig-v2/crates/dsig-hypergraph/src/shout_lookup.rs) has three interleaved claim families. [Ring switch](../../dsig-v2/crates/dsig-ring-switch/src/prover.rs) places auxiliary claims at a common point and varying column selectors. Their exact selectors offer arithmetic reuse. Combining private wallet traces at an untrusted relay is a different trust model and receives no authorization from this experiment.
* Before batching across jobs, let each job keep its own authenticated request and a way to finish independently. A table holder who disappears before producing the opening can stall all users of that table. A transparent public checkpoint can be reconstructed only if the authenticated weights, codec and parameters remain available. A root alone cannot answer new queries.

## New prover path with identical bytes

At [round zero](../../dsig-v2/crates/dsig-whir/src/prover.rs) the prover contracts monomial coefficients against the point above the first k folded variables. For a Boolean high selector j, monomial coefficient block b contributes exactly when b is a submask of j. A frequent mistake would be to jump straight to monomial block j. Even for one selector bit, block 1 requires **both** the constant and linear coefficients. At selector 1 the polynomial 3 + 5x evaluates to 8.

The [new local dispatch](../../dsig-v2/crates/dsig-whir/src/prover/selector.rs) retains the original coefficient vector. It copies the active prefix, then applies a subset zeta transform along just the Boolean selector axes, adding the low half into the high half at each axis. Now block j equals the sum of those submasks. Contract the remaining coordinates with the original residue routine on that one block. The other coordinates can differ across all claims. Arbitrary selector order and repeated slots work.

For s selector bits and B coefficients per block, querying all 2ˢ columns at nonzero low coordinates originally takes 3ˢB mixed coefficient visits, since the sparse routine already avoids zero terms. After transforming, this part takes 2ˢB mixed visits, one copy of 2ˢB words and s·2ˢ⁻¹B base additions. For 256 columns in 2¹⁶ cells this is 1,679,616 versus 65,536 mixed visits plus 262,144 additions. The implementation does not claim that each saved visit costs an entire extension product.

The dispatch trims common trailing zeros, requires four or more claims, and estimates the actual number of skipped visits from the public points. It chooses the transform only if savings cover a unit charge per copy and addition. The temporary vector is bounded at 32 MiB and a failed reserve falls back. In the 2¹⁶ case the copy is 512 KiB. Large fully occupied model tables above 2²² cells keep the original path. A future tiling experiment should compare its memory traffic with maintaining the partially transformed table at checkpoint creation.

**Hiding boundary.** Application points have zeros in the additional blinding coordinates, so their monomial contributions lie in the original table. OOD points still use the complete polynomial with blinders. Nothing modifies the mask, commitment, query positions, transcript order or verifier. This does not add a multi-opening theorem. The [code's hiding argument](../../dsig-v2/crates/dsig-whir/src/zk.rs) covers one opening per blinded state. Reusing the same linear pad in two equations can reveal their difference. Repeated chosen multilinear evaluations can eventually reveal an entire table by querying its Boolean corners. Transparent reuse requires public data, or a separate justification for those disclosures.

### Differential measurements

Medians of three runs per arm, DSIG_THREADS=2, 2¹⁶ cells, k=5. The inner measurement includes OOD residues, allocating the copy, the partial transform and first sumcheck table construction. Whole opening excludes commitment and verifier. Each pair uses identical synthetic inputs and coins so proof bytes must match. Synthetic seeds must never be used for private work.

| Profile | Columns | Original → new inner ms | Original → new opening ms | Bytes, both |
|---|---:|---:|---:|---:|
| Everyday80 clear | 1 | 0.373 → 0.381 | 47.142 → 47.667 | 91,726 |
| Everyday80 clear | 16 | 0.739 → 0.352 | 47.042 → 47.028 | 90,776 |
| Everyday80 clear | 64 | 1.511 → 0.445 | 52.276 → 51.370 | 91,126 |
| Everyday80 clear | 256 | 4.181 → 0.990 | 54.456 → 52.901 | 92,076 |
| Everyday80 hiding | 64 | 2.094 → 0.722 | 50.656 → 46.877 | 103,130 |
| Standard128 clear | 64 | 1.452 → 0.730 | 45.572 → 45.763 | 135,290 |

The one-column control never selects the new path. The Standard128 full time went slightly up in this run. Shared arithmetic removes a measurable kernel cost. Merkle work and grinding still dominate. No EVM gas number follows.

## A verifier reduction for shared coordinates

The [terminal experiment](../../dreggference/scripts/shared_openings.rs.in) checks an additional identity against the exact [generic weighted sum](../../dsig-v2/crates/dsig-whir/src/sumcheck.rs). For a complete family of 2ᵈ selectors j, suppose the low point z is shared and the coefficient of j is γ^(a+bj). The family may be interleaved with others at stride b. Set ξᵢ = (γᵇ)^(2ⁱ). Its weight tensor is rank one, with global factor γᵃ and the following coordinate pairs.

| Coordinate | Weights (u,v) on the Boolean endpoints |
|---|---|
| Shared zᵢ | (1−zᵢ,zᵢ) |
| Selector bit i | (1,ξᵢ) |
| Zero padding | (1,0) |

For every head coordinate already folded at r, multiply by u(1−r)+vr. For each remaining coordinate, fold the final polynomial's adjacent **monomial coefficients** A,B as (u+v)A+vB. This formula needs no inversion and works even when 1+ξᵢ vanishes. It replaces 2ᵈ terminal evaluations by one homogeneous fold of the final coefficient table and one product over coordinates. A non-power-of-two range can be partitioned into aligned dyadic intervals. Only complete aligned runs with verified ordering and common low coordinates qualify. Independent OOD terms and nonconforming claims continue separately.

The experiment matches 128 cases including γ=0,1,−1, random γ, zero or one pad axis, two through eight selector bits and varying head/tail boundaries. It does not change deployed verification. In Shout, the Boolean and normalization families have common low coordinates with stride three. The reads have different address points. For an arbitrary list, the identity does not remove the need to read, bind and combine all claimed values. A prover-chosen missing entry cannot be silently completed with zero.

## Related reading and reproduction

[Mkhida and Iguider](https://eprint.iacr.org/2026/1469) study representation changes for multilinear sumcheck. [Arnon et al.](https://eprint.iacr.org/2026/448), §1.3, explicitly distinguish their univariate batch evaluation method from multilinear evaluation. [Couplet](https://eprint.iacr.org/2026/2106) explores polynomial-specific preprocessing for repeated queries using algebraic groups. Its timings and assumptions do not transfer to the Keccak path. [Canopy](https://eprint.iacr.org/2026/2790) moves vector openings into additional proximity claims, a potentially complementary reduction if the remaining Merkle costs dominate. The arithmetic here needs none of those protocol substitutions.

Run from the workshop root with an existing compatible dsig-field release rlib. The [driver](../../dreggference/scripts/shared_openings.py) instruments only a temporary copy of the WHIR source. The default finds the newest local release artifact. Pass `--rlib PATH` for a specific one. The test compares the exact verifier, serialized proofs and rejected statements for both dispatch choices.

```sh
DSIG_THREADS=2 python3 -B dreggference/scripts/shared_openings.py
```
