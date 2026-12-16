# Exact rounded argmax with two hidden endpoints

[Lean](../../hfhss/lean/Hfhss/BonsaiBand.lean) · [Bonsai head](../../scripts/epoch27/band_head.rs) · [Range and equality experiment](../../scripts/epoch27/band_fold.rs) · [Measurements](band-head.json)

The portable Bonsai head has a separate scale for every output row. Yet every row can be compared using **one common monotone function** of an integer. This lets us replace 248,320 separate inversions of the floating-point comparison with two integer endpoints per draw. The new formulation can keep the winner's score and row inside a proof. The experiment below checks the arithmetic with direct witness access. The [separate hidden proof](sealed-decision.md) exercises two actual proving systems on a smaller network.

## Keeping the checkpoint's arithmetic

Use the same signed ten-bit input x, prequantized group-scaled integer weights wⱼ, input scale s and column scales aⱼ as the [portable experiment](cox-decision.md). The run checks aⱼ = Aⱼ 2⁻³⁸ exactly for every column, with 0 < Aⱼ < 2²⁶. This is a property of this file. The unscaled integer dot dⱼ has magnitude at most 511 × 127 × 5,120 = 332,272,640, so the scaled integer vⱼ = Aⱼdⱼ lies between −M and M with M = 22,298,439,076,408,320.

The runtime first computes dⱼ s in binary64. That product is exact because the unsigned magnitude uses at most 29 bits and the binary32 scale has at most 24 significand bits. Multiplication by aⱼ then gives binary64 rounding of the exact scaled product and a final binary32 cast. For this positive normal s we write s = m 2ᵉ with m an integer. The common score function is

    F(v) = round32(round64(v m) · 2^(e−38)).

The integer v m fits signed i128. Its power-of-two rescaling in binary64 is exact in this domain. Casting v alone to binary64 before multiplying can introduce a second rounding. The checker preserves the original order and compares all bits against the reference logits. This assurance uses the unmodified activation and weight preparation, ordinary nearest-even floating-point conversions and the captured finite range.

## The certificate

For the claimed ID c choose L and U inside the integer score domain. Check L ≤ U, F(L) = F(U), and L = −M or F(L−1) < F(L). Then require

    v_c ≥ L
    v_j ≤ L−1   for j < c
    v_j ≤ U     for j ≥ c.

The last line includes c. Thus its score lies in the common rounding cell. An earlier ID must lose strictly. A later ID may tie. Conversely, take the first and last integer in the winner's actual rounding cell. All these inequalities hold. Only the left edge needs a strict boundary check. Requiring the right edge too gives a canonical full cell.

A difference of raw scores fails at a rounding tie. For example, raw scores 2²⁴ and 2²⁴+1 at unit scale both round to binary32 value 2²⁴. The lower ID wins even when its raw score is smaller. The [public threshold proof](argmax-proof.md) already handles that case by inverting each column separately.

The proof in Lean covers the interval criterion, both directions of exact selection and the bounded integer lifts under a common monotone conversion. It also checks the aggregate row bound for signed ten-bit inputs. Floating-point implementation agreement and the authenticity of the model, inputs, coefficients and openings are external obligations.

## One polynomial domain for the exclusions

Use the repository's [base field and challenge extension](../../dsig-v2/crates/dsig-field/src/lib.rs). The characteristic is p = 2⁶¹−2⁵⁴+1. For every valid ordinary row j the gap dⱼ* is L−1−vⱼ if j<c, and U−vⱼ otherwise. Put the lower gap v_c−L into the first spare row V = 248,320 of the padded N = 2¹⁸ rows. Represent each gap with five radix-4096 digits. Every valid gap is below 2⁶⁰. Every negative gap in the signed range maps above that range modulo p. The digit-range requirement matters. A field equality alone would accept wrapped or noncanonical values.

The extra row closes the winner claim without opening the winner's weight row separately. Write D for the digit reconstruction, E_i for a point indicator on the Boolean cube, P_k for the indicator of indices below k, and Z for v with zero padding. The required relations are

    D + Z = U P_V + (L−1−U) P_c       away from row V
    D(c) + D(V) = U − L.

The second equality enforces the lower gap because D(c)=U−v_c. On the real fixture a cell far above the true scores let a runner-up satisfy every upper bound. Removing this second equality accepted it. Restoring the equality rejected it.

For a point r in little-endian bit order, P_k(r) costs one multiplication per bit. Start with a=0. At bit i, replace a by a(1−rᵢ) if kᵢ=0, otherwise by 1−rᵢ(1−a). Two prefixes cost up to 36 multiplications. Evaluations of the individual row indicators are separate. This avoids stepping through the vocabulary at the verifier just for the tie rule.

## A transparent arithmetic control for the lookup

Bind all five digit columns and their combined 4,096-bin histogram H before drawing a pole s outside the range table. Bind the inverse columns Iₗ next, then draw the mixing coefficients. These are protocol requirements. The local executable supplies the tables directly, with independent test coins. The request-specific pole s here is unrelated to the activation scale.

With e = eq(ρ,·), independent random coefficients α, β and λₗ, sum the following over the padded Boolean cube.

    Σₗ Iₗ + e [ α Z + Σₗ λₗ ((s−Dₗ) Iₗ−1) ]
      + [ α(e−e(V)E_V) + β(E_c+E_V) ] D

The target is

    Σₜ Hₜ/(s−t) + α [ U P_V(ρ) + (L−1−U) P_c(ρ) ] + β(U−L).

All factors in the summand are multilinear or their products, with individual degree at most three. An 18-round cubic sumcheck sends three fields per round by deriving the missing evaluation at 1 from the previous claim. The endpoint uses the five digit and five inverse evaluations and one projected score. With an independently fixed model, the score is x dotted into the weighted sum of the rows Aⱼwⱼ. We computed this 5,120-entry image directly once for the 72 draws. Real interactive batching would need to fix every witness table and receive **all** corresponding round messages before revealing each shared coordinate. Sequentially publishing the point for the first request and reusing it on later statements would defeat that ordering.

There are 1,310,720 digit occurrences per draw. An invalid digit leaves a pole outside the public range set with a nonzero residue since the occurrence count is less than the characteristic. Under the stated binding order a conservative numerator degree for the rational identity after clearing denominators is 1,310,720 + 4,096 − 1. A single base-field test of that identity gives only about 41 bits by this bound. The extension-field control prices much larger challenges. Separate costs include the inverse identities, point tests, sumcheck, oracle binding, and any hash transform. No end-to-end soundness level is inferred from the challenge width.

The test accepts no direct witness modification as an input service. It compares the honest folded endpoint with a fresh model projection, checks a shifted terminal digit, and tests an out-of-range low digit compensated by subtracting one from its neighbor to preserve radix reconstruction. The compensated digit fails the rational lookup control.

## What the experiment omits from the transcript

The 54 field messages per draw are a count for the reduction. They exclude commitment and opening proofs, histogram verification, endpoint checks and authenticated input linkage. An exposed histogram, inverse values, unmasked sumcheck messages, or model evaluation may reveal information. The [masked PIOP](../../dsig-v2/crates/dsig-piop/src/zk.rs) is particularly relevant because it blinds column evaluations, lookup denominators and intermediate sumchecks. Its header documents the remaining proof obligations. The [slab](../../dsig-v2/crates/dsig-slab/src/hidden.rs) uses a binary extension and cannot accept this odd-characteristic transcript by a change of type alone.

A candidate closed-weight construction would certify a randomized representation of the pre-scaled operator at registration. For each fixed batch, authenticate one shared hidden readout input per draw, hide L, U and all lookup counts and intermediate values, and discharge the common score projection against the registered operator. Equality to the persistent model on each fresh proof is the unresolved cost. A transparent linear image of that operator is not an acceptable public cache.

## Measurement boundary

The [recorded head experiment](band-head.json) used 72 real rows from three portable 27B trajectories. It reproduced **17,879,040** original logits bit for bit and rejected all 72 runner-up IDs. The widest observed cell spanned 54,855,222 integer ticks. The unrounded and rounded winners happened to coincide on this sample. The signed tie counterexample still requires the band for exactness on every allowed input.

Of all the upper gaps, 17,879,011 exceeded the two-limb range. The largest was 1,077,919,996,456,338. Twenty-four bits would describe a different numeric contract. The measurements include no outside recovery of the two private endpoints. A prover saw the true scores to choose the correct cell.

One Ryzen core ran both modes, including overflow checks. One degree-five lane spent 4.343 s projecting W and 57.938 s on digit construction, lookup arithmetic, folds and the terminal control. Four independent base lanes spent 3.872 s and 30.789 s respectively. A pass over the matrix per lane was charged. They agree on every numerical control. These single-run fold timers exclude loading, the trunk, dense head computation, endpoint searches, negative controls, commitments and masking. The raw cubic messages alone would cost 2,160 versus 1,728 bytes per draw. For sound amplification each base lane must have fresh independent coins and the same false statement must be fixed across lanes. Reopening a masked object several times also creates a separate joint-privacy obligation. The measurements do not establish equal end-to-end assurance.

The common projection is only reusable *within* a cohort that is bound before any shared challenge. The [open-weight cohort implementation](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/open_weight_probe/cohort.rs) already offers a useful arrangement of request-ordered rows without sharing recurrent states. Its auditor sees activations. A closed version would have to keep that storage and the component proofs private.

## Reference comparison

We inspected [Sable's final logits](https://github.com/moonmath-ai/Sable/blob/d12cc4a301fc8e3cc4dd48b2871552e5b5c50ce3/zk/llm.py#L1572-L1590), [domain composition](https://github.com/moonmath-ai/Sable/blob/d12cc4a301fc8e3cc4dd48b2871552e5b5c50ce3/zk/domain.py#L1-L18) and [lookup leaves](https://github.com/moonmath-ai/Sable/blob/d12cc4a301fc8e3cc4dd48b2871552e5b5c50ce3/zk/gkr.py#L89-L112). The transferable ideas are explicit tie semantics, shared sumcheck domains and avoiding materialization of large intermediate trees. [Sable](https://arxiv.org/abs/2611.14083) defines its own integer forward pass. Its 92.5 s result covers a 4,096-token Qwen2.5-32B proof on an RTX PRO 6000. The authors report proving cost of 41–50× serving. [zk-Sable](https://arxiv.org/abs/2612.01392) hides other clients' statements and the inner trace while assuming public model weights. Neither benchmark is a measurement of this Bonsai relation.

## Reproduce

With the same pinned GGUF and private 72-row capture as [the earlier experiment](cox-decision.md), build on Linux with AVX512 VNNI and ABI-matched dreggference-node and dsig-field libraries. Use `--cfg base_only` to measure four sequential base-field repetitions. The default uses one extension-field test.

```sh
rustc +1.99.1 -O -C strip=debuginfo -C target-cpu=native -C overflow-checks=yes \
  --edition=2021 -L dependency="$deps" -L dependency="$release_deps" \
  --extern dreggference_node="$node" --extern dsig_field="$field" \
  scripts/epoch27/band_head.rs -o "$private/band"
swarm-build taskset -c 11 "$private/band" "$model" < "$capture"
(cd hfhss/lean && lake build Hfhss.BonsaiBand)
```
