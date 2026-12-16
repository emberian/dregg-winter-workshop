# How far does one private adapter reach?

**Read public features from any depth. Keep the first write into the public computation as late as possible.** An early write can make every subsequent activation depend on private weights. An auxiliary computation that only reads the trunk and changes the eventual decision can leave the whole trunk publicly replayable. These are different model releases.

[Executable](../../../scripts/epoch27/syndropil/private_split.py) · [64-layer public replay](../trajectory-replay.md) · [Private weight openings](weight-openings.md)

## A private write inside Bonsai

Take a public prompt and public greedy IDs. The verifier may reconstruct everything computable from those and the public release. The provider and its machine operator see the private adapter and all states. Suppose the proof should reveal no intermediate values depending on that adapter. Consider a rank-8 correction parallel to one FFN down matrix, added to its output before the residual addition. Its two factors need 8 × (17,408 + 5,120) = **180,224 coefficients**, independent of depth. One application generates eight bottleneck values and 5,120 corrections. The original down product is public at this first write.

Now follow the dependencies. Even the next *public* normalization and projection consume the corrected hidden row. A later attention or DeltaNet layer can carry that dependence to future positions after the next input ID becomes public. A proof of just the correction cannot authenticate that continuation. Condition each step on the actual prior IDs, as in the [cache substitution control](../trajectory.md).

From the [256 measured matrix shapes](../trajectory-precision.csv), the seven-ID prompt and 64 decisions give 70 trunk positions. For the conventional full forward trace, these are the **subsequent frozen trunk projections with potentially private inputs**. Number layers from zero.

| First correction after FFN down | Matrices | Distinct matrix entries | Output scalars over 70 rows | Multiply-accumulates over 70 rows |
|---|---:|---:|---:|---:|
| 0 | 252 | 23,944,232,960 | 268,656,640 | 1,676,096,307,200 |
| 31 | 128 | 12,163,481,600 | 136,478,720 | 851,443,712,000 |
| 62 | 4 | 372,244,480 | 4,157,440 | 26,057,113,600 |
| 63 | 0 | 0 | 0 | 0 |

All four still feed a hidden final normalization and 64 × 248,320 head scores, another 81,369,497,600 dense terms. Even a last-layer write has this consequence. Its prefill-only corrections can be skipped for greedy decisions if no later state uses them. At layer 0, saving every subsequent projection input and output as 32-bit values costs 1,670,717,440 bytes before caches, nonlinear witnesses, the head or commitments. Streaming can discard and recompute.

These are structural dependency counts, neither a lower bound on proof size nor a count of secret-by-secret multiplications. Public matrices act linearly on *bound* secret integers before rounding. One fresh projection per frozen matrix can share a scan across a bound block under the [row identity](../trajectory.md#what-a-repeated-operator-reveals). It still needs the correct hidden inputs, outputs, scale, conversion, state and nonlinear relations. We did not execute a modified internal adapter.

## One exact change to the release

Use the portable base model through its finite binary32 logits b. For each draw the public verifier derives the ordered top 33 by decreasing score, lower token ID first. Give **ranks** 1–32 private corrections. The best unchanged token, rank 33, competes too. The release fixes this routing, the positive integer q and two secret sign matrices A and B. With x the public 5,120 signed ten-bit [readout coordinates](../cox-decision.md), define

    z = A x                  A has shape 8 × 5,120
    δ = B z                  B has shape 32 × 8
    score(j) = bⱼ + δⱼ/q     δⱼ = 0 outside the first 32 ranks.

Subscript j uses the rank assigned to token j. The sum is **exact rational** after the base rounding. There is no extra binary32 rounding. The output is the smallest ID maximizing that score. This design can change the winner only within the top 33. It does not reproduce arbitrary dense LoRA.

Reject a claimed c outside those 33. For each of the other 32, the verifier computes t = q(bⱼ − b꜀) as an exact dyadic and checks inside the proof

    δ꜀ − δⱼ ≥ floor(t) + 1      if j < c
    δ꜀ − δⱼ ≥ ceil(t)           if j > c.

The strict case prevents a smaller ID from winning a tie. All omitted rows lose to rank 33 under the same total order. Without the outsider, three equal base scores and corrections (−1,−1,0) on two supported slots would falsely certify ID 0 instead of ID 2.

For |xᵢ| ≤ 511, every |δⱼ| ≤ H = 20,930,560. A public threshold above 2H immediately rejects and one at most −2H needs no check. For each row the public value 8‖x‖₁ can tighten H. Otherwise a nonnegative slack fits 27 unsigned bits since 4H = 83,722,240. Enforce this range in a prime field of characteristic greater than 2²⁷ + 4H, with signs and inputs bound. Then a negative slack cannot wrap into the accepted range. This eliminates private floating-point comparisons in this specific model.

### What the experiment establishes

We used one deterministic, untrained sign pair on the [three public 24-draw sequences](../epoch27-teacher-exact.json). The script compares the exact inequalities for **all** candidates against full-vocabulary maximization, checking that every corrected binary64 control score equals its exact rational value. All 504 tests agreed across seven scales. The small enumeration checks 2,025 additional cases including ties, plus the omitted-outsider failure.

| q | Changed decisions on 72 recorded base prefixes | First changed draw, zero-based, coffee / garden / ice |
|---:|---:|---|
| 2¹² | 41 | 1 / 1 / 0 |
| 2¹⁴ | 7 | none / 20 / 9 |
| 2¹⁶ | 2 | none / 20 / 10 |
| 2¹⁸ | 0 | none / none / none |

Each sequence is valid under the adapted policy through its first changed decision. Later rows use the old prefixes and test only individual decisions. At q ≥ 2¹⁸ all three complete sequences remain valid on the tested scales. No outsider won in these captures. This tests arithmetic and influence, with no training or quality claim. The fixture weights are reproducible and public.

Could public bounds alone certify some decisions? At each of the four scales above, the row-specific bound left all 2,304 comparisons for the true winners. We then weakened the adapter further. At q = 2²⁰, 2²² and 2²⁴ no choice changed, the bound left 370, 32 and 7 comparisons respectively, and 30, 51 and 65 of 72 decisions needed no private computation to certify. The shortcut helped here only where this untrained correction had no measured effect on IDs.

## Release work and query work

* **Once per release**, pin the public checkpoint, graph, exact numerical contract, rank ordering, q and a hiding, binding commitment to all 41,216 signs (5,152 packed bytes before commitment overhead). Check sign membership once if the registration proof and every use enforce the same committed values. The [opening design](weight-openings.md) must also connect those values to the arithmetic field used here. Otherwise repeat the sign checks and binding per proof.
* **Generation** uses ordinary public inference plus 41,216 signed terms per draw and public top-33 selection. Return the ordered IDs, 256 bytes for 64 draws, plus request and proof material. For a deferred proof, 64 rows of eight z and 32 δ at four bytes each take 10,240 bytes, or 160 bytes live for one row. These exclude public state, weights, transcripts and proof scratch. The public x rows take 655,360 bytes as i16 if retained.
* **Verification** replays the public model on the prompt followed by every claimed ID except the last. Check each decision using its own actual prefix. One 64-decision public replay uses a 70-row call to each of 256 trunk matrices. The reference harness evaluates the head on the final row and separately on the preceding 63 draws. Replace its base argmax comparison with the adapted relation. The [prior clear run](../trajectory-replay.md) measured 16.04 s versus 24.82 s serial on the same packed implementation, before any adapter or proof. The verifier needs the weights and full public replay budget. The private relation for 64 decisions adds 2,621,440 public-by-secret linear terms, 16,384 secret-by-secret products and up to 2,048 range checks. A direct 27-bit decomposition uses up to 55,296 slack bits. Linear terms still cost work.
* **Binding and retention** require a fresh job, release pin, public prompt or authenticated starting state, ordered output sequence, length, greedy policy and stopping convention. Fix all claims and committed witnesses before using shared random challenges. Keep bottlenecks, corrections and openings hidden. The base cache for continuation can be replayed publicly from the accepted history. No private recurrent cache survives this design. A noninteractive receipt could accompany the IDs with no per-layer network exchanges. No such proof was run here. Proof bytes, actual rounds, runtime and memory remain unknown.

When the input must also be hidden from the provider, this plaintext construction needs a separate confidential evaluation protocol. When only the client knows the prompt, giving a third-party verifier a prover-chosen x would lose input binding.

A deeper variant can read public quantized features xₗ from many layers into z = Σₗ Aₗxₗ without changing any trunk state. At 64 layers of width 5,120 this costs 2,621,440 private signs for the Aₗ and the same number of public-by-secret terms **per draw**, with a 64-fold larger worst-case H for the same coordinate bounds. Public routing is essential to this accounting. Hidden expert IDs or support require [private selection and tagged return](../route-cost.md), and a private prompt removes the verifier's public reconstruction.

[ZKLoRA §3 and Figure 3](https://arxiv.org/html/2501.13965v1#S3) exchange partial activations and adapter deltas. The authors' [v2 implementation contract](https://github.com/bageldotcom/zkLoRA#zklora-efficient-zero-knowledge-proofs-for-lora-verification) pins the adapter manifest and checks the quantized delta for the exchanged values. That can suit a verifier allowed to see the delta. Here even a single exposed internal delta gives the verifier information beyond the winning ID. Neither interface makes a plaintext prover blind to the model or prompt. Outputs themselves can reveal information across queries. We make no adaptive privacy or physical execution claim.

The outsider reduction certifies greedy IDs. A probability law also needs normalization over all untouched scores and specified sampling arithmetic. In this variant public replay can supply untouched mass under an additive exact rule. A different sampler, hidden reasoning tokens or a claim about the provider's actual trace needs its own relation. A useful next test is to train the read-only branch against an in-trunk adapter at the same parameter budget. Measure task loss, top-33 coverage on adapted prefixes, and an actual proof including repeated weight binding.

### Reproduction

Run `python3 -B scripts/epoch27/syndropil/private_split.py` for the shape counts and small controls. For the real comparison add `--capture PATH` using the [refine_head capture instructions](../cox-decision.md#reproduction). The 72-row local capture had SHA-256 `2b0b738282044c501b6a5e9cc6c307af765678e4c5c859724471cf29c594aafb`. The script emits aggregate results only.
