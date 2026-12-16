# Can previous head scores certify the next greedy token?

[Code](../../scripts/epoch27/reuse_head.rs) · [Counts and line sweeps](reuse-head.json) · [Capture protocol](cox-decision.md)

The 72 exact portable head inputs from coffee, garden and ice span 17,879,040 token scores. Reusing the previous row's exact scores and weight norms eliminated only **0.032%** of these dots. The median cosine to the previous hidden direction within a prompt was 0.516, and the largest was 0.781. Even after projection onto every earlier query in all three prompts, the median relative residual norm was 0.659. The head sees substantial new information at each step.

All counts include the known candidate, which must be recomputed. Each bound must use authenticated weight metadata, activation, scale and cached products. Screening a row with an untrusted norm or score can erase the true winner. This experiment measures arithmetic selectivity, with no proof or privacy mechanism. The dense reference reproduced every captured logit bit. In each of 72 wrong runner-up controls the real maximum survived screening.

| Cache and rule | Exact dots still required | Removed |
|---|---:|---:|
| Weight norms alone | 17,879,040 | 0% |
| Previous in same prompt | 17,873,322 | 0.032% |
| Nearest earlier direction across prompts | 17,783,275 | 0.536% |
| Intersect every earlier single-anchor bound | 17,783,263 | 0.536% |
| Joint fit to every earlier row | 17,371,723 | 2.837% |
| Fully evaluate every eighth row and use last anchor | 17,875,861 | 0.018% |
| Fully evaluate every eighth row and fit all saved anchors | 17,870,729 | 0.046% |

The first four reuse rules assume every earlier score was available. Skipping dots would ordinarily remove inputs to later checks. The last two policies price nine dense fills and retain their results. One complete cached score vector is 993,280 bytes at int32. The joint fit also needs a dense pass over every cached vector. None of these savings justifies that pass on this fixture.

## Integer certificates

For a current signed ten-bit row x, an earlier row u, integer weight vector w and cached s = u·w, let d = u·u and r = x·u. Orthogonal projection implies

    d (x·w) ≤ r s + sqrt((d ||x||² − r²) (d ||w||² − s²)).

Binary search finds the first integer T whose ordinary rescaled binary32 output beats the exact candidate under the original token-ID tie rule. For dT > rs we can reject a challenger when (dT − rs)² exceeds the product under the root. All comparisons use signed integer arithmetic. The largest head dot magnitude is at most 511 × 127 × 5120, and d ≤ 511² × 5120, so the squared products fit i128.

For many anchors, a floating-point least-squares fit proposes integer coefficients a at denominator C = 65,536. Compute the residual e = C x − Σ aᵢ uᵢ exactly. For each column, C (x·w) ≤ Σ aᵢ sᵢ + ||e|| ||w||. A poor fit raises cost without granting any numerical tolerance. The implementation checks coefficient limits before integer arithmetic. These bounds are sufficient and can be loose.

## An architecture where score reuse works

Constrain a hidden direction to a normalized interpolation of two cached integer anchors x and u, followed by nearest integer rounding. For D = 524,288 and t = n / D form z = (D − n)x + n u, m = max |z| > 0, q = round(511 z / m), ties away from zero. The positive readout scale is the linearly interpolated endpoint scale multiplied by m / (511 D) and rounded to binary32. This synthetic path recovers both captured endpoints. It does not claim that the network computes its intermediate points.

With **exact integer** endpoint scores p and s, compute

    center = floor(511 ((D − n)p + n s) / m)
    radius = ceil(sqrt(5120 × ||w||²) / 2).

Then center − radius ≤ q·w ≤ center + radius, since the rounding residual has Euclidean norm at most √5120 / 2 and q·w is an integer. Every rounding choice used by the actual readout is fixed. For each point the verifier picks the largest rescaled center, opens that row exactly and opens every other row whose rescaled upper bound can beat the first exact score. It returns the exact best of those rows. The overlap column instead compares against the center winner's lower bound, before any opening. Both counts include the center winner.

The certificate used **1–3 exact dots** per query on 4,212 sampled inputs. This still reads two dense cached int32 score vectors, all weight norms and column scales, and forms every center. The sparse part is reading and computing the original 5,120-element rows. Verifying the representation of q and the two anchor scores is separate. Changing a trained architecture to enforce this restriction would need a quality test.

| Base → previous draw, zero-based capture index | Dots over 2,106 points | Worst | Center wrong | Full dense controls |
|---|---:|---:|---:|---:|
| Coffee 19 → 18 | 5,206 | 3 | 45 | 68 |
| Garden 25 → 24 | 2,460 | 2 | 0 | 65 |

Sample t = 0 to 1/8 in steps of 1/8192, then to 1 in steps of 1/64. Add 1,025 consecutive ticks at spacing 1/D around the predicted crossing of the two endpoint winners. This oversamples a difficult region deliberately. Every 1/64 point and every observed winning-ID change received a separate dense VNNI check of all 248,320 bounds, the winning score bits and the ID. Cost counts exclude those diagnostic checks and the extra dots used only to plot the two score gaps.

**Coffee has a small reentrant decision interval.** The winner changed from 11190 to 264 at n = 256454, returned to 11190 at 256466, then switched to 264 at 256469. Each step into a new winner moved two coordinates by a single unit each. The center kept predicting 11190 until near its single crossing at n = 256502. In garden a third token, 248046, won between the start and end winners. The first observed bin changes in coffee and garden were at n = 704 and 576 respectively. Reported transitions are sampled. The integer quantizer and final floating-point conversion give finite discontinuities, without evidence of chaos or a fractal boundary.

## Reproduce

Use the same [private capture and pinned model](cox-decision.md#reproduction). On the AVX512 VNNI host with the same node dependencies and resource wrapper, replace `refine_head.rs` with `reuse_head.rs` in the compile command. Run `./reuse_head "$model" <capture >reuse-head.json`. The capture stays local. The JSON contains the 72 natural-query counts followed by the two line sweeps with their column names.
