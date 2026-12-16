# Certifying a draw and bounding its law

16 December 2026 · [Arithmetic control](../../../scripts/epoch27/syndropil/sampling.py) · [Trajectory budget](../global-minimum.md)

A single trajectory can certify **the exact draw for the assigned random tape**. A local logit bound can also certify the conditional probability vector at that history to tolerance. A whole-law guarantee requires another argument. For the synthetic machine below we can give one from a uniform cap on rounding, without traversing the tree.

## A sampled token as an ordinary margin

Register temperature T > 0, vocabulary size V, a fixed order and tie rule, and a signed integer table G of M = 2ᵇ entries in units 1/S. A draw has one independent uniform b-bit word rᵢ per ID. Choose the lowest index maximizing

    zᵢ / T + G[rᵢ] / S.

This is the exact reference rule, including ties. It changes a release that previously specified inverse CDF or nucleus sampling. The same tape works with any proposal y. If ‖y−z‖² ≤ D on logits and the proposed noisy winner leads the other noisy scores by m, accept when

    m > 0   and   T² m² > 2D.

The noise cancels in each score difference and the norm of a pairwise difference functional is √2. Equality is unsafe. With equal noises and T = 1, proposal (−1,1) and reference (0,0) meet equality but pick different IDs. For a linear head on a bounded hidden error, use the squared norm of each corresponding row difference in place of 2. Include numerical head error separately. Add the noise to the readout only.

A prover need only show the claimed ID exceeds **every** rival by a positive lower margin passing the test. No sort, normalization, or exponential gate is needed. If the test abstains, refine or replay the same tape against the **same prefix**. Replacing a difficult draw by a fresh draw biases the law. Induct on the first possible wrong ID, binding the actual continuation and every earlier error. A correct ID alone never licenses restarting a hidden-state bound at zero.

## How close is that finite law to softmax?

Let g(u) = −log(−log u). Register a table approximating g((r+½)/M) to absolute error δ. The ideal continuous Gumbel rule has law softmax(z/T), since −log Uᵢ divided by exp(zᵢ/T) are independent exponential clocks with those rates. See [Angel and Spinka, coupling II](https://arxiv.org/pdf/1903.00632#page=6) and [Coupling without Communication, §1.1](https://arxiv.org/html/2408.07978v4).

Couple rᵢ = floor(M Uᵢ) to independent continuous uniforms. Replace one coordinate at a time. Conditional on all other scores there is one fixed threshold for this coordinate to win, possibly inclusive. The rounded decision lies between two midpoint-grid tests with thresholds shifted by ±δ. Each grid cut differs from its corresponding continuous uniform cut by at most 1/(2M), including ties. The Gumbel density is at most 1/e. Both cuts therefore lie within 1/(2M) + δ/e of the original uniform cut. Even allowing arbitrary behavior between them, the rounded and continuous decisions can disagree on both sides if the table is nonmonotone. For a **nondecreasing** table the rounded event is itself one cut, giving

    P(different ID) ≤ ε = min(1, V (1/(2M) + δ/e)).

This also bounds total variation (TV). Check monotonicity at registration. For V = 16, b = 16, S = 2²⁴ and nearest rounding, δ = 2⁻²⁵ gives ε < 0.00012225 per draw. Through 64 draws, couple only until first disagreement. Conditional on a common prefix the same bound applies, so TV ≤ 1−(1−ε)⁶⁴ < 0.00780. No independence of the successive *errors* is needed. Independent fresh words given the past are essential. These figures do not transfer to a large vocabulary unchanged.

## Which KL, and on which histories?

Write q = softmax(y/T), p = softmax(z/T). Both KL(q ‖ p) and KL(p ‖ q) are at most D/(4T²). They are the two orientations of the log-sum-exp Bregman divergence. Its Hessian in a unit direction gives the variance of that direction's coordinates under the softmax weights, at most range²/4 ≤ 1/2. Integrate the second derivative with weight 1−t. Thus a verified bound at the reached prefix gives conditional TV ≤ √(D/8)/T by Pinsker. This compares two ideal softmax laws. A finite table with bounded support can make a sufficiently far-behind ID impossible, hence KL(ideal ‖ finite) can be infinite even for arbitrarily small TV. Neither comparison establishes calibration to real-world outcomes.

For the joint ideal laws Q and P the chain rule sums **Q-history expectations** of KL(q ‖ p). Reversing direction also reverses the history measure. Compute both conditionals at the *same token history*, each with its own properly linked internal state. For a counterexample let the first bit be fair in both models. After zero both use another fair bit. After one Q emits zero surely and P emits zero with probability η. A trajectory starting with zero sees zero conditional discrepancy everywhere. Joint KL(Q ‖ P) = ½ log(1/η), KL(P ‖ Q) = ∞ for 0 < η < 1, and TV = (1−η)/2.

Here is the extra ingredient for the [rounded Walsh machine](../global-minimum.md). After n = 64t layers with f fractional bits, there are at most 64n odd pairs on **every** branch. With feedback by permutation and no state reset the squared error is bounded by

    Dₜ ≤ n (64n) / (2 · 2^(2f)).

This cap applies to any fixed common ID sequence. At f = 12, T = 256, summing Dₜ/(4T²) through t = 64 yields 0.00266552 nats rounded up in either direction. Joint ideal TV is below 0.03651. By triangle inequality the rounded machine with finite noise is within 0.04431 TV of the exact machine with continuous noise. This is an ex ante statement about always running the specified rounded algorithm. The exact-draw certificate instead targets the exact machine with **finite** noise, whose own continuous-law cost is below 0.00780. A single observed spill count cannot replace the cap in this argument.

## Couplings do not specify the assigned sampler

At a common history with local TV d, a maximal coupling disagrees with probability d. Fresh shared continuous Gumbels disagree with probability at most 2d/(1+d) by [Angel and Spinka](https://arxiv.org/pdf/1903.00632#page=6). Both constructions can be applied causally, with fresh randomness based only on the shared past until divergence. For uniform bounds dₜ, multiply the corresponding lower bounds on conditional agreement. An arbitrary coupling preserving one-time marginals may change the transition law. Fair bits copied versus flipped at the second step have identical marginals and disjoint path supports. Even a causal coupling with correct conditionals need not agree with the registered map from tape to result.

For example, start uniform over V ordered IDs and move the last atom to the first. TV is 1/V, yet shared inverse-CDF sampling disagrees on (V−1)/V of the tape. At V = 16 the script checks 15 of 16 cells change. If inverse CDF is already required, use the registered rule directly. For an assigned midpoint u and proposed winning interval [a,b), a TV budget ρ between candidate and reference suffices when a+ρ ≤ u < b−ρ. A sharper KL(q ‖ p) test takes a < u < b and demands a budget strictly below both binary divergences kl(a ‖ u), kl(b ‖ u) by data processing and monotonicity in the second argument. Omit fixed endpoints 0 or 1 only when the corresponding reference endpoint is structurally fixed. [Hyperion](https://aclanthology.org/2026.acl-long.644/) studies encrypted inverse-transform sampling. An approximate encrypted comparison needs its own error accounting and integrity check.

## One carried trajectory

Run `python3 -B scripts/epoch27/syndropil/sampling.py` from the root. Width 128, 64 fixed signed Walsh/GroupSort layers **per draw**, 64 draws. Rotate by the previous ID and read the first 16 coordinates. The reference carries exact dyadic numerators through denominator 2⁴⁰⁹⁶. The integer proposal checks parity, inequalities and cumulative rounding charge. At step t with A cumulative odd pairs and integer score gap h in units 1/(2ᶠ T S), the test is h² > S² · 64t · A.

| Fractional bits | Matching IDs | Certified positions | Certified uninterrupted prefix |
|---:|---:|---:|---:|
| 0 | 51 | 1 | 1 |
| 4 | 60 | 25 | 11 |
| 8 | 64 | 60 | 32 |
| 10 | 64 | 62 | 45 |
| 12 | 64 | 64 | 64 |
| 14 | 64 | 64 | 64 |
| 16 | 64 | 64 | 64 |

On abstention the script supplies the exact token, carrying forward the approximate state and **all** accumulated error. This is one synthetic fixture. The table generator encloses each Decimal logarithm by adjacent representable values and checks the rounding cells. The reproducible pseudo-random tape tests arithmetic only. The script computes both paths and checks all bounds, with no cryptographic proof or trained-model result.

## What to bind and pay for

* Before sampling, pin release, arithmetic, request, initial state, order, table, temperature, length or stopping rule and a unique tape allocation. An honest client can send a fresh full tape in the request. A public audit of unbiased assignment needs a separate trustworthy source fixed to the job, plus accounting for missing responses. A provider answering only when a fair bit is zero produces valid receipts with severely biased completed results. A commitment alone proves no uniformity. A short seed with deterministic expansion changes the independence assumption to a computational one.
* The provider and ordinary host see the prompt, model, tape, states and tokens. For confidentiality from an outside verifier, a zero-knowledge relation could bind client-authorized tape commitments, hidden trace, all score comparisons and feedback, and the exact output ciphertext to the client's registered key. Only the client decrypts among external parties. Include a bound final-state commitment for continuation, or the certified approximate state and its carried error if that is the contract. Pad lengths and hide fallback choice if those must be private. Input secrecy from the host demands separate confidential execution. Bind all claimed wires before independent proof challenges. Sampling words cannot double as unpredictable proof challenges.
* For a public tape, the checker can precompute offsets. A hidden tape requires 16 bound lookups per draw. The readout adds 16 offsets, 15 rival inequalities and a margin test for a known winner, plus selection work if hidden. It adds zero model matrix passes. The table fits 256 KiB as int32. The full tape costs 2,048 bytes and the fixed-length IDs pack into 32 bytes. A streaming clear scorer needs only the leading two scores and IDs beyond its input, or 64 bytes for the 16 int32 offsets if buffered. Retaining the tape or its binding permits replay. The slower checker still needs the linked layers, cumulative bound and decisions or a proof of them. Exact fallback can require replay from the start. No per-token round trip is required for a client-supplied block tape. Proof bytes, private witness memory and relative proving time are unknown.

A useful next test for the [hidden decision graph](../lossless-proof.md) is to substitute public offsets for its greedy comparison and then charge the extra hidden lookups separately. Force equal noisy scores, a swapped tape position and a bad carried state. Test that only the tie activates exact fallback and that neither malformed binding can be accepted.
