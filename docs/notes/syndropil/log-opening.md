# A logarithmic opening with a hidden value

[Run the endpoint](../../../scripts/epoch27/log_opening.py) with
`python3 -B scripts/epoch27/log_opening.py --widths` and libsodium. It uses the
[direct control's](weight-openings.md) Ristretto bases G, H, U, scalar field P,
independent row blinds and verifier-pinned releases. It accepts public linear
queries, including multilinear basis vectors. The [private decision](consumer-bridge.md)
uses its exact output points.

## What gets folded

For matrix k the verifier knows the rows' commitments, left coefficients and
live width. Each uses the prefix of one common right vector R. Commit to
each scalar yₖ = Lₖᵀ Wₖ R with fresh randomness γₖ as Eₖ = yₖ U + γₖ H.
Hash the request context, R and the ordered tuples of release pin, width,
left query and Eₖ before deriving any mixing coefficients αₖ and a nonzero
scale λ. One matrix uses α = 1. For several matrices the verifier computes

    C = Σₖ αₖ Σᵢ Lₖᵢ Cₖᵢ,   E = Σₖ αₖ Eₖ,   T = C + λ E.

The prover has the corresponding combined vector v (zero-extended columns)
and combined blind b, including λ times the blind of E. Put Bⱼ = Gⱼ + λ Rⱼ U.
The invariant is T = ⟨v,B⟩ + b H.

At each round split at the largest power of two strictly below the current
length. Send two points with fresh independent uniform a and d.

    L = ⟨v_right, B_left⟩ + a H
    J = ⟨v_left, B_right⟩ + d H

Only paired indices contribute. After absorbing both points, derive nonzero
x. Replace T with T + x L + x⁻¹ J. Fold v to v_left + x v_right, B to
B_left + x⁻¹ B_right, and b to b + x a + x⁻¹ d. Unpaired left slots survive
unchanged. The verifier computes the final B directly from the coefficients
of the original generators. Both sides do linear group work in the width.

At length one prove knowledge of the two coefficients of T in (B,H) by
a Schnorr representation proof. By default also prove knowledge of E in
(U,H), with independent masks. Hash the entire preceding state and both
announcements before their common challenge. The wire contains the Eₖ, the
ordered round pairs, the announcements and two canonical scalar responses
per announcement. Verifier inputs determine every length. The verifier
validates points, scalar encodings, row order and pins before accepting.

### Why check knowledge of E separately?

For R = (3,5) and d = (5,−3), adding ⟨d,G⟩ to E and λ d to v preserves the
fold invariant. The test constructs this transcript. It passes the bare fold
and fails the standalone check with the original scalar opening. Use
`external_opening=True` only when another mandatory check establishes knowledge
of openings of those very Eₖ. The shortened packet cannot stand alone.

For intuition in the interactive protocol, two distinct leaf challenges for
the same announcements recover both pairs of coefficients by subtraction.
At a fold, three distinct nonzero x give an invertible system in 1, x, x⁻¹.
Combining the three child representations with the weights selecting the
constant term gives a parent opening. Use those weights on the child vectors
for the left half and multiply by x⁻¹ for the right half. Comparing the root
opening with the enrolled rows and opened E forces the vector and scalar
equations unless one obtains a generator relation. To get individual Eₖ
openings from aggregate proofs one needs enough independent mixtures with
the same endpoints. A fixed nonzero vector of scalar discrepancies cancels
with probability 1/P under an independent uniform mix.

Each cross point has a fresh H mask. At fixed public history and consistent
openings, the transmitted Eₖ and round points each determine their respective
blinds uniquely. For a fixed challenge rule, each accepting pair of leaf
responses determines its masks uniquely. This counting observation assumes
honest independent fresh coins on every invocation. It gives no protection
against timing leakage, reused masks or malicious disclosure. The interactive
algebra supplies no Fiat–Shamir extraction, joint zero-knowledge or composition
theorem. The scripts use domain-separated hash challenges, variable-time code
and trusted synthetic registration.

## Measured sizes

On M2 Max, Python 3.15.2, the standalone medians of nine trials after one
warmup included a repeated point and history-dependent queries.

| Shape | Direct bytes | Folded bytes | Prove ms | Verify ms |
|---|---:|---:|---:|---:|
| 1 × 1 | 192 | 224 | 0.38 | 0.62 |
| 3 × 5 | 320 | 416 | 1.75 | 1.42 |
| 16 × 32 | 1,184 | 544 | 6.62 | 3.86 |
| 4 × 256 | 8,352 | 736 | 44.07 | 15.87 |

For K endpoints of maximum width n this construction uses
32(K + 2⌈log₂ n⌉ + 6) bytes standalone, dropping 96 bytes with an external
opening check. The earlier Hyrax estimate counts a different terminal proof.
The optional width run used the [256 recorded input widths](../trajectory-precision.csv),
maximum 17,408, with **one synthetic two-entry sparse row per width**. It
emitted 9,344 bytes standalone (2.816 s proving, 1.239 s verifying) and 9,248
bytes with the opening check external (2.805 s, 1.258 s), excluding any
consumer cost. The full 3,899,392 rows, their registration, trace,
sumchecks and nonlinear computation are outside those measurements.

The control also tests unequal widths, different enrollment, changed weights,
context replay, query and endpoint order, malformed encodings, mutations at
every packet slot, and opposite scalar errors with a newly built transcript.
