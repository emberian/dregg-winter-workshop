# What does a publicly checked encrypted projection cost?

The [stream](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs) already
reduces its lattice operation to **one exact linear map**. For a fixed
matrix, public seed and profile, set

    q = 288230373735792641
    x = [B_in | vec(ksk_b)]      L = [W ; H′ᵀ]      y = b* = x L mod q.

Use the corresponding upload for each row. Never reuse secrets across
queries to the same layer. This proves the worker's response to an encrypted
input, assuming the registered map is correct. The client still owns the
prompt encoding, decryption and nonlinear steps. Independent promises
about Y = B_in W need their own check. The [serving path](../../dreggference/docs/SECURITY_MODEL.md)
uses a private sketch, signed receipts and disputes.

## Where a code change works

The [experimental public verifier](../../hfhss/crates/dark-pouw/src/request_ceremony.rs)
builds this augmented L in `RaaStreamPublicLayer::precompute`. For a
single layer let E₁ and E₂ be linear encoders acting on columns. It commits
to A = E₂ L E₁ᵀ once. Freeze the inputs and outputs before drawing sparse
challenges e, then freeze all delegated vectors u = L E₁ᵀ e before drawing
sparse challenges f. The verifier checks each primary and every cross-pair

    x u = eᵀ E₁ yᵀ                fᵀ E₂ u = fᵀ A e.

The secondary equation touches only the Cartesian product of sampled
positions. Only e and f need to be sparse. E₁ᵀ e can be dense because
the server precomputes L E₁ᵀ. Any linear code with sufficient distance on
both axes works for this identity. Authenticate A against the intended
weights and key-switch map. A prover-chosen root alone is insufficient.

**Proposed control.** Encode m coefficients by evaluation at 4m distinct
field points. A nonzero polynomial of degree below m has at most m−1
roots, giving relative distance above 3/4. Since 2²⁸ divides q−1, use a
power-of-two NTT and retain the first 4m points in a fixed order when the
transform fits. This trades the current addition-only encoder for field
multiplications. It changes preprocessing, roots, verifier and transcript.
Use Reed–Solomon only for verification. [Maverick, Appendix A](https://arxiv.org/pdf/2609.10264#page=25)
explains why efficient decoding disqualifies this code for its LPN masking.
Our stream uses separate encryption. Conversely, the same q ≡ 1 mod 8
does not meet the q ≡ 5 mod 8 premise of [Hachi, Lemmas 3 and 5](https://opencryptology.org/2026/156/text).

## What 22 positions buy

For one fixed nonzero discrepancy, sample t distinct positions uniformly
without replacement and multiply by independent uniform nonzero scalars.
Missing its support costs at most (1−δ)ᵗ. On a hit, conditioning on all
but one scalar gives cancellation probability at most 1/(q−1). With ℓ
independent repetitions on each axis, the two-stage interactive bound is

    ε ≤ 2 ((1−δ)ᵗ + 1/(q−1))^ℓ.

If any u is false, fix one after the primary transcript and before f.
Otherwise a false response must have passed the primary tests. The
[Lean development](../../hfhss/lean/Hfhss/RaaMvmdSound.lean) proves
`qStream_is_prime` and the sparse counts. `raa_batch_recursive_sound`
gives a case split for a fixed discrepancy, conditional on both
`CodeDistance` hypotheses. Its Standard128 arithmetic checks the existing
δ = 1/4 profile. It does not establish that distance for the chosen RAA
permutations, instantiate the proposed RS code or prove Fiat–Shamir security.

At δ = 3/4, t = 22 and ℓ = 3 give about 131 interactive bits.
Rejecting duplicate positions within a sample preserves the distribution
under uniform draws. Trying different transcripts until a favorable
sample appears is different. A union bound over 2⁶⁴ classical trials per
stage leaves about 67 bits. Five repetitions give about 219 interactive
bits, leaving about 155 in that trial model. Neither figure includes a
quantum random oracle reduction, hash binding or implementation errors.
Require a versioned transcript binding the code, shape, layer parameters,
authorized roots and job context. Keep distinct challenges per stage
and repetition. The existing sampler clamps t to code length, so check
the actual t on small fixtures.

## A Bonsai 2B feed-forward projection

Use [2,048 inputs and 6,144 outputs](../../dreggference/README.md)
with Standard128's 8 × 4,096 key words. K = 34,816, N = 6,144. Both
layouts use 24,576 encoded columns and 139,264 encoded rows. Storing A
alone takes 25.5 GiB as u64s. These are analytic upper counts for the
current `total_wire_bytes` convention applied to honest generated proofs,
with all sampled columns distinct and all sampled rows in separate chunks.

| Code | t × ℓ | Delegated u | Sampled entries | Chunks and paths | Total B |
| --- | ---: | ---: | ---: | ---: | ---: |
| Current RAA | 108 × 3 | 757,248 | 761,076 | 89,185,536 | 90,703,860 |
| Proposed RS | 22 × 3 | 757,248 | 31,581 | 3,727,680 | 4,516,509 |
| RS with extra repetitions | 22 × 5 | 1,262,080 | 87,725 | 10,317,120 | 11,666,925 |

For s = tℓ the algebra takes ceil(58(ℓK + s²)/8) bytes. Each column
costs a 32 B root and 15 siblings. Each 64-entry chunk costs 464 B plus
12 siblings. This adds 512s + 848s² B. Repeated chunks only need to be
sent once per column. A new codec could reconstruct all sampled entries
from those chunks, omitting the entire sampled-entries column. The estimate
excludes indices, framing, job metadata and public values. One packed x
and y add another 296,960 B if the verifier reads them directly.

**The delegated vector alone is too large for the desired receipt.**
For a separate experiment, pad L to 2¹⁶ × 2¹³, then check

    ỹ(r) = Σᵢ x(i) L̃(i,r)

with a fresh multilinear output point r after binding x, y and L.
Degree-two sumcheck over i needs 16 rounds and 32 extension elements
when one endpoint is omitted. Over a cubic extension of this field those
round messages take 696 B packed. Independent uniform challenges give
interactive error at most (13 + 2 × 16)/q³ for the output projection and
sumcheck alone. It ends at evaluations of x, y and L.
This replaces the delegated vector with three opening obligations. Price
those openings, the link to existing roots and the one-time certification
of L before counting any saving. A Merkle root alone cannot answer these
evaluations.
