# One hidden evaluation for 64 public decisions

[Run the experiment](../../../scripts/epoch27/syndropil/private_readout_fold.py) with
`python3 -B scripts/epoch27/syndropil/private_readout_fold.py --baseline`.
The default needs libsodium. The comparison also uses the [range helper](../../../scripts/epoch27/consumer_bridge.rs)
with nightly Cargo and cached dependencies. One provider holds the registered
weights and blinds. Anyone with the pinned public commitments and inputs can
verify the sequence of first-max IDs. The integer readout computes
`floor(dot / 256)` with signed 32-bit dots.

Both proofs used the **same** three 5,120-entry rows, scale enrollment, job,
prompt and 64 generated labels. Each position uses the public function of the
prompt and previous IDs from [private_block.py](../../../scripts/epoch27/private_block.py).
The verifier reconstructs that sequence. The two answers matched byte for
byte, with label counts 22, 24 and 18. The timing below is one local run
excluding registration and the public statement. The folded path recomputes
the dots once after generating the answer. The baseline uses Rust for the
range argument. The new fold uses Python calling libsodium point by point.

| Method | Proof bytes | Prove s | Verify s |
|---|---:|---:|---:|
| 192 score and 64 quotient points | 10,304 | 3.5618 | 0.9295 |
| One score evaluation and one bit-vector commitment | 2,080 | 5.5396 | 1.6043 |

## Where the lower check went

For position i write c for its public winner, sⱼ for a signed row dot,
and q for the winner's quotient after shifting scores by B = 2³¹.
Pack 24 bits for q, eight for g_c, and 32 for each other gⱼ. Require

    sⱼ = 256 q + (−1 if j < c else 255) − B − gⱼ.

The eight-bit bound on the winner's upper gap implies
256q ≤ s_c + B ≤ 256q + 255. This is both halves of the
[band certificate](../band-head.md) for a fixed-width cell. A 32-bit
winner gap alone would let the prover choose a cell above all scores.
Earlier ties are excluded by the −1 and later ties are allowed. Since
256 divides B, shifting preserves the signed floor ordering.

The application must pin the effective rows and establish their integer
coefficient bound of 255. The comparison uses the [private scale link](private-scales.md)
and synthetic trits. The verifier checks |x| ≤ 511 and 511·255·width < B.
These bounds and the bit lengths lift each uncombined field equality to an
integer equality. Without a certified release bound a field commitment
cannot fix the intended physical integer lift. No participant other than
the model holder needs the weights for verification. The separate
[trit registration](trit-registration.md) checks the coefficient bounds
against the raw commitments and runs the same readout after enrollment.

## Bind before folding

Put the packed bits in b, pad to a power of two with zeros, and commit
A = ⟨b,G⟩ + ⟨b−1,J⟩ + aH with fresh a and disjoint generator families.
The extra slots have zero affine coefficients and may contain arbitrary bits.
Hash the release, job, public inputs, answers and A before drawing independent
row weights α and position weights u. The one scalar needed is

    Y = αᵀ W (Σᵢ uᵢ xᵢ) = k + ⟨f,b⟩.

Compute k and f by weighting the displayed score formulas by uᵢαⱼ.
In particular the row cutoff is applied separately for each i. For a fixed
nonzero matrix of discrepancies, a rank-one random mixture misses it with
probability at most 2/P under uniform independent coins over the scalar
field. Constant position weights miss opposite errors on the same row.
The [standalone opening](log-opening.md) binds E = YU + γH and checks
knowledge of its scalar opening. Its context includes A. The next phase
hashes the complete opening packet.

## Checking the bits and equality together

Adapt the [Bulletproofs](https://eprint.iacr.org/2017/1066)
[inner product argument](https://github.com/dalek-cryptography/bulletproofs/blob/main/docs/inner-product-protocol.md).
Here the two folded coefficients remain private even at length one.
Draw independent nonzero yⱼ, z, λ. Write V = λU, J′ⱼ = Jⱼ/yⱼ and

    l = b − z
    r = y ⊙ (b − 1 + z) + f
    δ = (z − z²) Σy − z Σf − k
    T = A + λE + δV − z ΣG + ⟨z + f/y,J⟩.

Prove knowledge of T = ⟨l,G⟩ + ⟨r,J′⟩ + ⟨l,r⟩V + hH.
The honest h is a + λγ. To see the role of independent challenges,
suppose the two committed vectors are b,d and A also has a stray U
coefficient. The residual is λ times

    Σⱼ yⱼ [bⱼdⱼ + z(bⱼ−dⱼ−1)] + ⟨f,b⟩ + k − Y

up to that fixed coefficient. Varying λ removes the stray term. Varying
y,z enforces d = b−1 and bⱼdⱼ = 0 along with the mixed equation.
This reasoning requires binding or extraction of the same representations
across challenges.

Fold l to l₀ + x l₁, r to r₀ + x⁻¹ r₁, and the two base families
with the reciprocal factors. Send the coefficients of x and x⁻¹ in the
expanded target as two freshly H-blinded points before drawing x.
The verifier adds their weighted sum to T. At length one choose fresh
a,d,s,w and send

    M = aG + dJ′ + (ar + dl)V + sH
    N = adV + wH.

At challenge t open l + ta, r + td and h + ts + t²w. Check the same
representation against T + tM + t²N. This avoids publishing a linear
functional of the private bits. In the interactive algebra, five distinct
t values suffice to interpolate the two quadratic response polynomials
and their product through degree four, taking constant terms. This uses
uniqueness of extracted representations up to a generator relation.
The fresh blind on each point and the two leaf masks are essential.
This experimental variant has **no joint Fiat–Shamir extraction or
zero-knowledge theorem**. It is variable time. The public labels themselves
can leak model information.

## Scaling and controls

For T positions, n rows and width d let m = nextPow2(32Tn).
The standalone opening costs 7 + 2⌈log₂ d⌉ words. A, two points per bit
fold and five leaf words add 6 + 2 log₂ m. Each word is 32 bytes.
Verification still uses **2m bit generators**, plus O(n+d) group work
and O(Td) public input processing. At 64 positions and 248,320 rows,
even this simpler integer contract would require 1,073,741,824 bit
generator terms for a 3,104-byte packet. It does not implement the
floating-point head, authenticate a hidden trunk or establish a fast
full-vocabulary verifier.

The small fixture uses −257, −256, −1, where the raw maximum loses the
rounded tie. Controls rebuild transcripts for a false tied answer, a
too-high cell, opposite position errors and digits (2,−1) preserving their
radix value. All fail. The code also tests altered jobs, row and input
order, an oversized public coordinate, changed proof points, noncanonical
responses and incorrect packet lengths.
