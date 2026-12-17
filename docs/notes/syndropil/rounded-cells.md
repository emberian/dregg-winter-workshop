# Private binary32 cells for the 27B decision

[Integer checker](../../../scripts/epoch27/syndropil/rounded_cells.py) · [Head bounds and selection theorem](../band-head.md) · [Trunk bounds](scale-absorption.md) · [Hidden integer consumer](consumer-bridge.md)

Two midpoint calculations and at most two integer quotients per draw give the exact private score band of the [portable head](../../../scripts/epoch27/band_head.rs). Each row then needs one 56-bit gap. There is one extra gap for the winner. This supplies an integer predicate for a hiding argument. The executable reads the witnesses in the clear and runs differential tests. It creates no proof or public score transcript.

## Inverting the two final roundings

Let `n` be a nonnegative integer below `2^W`, with score `RN32(RN64(n · 2^g))`. Both roundings are nearest-even. The exponents below keep all nonzero intermediate values normal and finite in binary64. Permit binary32 underflow and overflow.

Write a finite positive-sign binary32 bit pattern b as `q · 2^a`, including zero. For biased exponent E, `a = max(E,1) − 150` and q is the fraction with its implicit leading bit restored when E is nonzero. The midpoint to the next magnitude is `K · 2^(a−1)`, where `K = 2q+1`. Use the virtual neighbor 2¹²⁸ at max finite. We want C(b), the first n whose score exceeds b, saturated at 2^W. Set C(+∞) to that sentinel.

The midpoint has at most 25 significant bits, so it is exactly representable with an even binary64 significand. RN64 sends both ends of its half-ULP neighborhood to that midpoint. If b is even, RN32 assigns the midpoint to b. Crossing therefore requires **strictly exceeding the right end**. If b is odd, the next score owns the midpoint, so **reaching the left end** suffices. For the zero-to-subnormal midpoint, a power of two, only the right spacing is needed. Every other K is odd and greater than one, so neither spacing changes there.

    p = b mod 2
    H = 53 − floor(log₂ K)
    B = K · 2^H + 1 − 2p
    t = a − 1 − H − g

    C(b) = 2^W                            if t ≥ W−53
           B · 2^t + 1 − p               if 0 ≤ t < W−53
           floor(B / 2^min(−t,54)) + 1   otherwise

B always has 54 bits and is odd, so the right-shift case never hits an integer boundary. H lies in [29,53]. Clamp t before any shift. A circuit can use a small fixed table of shifts, checked quotient and remainder on right shifts, and range checks for the clamp branches. Keep the selected shift, exponent, parity and branch bits private. The largest useful left shift of B is 25. There is no search over logits, large exponentiation or floating-point primitive in the predicate.

## From a score word to a winner

For the registered head row, `aⱼ = Aⱼ · 2^−38`, `0 < Aⱼ < 2^26`, `vⱼ = Aⱼdⱼ`, and `|vⱼ| ≤ M = 22,298,439,076,408,320`. For the activation scale `s = m · 2^e`, `0 ≤ m < 2^24`. The initial binary64 product is exact since `|dⱼ| ≤ 332,272,640 < 2^29`. Use `W = 79`, `n = |vⱼ|m`, `g = e−38`. Project C back into row ticks once per side.

    R(b) = floor(min(C(b) − 1, M m) / m)   when m > 0
           M                               when m = 0

Check the quotient by `cap = m R + r`, `0 ≤ r < m`, `0 ≤ R ≤ M` on the positive branch. For a positive nonzero magnitude b the inclusive cell is `[1+R(b−1), R(b)]`. For negative scores reflect the interval to `[−R(b), −1−R(b−1)]`. The common numerical zero cell is `[−R(0), R(0)]`. Reject NaNs. Unreachable cells are empty.

For cell [L,U] and claimed first maximum c, range check the following in [0,2⁵⁶).

    L−1−vⱼ     for j < c
    U−vⱼ       for j ≥ c
    v_c−L      once

These enforce cell membership of c, strict loss on the left and a permitted tie on the right. Conversely, the true winner's cell satisfies every check. Nonnegative gaps are at most 2M, and negative ones cannot wrap into the allowed range in the 61-bit field under the authenticated row bounds. Four 12-bit digits and one 8-bit digit suffice per gap. To bind exact winning bits, require the score sign bit to equal `[v_c < 0]`, including underflow and m = 0. The [runtime comparison](../../../hfhss/crates/bonsai-model/src/fast_lm_head.rs) merges signed zeros when deciding ties.

## Trunk score equality

The [projection order](../../../scripts/epoch27/io.rs) includes a first rounding that can matter on down projections. Use the registered compact `a = u · 2^f`, `0 < u < 2^24`, `−47 ≤ f ≤ −32` and audited `|d| < 2^30`. For `z = d m`, add `(z mod 4) − 2` when `|z| ≥ 2^53` and z is odd, otherwise add zero. This rounds either sign correctly at spacing two. The high bit and low two bits of the 54-bit magnitude suffice, with the correction reflected for negative z.

Multiply the corrected integer by u. Use its signed value directly in the interval check with `W = 78`, `g = e+f` and `R(b) = C(b) − 1`. Require sign bit `[d < 0]`. The cut calculations now occur per claimed output. This avoids aligning all private column exponents to a common denominator. The 78- and 79-bit arithmetic needs checked limbs over the 61-bit field, for example three 27-bit limbs and bounded carries. A single congruence is insufficient.

As in the [registration experiment](private-scales.md), the proof must bind the effective rows, true signed dots, coefficients, activation scale and row order to the same release and request. It must connect exact output words to their consumers. Keep the score word, thresholds, intermediates, gaps and lookup openings inside the hiding argument. Only the agreed index is a decision output. The existing floor-by-256 range proof alone does not implement this relation.

## Differential checks

Run `python3 -B scripts/epoch27/syndropil/rounded_cells.py`. The standard-library reference evaluates the two binary64 products in order followed by a binary32 pack. Seed 27 gave 24,084 cut probes spanning every finite exponent field, 40,000 synthetic trunk outputs including 601 first-round corrections, and 40,000 synthetic head outputs in 5,000 eight-row decisions. Controls cover earlier signed ties, signed zeros, detached score claims and both rounding directions for both signs.

For example, with `u = 3 · 2^22`, `f = −38`, `e = 0`, `d = 566291827` and `m = 16777193`, skipping the first rounding changes the output. For `d = 206234213` and `m = 16777167`, `3dm = 19334401 · 2^29 + 1`. The second binary64 rounding lands exactly on a binary32 midpoint and the even lower neighbor wins. Direct rounding of the exact product would choose the upper neighbor. These are synthetic arithmetic witnesses within the width bounds. No checkpoint replay or proof timing is included.
