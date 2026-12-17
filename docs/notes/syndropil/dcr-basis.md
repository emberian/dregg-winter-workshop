# How much degree can a half-turn save?

**One degree at a precise price.** For a binary decision that detects any hit among at most w hits, omitting all degree-w indicator products costs at least 2⁻⁽ʷ⁺¹⁾ turns of worst-case phase error. A polynomial attains this bound. With two possible hits a single affine expression therefore suffices for the final decision. A different terminal decoder removes the hit limit entirely.

[Exact controls](../../../scripts/epoch27/syndropil/dcr_basis.py) · [Input basis experiment](future-basis.md) · [Signed readout](private-readout-fold.md)

## What changes in Part I

The [paper's overview, §2.2](https://hexagonmath.org/pdf/2612.02770v2#page=23) moves the unknowns into sparse mask indicators. A read is a public affine form in these indicators modulo a small prime. Random mean-zero lifts make the integer value small with high probability for each fixed valid mask. [Lemmas 6.6–6.7](https://hexagonmath.org/pdf/2612.02770v2#page=54) interpolate a residue predicate on the resulting interval and bound exceptions. [Lemmas 6.2–6.3](https://hexagonmath.org/pdf/2612.02770v2#page=51) keep only multilinear products that could be nonzero, at most one nonzero-value indicator per coordinate. The transition publishes encrypted products. A [gate](https://hexagonmath.org/pdf/2612.02770v2#page=57) becomes a linear combination of these products under the next key. The bit is encoded near zero or half a turn modulo one.

The [64-position result](future-basis.md#what-the-actual-27b-trajectory-rules-out) restricts linear combinations of **activation rows**. It says nothing about the degree of a polynomial in **secret indicators**. Test that second representation directly on the smallest relevant decision. The following bound concerns a single direct dictionary, with coefficients independent of the hidden indicators. The paper uses public masked data, different unknowns and many transitions. This is no lower bound on its FHE scheme.

## A legal trit decision and a sharp obstruction

Use three rows in the [registered trit domain](trit-registration.md). Rows 0 and 2 are zero. Row 1 has binary trits bⱼ with scale 4. For input 64xⱼ with binary xⱼ, floor division of the second dot by 256 gives t = Σ xⱼbⱼ. First argmax returns 1 exactly when t > 0. This is a subfamily of the workshop integer readout. It does not describe the floating-point Bonsai head.

Fix all xⱼ = 1 and let the secret b have weight at most w. Equivalently fix all bⱼ = 1 and vary the private binary input. Ask for a polynomial in the variable bits whose phase modulo one is within ε of h(t) = [t>0]/2. Allow arbitrary real coefficients and integer windings.

Choose any k ≤ w coordinates S and set all others to zero. Sum the phase over the 2ᵏ corners of that cube with alternating signs. In the multilinear expansion everything but the coefficient of the product on S cancels. For h the sum is ±1/2. All integer windings sum to an integer. Thus **if the product on S is absent, 2ᵏε ≥ 1/2**. This works for every S. Even with a random polynomial that fails with probability at most η at each input, an absent product is impossible when 2ᵏη < 1 and 2ᵏε < 1/2. Couple all corners to the same coins and apply the union bound. If products themselves are sampled, each such product must appear with probability at least 1−2ᵏη.

For ε strictly below 2⁻⁽ʷ⁺¹⁾ and sufficiently small failure probability the direct dictionary therefore needs every nonconstant product through order w. A count at width 5,120 illustrates the cost of even a few unknown hits.

| w | Minimum error without order w | Products through w | One 768-byte ciphertext per product |
|---:|---:|---:|---:|
| 1 | 1/4 | 5,120 | 3,932,160 B |
| 2 | 1/8 | 13,109,760 | 10,068,295,680 B |
| 3 | 1/16 | 22,369,625,600 | 17,179,872,460,800 B |

These counts use Σⱼ₌₁ʷ binom(5,120,j) and a 3,072-bit modulus for sizing only. They count a dictionary with a separate entry per indicator product. For a single known predicate the owner might precompute the answer, or combine many products into a tailored feature. An arbitrary feature encoding, a witness-dependent proof or a decoder permitted to test equality instead of reading a phase changes the question.

**Matching construction.** Interpolate the w+1 values

    H(t) = h(t) + (−1)ᵗ / 2ʷ⁺¹       for t = 0,…,w.

Their w-th forward difference vanishes since the perturbation contributes exactly the opposite of the half-turn difference. The Newton expansion therefore ends by degree w−1. Each binomial term binom(t,j) is the sum of the size-j products of the active bits. The error is exactly 2⁻⁽ʷ⁺¹⁾ at each promised point. The executable checks these statements with fractions through w=16.

### Two hits with one affine combination

For w=2 this gives 1/8 + t/4, at distances 1/8 from the desired phases. Nearest-half-turn decoding is exact. At t=3 it gives 7/8 and the wrong ID. This is a terminal margin, with no allowance established for further homomorphic arithmetic.

For odd modulus N > 12 choose the closest odd B to N/4 and A = (N−3B)/2. Return the encryption of ±(A+Bt) modulo N using a private uniform sign and fresh encryption of zero for rerandomization. The phase perturbation relative to the unsigned ideal is at most 3/(2N) for t=0,1,2. Since A+B and A+2B sum to N, the two positive counts induce identical distributions after the sign choice. At N=77 the unsigned numerators are 10, 29 and 48. A claimed two-hit promise would need enforcement before relying on this identity.

## A cheaper terminal test

If the client will decrypt the last answer, allow it to test zero. Assume N=pq with both primes greater than the width. Every positive count t is then a unit. Given an additive encryption of t, the provider chooses a fresh private uniform unit u, returns a rerandomized encryption of ut, and discards u. Zero remains zero. Every permitted positive t produces the **same uniform distribution over units**. No higher-degree indicator products are needed. The blinded value does not encode a reusable half-turn bit.

For example the client encrypts its binary x entries, the provider multiplies ciphertexts selected by its private b, raises the product to u and multiplies by a fresh encryption of zero. This is one pass and one exchange. At width 5,120 and 768 bytes per ciphertext, upload is 3,932,160 bytes and reply 768 bytes. The server can stream one product accumulator. An unmasked local calculation takes a bitwise intersection and a nonempty test, given both operands. A negative trit immediately spoils the shortcut. With row 1 dot −256, row 0 wins and the nonzero test returns 1.

### A signed operation that does survive

For a signed encrypted dot s and a **public candidate quotient** q, ask only whether floor(s/256) = q. For j = 0,…,255 form independent rerandomized encryptions of

    uⱼ (s − 256q − j)   modulo N.

The provider keeps the independent uniform units uⱼ private and secretly permutes the 256 replies. The client decrypts and tests for a zero. The quotient is correct exactly when there is one zero. Its location is uniform. Conditional on the answer all other entries are independent uniform units. This also handles negative floor division. For |s| ≤ L = 5,120·511·255 = 667,161,600 and q in the attainable interval, the absolute differences are at most 2L+255 = 1,334,323,455. Both factors of N must exceed this bound. Sharing a multiplier can preserve ratios even after shuffling.

Given one encrypted dot, this costs 256 scalar multiplications and fresh rerandomizations, 196,608 reply bytes at the illustrative size and one exchange. A buffered shuffle holds that much ciphertext data. Sixty-four such replies take 12,582,912 bytes. The predicate reveals no remainder under the stated output distribution. It presumes a public q and does not check any rival. The [existing folded proof](private-readout-fold.md) handles the hidden quotient and all competitors in 2,080 bytes for 64 decisions, with public inputs. It serves a stronger verification purpose.

**Why this gets expensive for a signed winner.** Suppose the server gets only an encryption of s and sends affine functions of s, with coefficients chosen independently of s. The decoder sees only which results are zero. On an integer interval whose nonzero differences are units modulo N, each nonconstant affine function vanishes at at most one point. Subtract two root equations and multiply by the inverse of their difference. This would force the slope to be zero. Thus except at one point per lane all inputs have the same zero pattern. An exact binary decision needs at least the size of the smaller class in lanes, even with arbitrary processing of the zero pattern. The 256 replies above are optimal in this interface for an interior band with at least 256 alternatives outside it.

For a scale-one all-positive trit row against a zero row at earlier ID, all integer dots from −5,120·511 to 5,120·511 occur on the bounded input domain. Winning requires s ≥ 256. Even the smaller class needs **2,616,065 zero tests**, or 2,009,137,920 reply bytes in the same format. Allowing the decoder to interpret phases, shifting work into a witness or exploiting additional information about the input changes this bound.

These arithmetic tests assume well-formed inputs and an honest evaluator. No evidence binds the encrypted response to registered weights, the masking law or a claimed history. A dishonest evaluator could simply return zero. No public proof, bootstrapping, application security or wall-time claim follows. The useful distinction is where a terminal predicate suffices and where a protected bit must continue to the next gate.

## Reproduce

Run with Python 3.10+ and the libsodium dependency of the existing readout helper.

    python3 -B scripts/epoch27/syndropil/dcr_basis.py

For all 1,024 width-five binary pairs the zero test matched the repository's first-max witness. Both signs passed in 1,836 promised phase cases and failed in all 180 sign cases with three hits. The script enumerates the toy output ciphertext distributions including fresh randomizers, checks a nonunit exception and tests 37 signed quotient cases across 9,472 lanes. The toy factors and coins are deliberately public.
