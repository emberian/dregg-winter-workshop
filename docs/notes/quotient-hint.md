# A quotient hint for the 58 final evaluations

The quotient saves most of the [GF32-domain point loop](tower-wire.md).
**The sub-700k estimate did not hold in this implementation.** Projection
and evaluation of the projected polynomial alone cost 720,441 gas with
expanded inputs. Checking the entire identity and the interpolation
weights cost 1,155,519 gas with a batched weight check. Directly verifying
each supplied inverse cost more.

Run `python3 -B dreggference/scripts/quotient_hint.py`. The
[benchmark](../../dreggference/scripts/quotient_hint.py) runs offline in
temporary Forge projects using solc 0.8.30 via IR, 10,000 optimizer runs
and Cancun. The two versions accept the fixture and reject separate
changes to a claim, high coefficient, quotient or weight. A sixth test
zeros every coefficient, claim and quotient word so the main equation
holds regardless of the weights. Both versions accept the correct weights
and reject a changed one in this case too.

| Timed stages in a fresh call | Direct weights | Batched weights |
|---|---:|---:|
| Spread 4,078 packed u32s into byte lanes | 477,169 | 501,641 |
| Compute β powers and project 257 coefficients and 58 values | 443,108 | 443,108 |
| Evaluate the projected polynomial, including coordinate recursion | 277,333 | 277,333 |
| Evaluate 199 quotient coefficients by Horner | 199,728 | 199,728 |
| Check weights and interpolation identity | 531,609 | 235,350 |
| **Sum excluding spread** | **1,451,778** | **1,155,519** |
| **Sum with spread** | **1,928,947** | **1,657,160** |

These are sums of gas deltas inside the arithmetic harness. The two
compiled loops charge different amounts for spreading the same data.
The packed case starts with a flat array of big-endian u32s in memory.
An integrated verifier could reuse some expanded inputs and would still
have to load the new hints.

## What the check establishes

Use the proposed GF32 subdomain. The [fixture](../../dreggference/scripts/test_tower_wire.py)
reuses Quarter indices and transported coefficients, then computes new
values at those new points. The original GF64 domain does not generally
allow this limbwise projection to commute with scalar multiplication.
Use t² = t + c and v² = v + ct with c = x²⁵ in the
[byte-spaced field](evm-convolution.md). The relative trace of ct is c,
whose absolute trace is one. GF128 multiplication costs three GF64
products plus two GF32 multiplications for reduction, 14 MULMODs in all.

Write uᵢ for the first normalized coordinate at each distinct queried
index. Further coordinates obey T₀(X) = X and
Tₛ₊₁ = kₛ(Tₛ² + Tₛ), with kₛ the inverse of b² + b for the next normalized
basis direction b. The script checks all 58 coordinate chains against
the domain generator. The polynomial uses products of the Tₛ selected
by the coefficient index bits. Index 256 contributes T₈, giving degree
at most 256.

Bind all ten GF32 limbs of every coefficient and every folded leaf value
before drawing β in GF128. Project by summing limb j times βʲ. This costs
36 scalar MULMODs per vector after power setup. Write Y for the projected
polynomial, yᵢ for the projected claims and Z(X) = ∏ᵢ(X + uᵢ).
Bind Q of degree at most 198 and GF32 weights wᵢ before drawing an
independent z in GF128. With Lᵢ(X) = ∏_{j≠i}(X + uⱼ), check

    Y(z) = Q(z) Z(z) + Σᵢ wᵢ yᵢ Lᵢ(z).

The direct version checks wᵢ Z′(uᵢ) = 1 individually. The batched version
checks a separate equation Σᵢ wᵢ Lᵢ(z) = 1. Both equations can run in
one pass without division, even when z is a root. Start R = Q(z), A = 0,
V = 1. For every i, with d = z + uᵢ, update simultaneously

    R ← d R + V wᵢ yᵢ
    A ← d A + V wᵢ
    V ← d V

Require R = Y(z) and A = 1. The polynomial for A has degree at most 57.
Evaluating at each uᵢ shows that an incorrect weight makes A − 1 nonzero
as a polynomial. With correct weights, a wrong projected value makes
the main difference nonzero at that index. For fixed distinct points and
at least one wrong original value, a random β hides its discrepancy with
probability at most 9/2¹²⁸. Otherwise either the weight equation or the
main equation is nonzero with degree at most 256. The resulting bound is
265/2¹²⁸ per independent challenge pair under this ordering. This excludes
Fiat–Shamir retries and other protocol errors.

## Boundaries and data cost

The harness uses fixed test challenges. Production would need transcript
binding and fresh challenges, a check of the sorted unique indices,
derivation of the points and normalizers, authenticated leaf recovery,
folds, and the rest of the verifier including the low MLE. The harness
supplies the computed claims directly and excludes those costs, proof
parsing and transaction data. No proof encoding changed.

At 58 distinct leaves, restoring five omitted u64s per leaf takes 2,320
bytes. Add 3,184 bytes for Q and 232 for weights, **5,736 hint bytes**
before framing. A relayer deriving the five words from a reduced proof
would still have to perform the off-chain reconstruction. Recheck the
[domain and rank assumptions](native-basis.md) before integrating.

To preserve the original points, embed the original GF64 into GF128 and
project the five GF64 limbs using powers 0 through 4 of β. This projection
is GF64-linear and a fixed discrepancy has degree at most four in β.
The original coordinates and polynomial would then agree with that
projection. Budget for the basis map, GF64 scalar products, GF64
normalizers and 464 bytes of GF64 weights. This variant is unmeasured.
The gas table covers only the ten-limb GF32 projection.

## Keeping the whole discrepancy

Run `python3 -B dreggference/scripts/native_basis.py` to check the 58 real
folded leaves, then `python3 -B dreggference/scripts/quotient_split.py`.
The latter checks the quotient identity, including the weight equation,
on the original points and a second fixture with proposed GF32 points.
It rejects changes to a claim, the highest quotient coefficient and a weight.
These are arithmetic tests with fixed coins. The [original-domain gas measurement](quotient-full.md) is now available.
Neither variant has a Fiat–Shamir security argument.

In the tower, collect the five low GF32 limbs into one GF160 element and
the five high limbs into another. This works because the degree-five binary
irreducible stays irreducible over GF32 (extension degrees 5 and 32 are
coprime). On the proposed GF32 domain, evaluation commutes with this split.
A single projection a + βb can lose a fixed nonzero discrepancy with
probability at most 2^-160. Repeating z after that projection cannot square
this term. Keep both quotient halves instead. Check both at the same two
independent points, after fixing both halves and all other inputs. One
nonzero residual polynomial suffices for the bound, even if the weights
are wrong. On the original GF64 domain, use the whole GF320 identity once.

| Quarter control | Extra bytes before framing | Conditional arithmetic error |
|---|---:|---:|
| Single GF160 projection, two points (model) | 6,532 | ≤ 2^-160 + (256/2^160)^2 |
| Both GF160 halves, two points each | 10,512 | ≤ 2^-304 |
| Original GF320, one point | 10,744 | ≤ 2^-312 |

Each row includes 2,320 restored leaf bytes, 199 quotient coefficients
and 58 weights. Only the weights change size between the last two rows.
The bounds assume distinct derived coordinates and uniform fresh challenges.
The verifier must bind the full transcript including the hints before the
point draw. A projection must itself follow the committed data and precede
the projected quotient. No end-to-end security level follows from this table.
