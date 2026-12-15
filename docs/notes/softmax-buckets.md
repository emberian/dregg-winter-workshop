# Private shifts from the exponential lookup

The same spline can supply the mantissa of an exponential and the
histogram needed to shift a whole row. I would keep the value product
after the shift. Forming all the numerator subtotals first is expensive
and exceeds the current truncation range.

## One lookup, two outputs

Use the [two-plane decode](../../hfhss/crates/dark-pouw/src/bin/dark_attention_3proc/attn.rs#L390-L500)
with 8,192 keys, 4 query heads, 256 value channels and Q11 values
of magnitude below 16. Require the existing integer norm and RoPE
bound to give |score| ≤ 127 in logits, before any lookup. Reject a
larger public shape or resize the construction. The bound is conditional
on the input norms. No clipping or calibration is needed.

Use 4,096 knots over [−128,128), spacing h = 1/16, 12 offset bits
and tick τ = 2⁻¹⁶. The effective knot k is within h of the rounded
score, which differs from the input by less than 2τ. The guard slots
are outside the reachable domain. In [key_forms](../../hfhss/crates/dark-3pc-core/src/mpc/rnsspline.rs#L264-L325)
the rotated unit vector already selects k. Accumulate its entries
into bins j = floor(k / 2), and into strips l = floor(k / 8).
Accumulate value and MAC halves with identical rotations and apply
the dealer MAC correction to each form. This extends the single
flag interface. It needs local additions and memory but no new
keys. Keep the existing point, payload, carry, MAC and guard checks.

For each knot interpolate exp(x − 8(l+1)) at its three Chebyshev
nodes over [k−h,k+h] in Q54, including when a node crosses a strip
boundary. Construct the coefficients per knot. Sampling a periodic
function with the stock global closure would interpolate a jump.
Evaluate the quadratic with the existing payload, then truncate to
Q28. At score −τ either adjacent knot is possible. The mantissas
then differ by a factor of exp(8) before compensation. The histogram,
strip and polynomial **must use the same effective knot**.

Split the row into three public blocks of at most 2,731 keys.
For every bin boundary above the first, sum the indicators at or
above it within each block. A one-tick F=0 table with 4,096 entries,
input fraction 0 and shift 0, tests [count=0] exactly via the flag
at cut 1. Multiply the three bits privately, subtract from one,
and difference adjacent suffix-presence bits to get the winner
one-hot H. The outer presence bits are constants 1 and 0. This
costs 3 × 127 lookups and 2 × 127 binary products per head.
Testing the whole count in one such table would fail on a constant row.
The upper shift for winning bin J is C = 2(J+1) + 1/1024. Thus

    max s ≤ C < max s + 2 + h + 2τ + 1/1024
    exp(max s − C) > 0.126 > 1/8.

This works even if the largest score and the largest effective knot
come from different keys. Do not reveal counts, J, C or occupied strips.

## Which side of V to scale

In exact arithmetic, for strip indicator L and mantissa m,

    A_l = Σ_i L_il m_i (1,V_i)
    (S,N) = Σ_l exp(8(l+1) − C) A_l
    output = N/S.

Segmented polynomial sums give L_il m_i as linear forms, with no
multiplication of two independent shares. But a pair-held spline
output and replicated V still need a share conversion. Replicating
32 strips costs 32 times the original weight traffic and the dense
product takes 268,435,456 scalar multiply-adds before cross terms
instead of 8,388,608. Authenticating the 4 × 32 × 256 numerators
alone sends another 1,572,864 bytes across the three parties.
The straightforward Q46 × Q11 × Q28 subtotal path budgets
46 + 11 + 28 + 13 + 4 = 102 bits even after the shift. Two CRT
planes can hold this, but [trunc_rns](../../hfhss/crates/dark-3pc-core/src/mpc/rnsgates.rs#L411-L429)
accepts at most 58. Modular division by a power of two would not
round the integer.

Instead form the secret vector of Q30 factors by a public matrix
times H. For each possible winner j use

    F_lj = round(2³⁰ exp(8(l+1) − 2(j+1) − 1/1024))   if 4l ≤ j
           0                                         otherwise.

The zero entries cannot be selected for occupied strips and avoid
huge unused coefficients. For each head compute L_(8192×32) (F H)
by replicated multiplication, authenticate the 8,192 outputs and
Freivalds-check against the authenticated operands before use. Multiply
each selected factor by its Q28 mantissa using a verified product.
Truncate Q58 to Q28, then use the current single weight-times-V
and normalizer. The selector and final multiplication are separate
degree-two gates. A local triple product of additive shares misses
cross terms. Preserve the final flush.

The Q58 limit needs actual headroom. With exact coefficients the
relative interpolation error is bounded by exp(2h) h³/24 via the
three-node Chebyshev remainder. Rounding all three Q54 coefficients
costs at most (1+4096+4096²) / 2⁵⁵ absolute per evaluation.
The smallest true mantissa exceeds exp(−8−h). Adding two Q28 units
for truncation, plus score rounding, keeps relative error below
0.00008 before factor rounding. A factor contributes at most 2⁻³¹
absolute error times a mantissa below 1.001. The 1/1024 pad absorbs
these errors at the upper endpoint, so the product integer is
strictly below 2⁵⁸. The final truncation can perturb even zero
weights by less than two Q28 units each. Across 8,192 keys the total
absolute perturbation from that and factor rounding is below 0.000066.
The sum stays above 1/8 and below 16,384. Thus the existing normalizer
with lw=14 and m=3 applies. For signed roundoff use Σ|w| ≤ S+0.000132
in the value bound. The Q39 numerator remains below 2⁵⁷ in integer
magnitude.

## What the traffic comparison supports

The [historical Fp61 measurement](../../hfhss/validation/results/dark_attention_3proc_epyc_milan.json)
has a maximum sender of 306,180,704 online bytes including 117,704,112
for rowmax and 182,999,008 for exp at T=8192. Its synthetic bound
was 46.3639. The numbers below instead model **aggregate** Zm payload
for a public width of 256, using [gate_bytes](../../hfhss/crates/dark-3pc-core/src/mpc/rnsspline.rs#L364-L391)
and 4,096-gate batches. They cannot be subtracted from the Fp61 run.

| Component | Original bytes | Proposed bytes |
|---|---:|---:|
| ReLU tree or suffix-count lookups | 61,873,664 | 2,878,208 |
| Quadratic exp or mantissa lookup | 390,077,440 | 373,300,224 |
| Replicate strip matrix and factor vector | 0 | 50,337,792 |
| Authenticate selected factors | 0 | 1,572,864 |
| Extra truncation | 0 | 2,621,440 |
| Subtotal | 451,951,104 | 430,710,528 |

The 21,240,576-byte difference still has to pay for 32,768 mantissa
products, 1,016 bit products and the selector check. Both sides omit
common stages, framing and flush digests. Most of the apparent saving
comes from exchanging one offset bit for another knot bit, which also
doubles the table scan and can be attempted independently. Holding
that change fixed leaves only 4,463,360 bytes for the extra work.
I would benchmark this for latency or narrower public ranges before
pursuing a bandwidth claim. At bound 46.3639 only 12 strips can occur,
which cuts strip replication from 50,331,648 to 18,874,368 bytes.

Run `python3 dreggference/scripts/softmax_buckets.py` from the root.
The [clear falsifier](../../dreggference/scripts/softmax_buckets.py)
checks 186 synthetic 8,192-key rows including ties, a single outlier,
both knot windows and near-boundary offsets. Maximum probability L1
error was 3.802 × 10⁻⁵ with nearest rounding. It simulates the selected
arithmetic, omitting private gates, randomized truncation, rsqrt, the
model and transport. No end-to-end speed or quality result follows.
