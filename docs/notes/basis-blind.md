# Five blind rows can recover a leaf. What else must they hide?

Packing five uniform rows over K = GF(2⁶⁴) into one row over
E = GF(2³²⁰) guarantees **leaf recovery** for any nonzero multiplier.
It also uses up all five rows when the projection is fixed. The
[existing rank test](../../dsig-v2/crates/dsig-binfield/src/row_rank.rs)
uses three other rows to change the lanes and sumcheck messages while
preserving both projection and samples.

## A consistent final check with one root

[RowLab](../../dsig-v2/crates/dsig-binfield/src/row_lab.rs) absorbs the
lanes, draws η for the bank and α for ring switching, then folds both
the table and its weight matrix through five quadratic rounds. All
32 rows participate, including the eight uniform rows. The final
column weight h is the folded matrix φ_α(t) + ηv, restricted to retained
positions. Changing just the coefficients of the uniform rows in the
last projection breaks this calculation.

Consider a new opening with **data-only** lanes, weights and row rounds.
Pad 18 data rows to 32 with zeros. Write D = eq(r)ᵀF_data and let σ
be the final claim, so ⟨h,D⟩ = σ. Separately commit five independent
uniform K rows Bᵢ in the same leaves. Set B = Σᵢ ζⁱ Bᵢ in the
[native power basis](../../dsig-v2/crates/dsig-binfield/src/ext.rs).
Then ⟨h,D + ρB⟩ = σ + ρT where T = ⟨h,B⟩. At fixed nonzero h independent
of B and ρ ≠ 0, checking against σ alone passes with probability 2⁻³²⁰.

One repair uses a sixth fold.

1. Once the last row challenge fixes h, send and absorb T.
2. Draw fresh s uniformly in E and reject 0 and 1. The earlier η is
   already known when T is chosen. A multiplier known at that point
   lets one choose T to satisfy the equation for either data claim.
3. Send Y = (1−s)D + sB. Check ⟨h,Y⟩ = (1−s)σ + sT. As in the
   [dimension count](row-dimension.md), if h ≠ 0 omit one Y coefficient
   with nonzero weight and reconstruct it before absorbing Y. This
   pays for the 40-byte T. For h = 0 require T = σ = 0 and send full
   Y, with T implicit.
4. After sampling, compute Enc(D)(x) from the opened data words.
   The five limbs of (Enc(Y)(x) − (1−s)Enc(D)(x))/s recover precisely
   the five missing K symbols because the encoder uses K weights.
   Hash the complete leaf. One inverse of s serves every query.

For any fixed candidate table with a false final data claim, the
discrepancy is affine in s and nonzero at zero, hence has at most one
root. In a valid fixed-coin view T is determined by σ, h, s and Y.
This says nothing about simulating its absorption before the challenge.

For a proximity analysis, view the authenticated column as a virtual
64-entry E column. Its first half contains the zero-extended data and
its second half 32 copies of the packed B symbol. Five ordinary folds
leave the second half constant and the sixth produces exactly Y. Any
degree ≤ D₀ candidate matching more than D₀ common K points has the
same zeros and copies by interpolation. The data polynomials are over
K, and decomposing the E polynomial for B coefficient by coefficient
gives five K polynomials agreeing with the original limbs. This gives
a route to the [conditional budget](../../dsig-v2/lean/Dsig/ConcreteSecurity/QuarterRowBound.lean)
if its proximity hypothesis applies to these E columns with height six.
Recompute that term and the extra scalar check before claiming any bits.

## Why one spare pad per row is insufficient for the current lanes

Assume arbitrary data, a fixed layout, 56 distinct samples and leading
novel-basis pads. Evaluation on the first 56 pads is invertible. With
18 rows of 57 pads, equal sampled data therefore leaves just **18 K
words** of pad freedom. Fixing Y determines the entire blind adjustment
uniquely. For comparison, today's rank-five projection leaves
24·(72−56) + 3·(456−56) = 1,584 K words before matching messages.
The [365-dimensional test](../foundations/row-argument.md) is sufficient.
A smaller count alone would not prove a disclosure.

Here is a lower bound specifically for keeping the 64 lane evaluations
on the data table. Choose 128 freely variable non-pad word positions
on a single row, with distinct 14-bit addresses. For independent uniform
t ∈ E¹⁴, their equality weights are binary linearly independent except
with probability at most 14·(2¹²⁸−1)/2³²⁰. Every nonempty binary sum
of these multilinear polynomials is nonzero at a selected Boolean
address and has total degree at most 14. Apply the polynomial root
bound and a union bound.

On that event of independence, lane evaluations are injective on the
128 words, bit plane by bit plane. Keeping all samples zero costs at
most 56 K words since only one row varies. Preserving the bit answer
and one bank answer costs at most 640 more binary equations. Thus even
with both answers fixed there are at least **3,968 independent bits**
of sample-preserving lane variation. The pads can supply at most
**1,152 bits** to cancel them. This holds for every such sample set.

This rules out arbitrary-table hiding by those pads and five separate
blind rows with unchanged data lanes. A restricted spend family, extra
adjustable mask coefficients, or a new lane reduction needs its own
[image inclusion check](../../dsig-v2/lean/Dsig/Crypto/JointMaskTranslation.lean)
covering the earlier batch too. The basis identity only solves the
projection part of that check.

Run [basis_blind.py](../../dreggference/scripts/basis_blind.py) with
`python3 -B dreggference/scripts/basis_blind.py`. It exhausts the scalar
fold over GF(32)/GF(2) and checks the dimension arithmetic. This is a
design calculation, with no changes to the verifier or proof format.
