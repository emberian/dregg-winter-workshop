# How much of the Quarter row projection can the verifier infer?

**One extension element, worth 40 bytes**, under the rank conditions below.
Another 40 bytes can come from the lane messages. A larger saving comes
from changing which polynomials the row tree encodes.

## The sharp count for the existing algebraic view

Fix coins, d distinct sample positions, the 24 data rows' non-pad values
(including the bank), the 64 lane messages and all five pairs of row
sumcheck messages. Consider compatible openings before conditioning on
any hashes, earlier batch messages or Fiat–Shamir feedback. Assume
[the rank check](../../dsig-v2/crates/dsig-binfield/src/row_rank.rs)
passes. Write K for GF(2⁶⁴) and E for GF(2³²⁰).

The [address permutation](../../dsig-v2/crates/dsig-binfield/src/row_lab.rs)
puts uniform rows at 3, 7, 10, 14, 17, 21, 24 and 28. Every row has
zeros in columns 72 through 127. Write J for the remaining 456 positions.
Let h be the folded public weight on J. The verifier knows σ and checks
⟨h,Y⟩ = σ. For h nonzero, transmit all but the first Yⱼ with hⱼ nonzero.
Recover it by subtracting the other terms from σ and dividing by hⱼ.
Reinsert it **before** absorbing the complete Y. For h zero, require σ
zero and send all of Y. The verifier can infer this branch itself.
The lane check likewise determines one of the 64 E values before lane
absorption, since their equality weights sum to one. Neither change needs
a new random challenge. A wire decoder has to handle the new lengths.

Why can no permutation passing these same ranks buy a second Y omission?
Take *any* change ΔY in the kernel of h and arbitrary changes to all 27
transmitted K symbols per sample. They are jointly realizable.

1. Recover the five missing changes at each position from Enc(ΔY) using
   [the sample codec](../../dsig-v2/crates/dsig-binfield/src/row_recover.rs).
   The sample map on the 72 pad columns has rank d. Lift the resulting
   full columns row by row, touching pads alone.
2. The remaining projection discrepancy vanishes at all samples. The
   eight uniform row weights span E over K. Apply a fixed K-linear right
   inverse to the discrepancy at every retained coordinate. These row
   changes vanish at the samples too, since encoding uses K weights.
3. The induced lane and round changes satisfy the homogeneous final
   relation because the bank is fixed and ⟨h,ΔY⟩ = 0. The rank-365
   test spans that entire kernel with uniform changes preserving both
   samples and Y. Cancel the changes by the [row argument](../foundations/row-argument.md).

Thus the projection and sampled values together require exactly
**40 × 455 + 216d bytes** for fixed-length lossless coding, even nonlinear.
At d = 56 this is 30,296 B versus 30,336 B sent. Giving the decoder full
columns instead would determine d evaluations of Y but cost 40d extra
bytes. In the degenerate h zero case add 40 B. This count excludes
cross-message savings using the earlier padded batch, commitment and
authentication side information, and any change to the verifier's question.

## Recode the 456 entries to reduce the degree

The [row tree](../../dsig-v2/crates/dsig-binfield/src/row_tree.rs)
at d223f60e interpreted 512 entries as Boolean values. A unit at retained index 511
contributes a degree-511 novel-basis polynomial. Deleting 56 Boolean
values does **not** justify a degree-455 bound.

Instead, read positions J in order as **coefficients** of novel-basis
polynomials of degrees 0 through 455. Zero-extend the coefficient buffer
to 512 and run the additive FFT without the value-to-coefficient transform.
Evaluate Y with the matching basis weights. Leave the inner product,
row folds and η schedule on the original coordinates. This encoding is
injective. Its first 72 coefficients span all polynomials of degree below
72, guaranteeing pad interpolation on any 58 distinct points. A verifier
must use the new code for sample recovery and bind the new profile.

[QuarterRowBound](../../dsig-v2/lean/Dsig/ConcreteSecurity/QuarterRowBound.lean)
supplies the model. These are exact rational screens with rounded bits
and [draw-count medians](../../dreggference/scripts/quarter_distribution.py)
for complete proof sizes **before** the two proposed omissions.

| Degree | Threshold | Draws | Multiplicity | List bound | Conditional bits | Median B | Max B |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 511 | 12,000 | 58 | 14 | 299 | 130.7178 | 88,592 | 90,896 |
| 511 | 11,623 | 57 | 118 | 2,558 | 128.7600 | 87,896 | 90,152 |
| 455 | 10,973 | 56 | 106 | 2,437 | 128.9263 | 87,200 | 89,408 |

Of the 1,392 B median reduction, 696 B is already available in the
model by retuning the current code. The larger lists matter to earlier
claim composition. The 57-draw row is a numerical screen. The 56-draw row has a
conditional Lean bound and three verified native spends, with the
[wire and rank checks](../WORKSHOP_STATE.md).
All three retain the assumed proximity theorem, 18 grinding bits with nine
credited, 64-round envelope and independent uniform sampling. The new map passed the 365-rank test on the three spends and a
fixed-coin joint batch test on a small word-and-wiring instance. The script checks the permutation, counts and inequalities.
It takes the executable rank conditions as hypotheses.

```sh
python3 -B dreggference/scripts/row_dimension.py
```
