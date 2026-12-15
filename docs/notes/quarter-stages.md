# Can an eight-word first fold get Quarter to 54 kB?

**The first tree alone uses 24,619 B of expected authentication at 32 B per
digest.** Add 3,712 B of leaf data and the existing 21,672 B circuit proof
and 5,944 B opening overhead. That is already 55,947 B before the other two
trees or the final polynomial. These are size estimates for one native
proof, excluding public inputs, delivery and settlement.

## Where the five equations come from

In [the reduced codec](../../dsig-v2/crates/dsig-binfield/src/pcs_reduced.rs#L1-L17)
the final polynomial gives the verifier a value in E = GF(2³²⁰).
At rank five it determines five words over F = GF(2⁶⁴). An intermediate
Merkle root commits to the value but cannot supply it. Sending three F
words plus one E value costs 24 + 40 = 64 B, exactly eight F words.
[BinPcs already omits](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L2839-L2857)
each inner symbol computed from the preceding leaf. Charging three words
up front and omitting that inner symbol spends the same equation twice.

There is a real saving available at the **last** fold. Given its result,
solve backwards for one missing E symbol with nonzero coefficient per
distinct final leaf. On a single correlated path one can propagate the
equation all the way back to five base words. Even granting full rank this
saves at most 58 × 40 = 2,320 B from the three-stage BinPcs estimate below.

## Why eight rows break this hiding argument

[UniformPlan](../../dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs#L7-L43)
hides the entire first folded polynomial S at fixed coins. It reserves 16
full rows and pads every remaining row by 64 words for 58 draws. Quarter
needs 6,176 live words and 2,944 mask words. First folds of 5, 6 and 7
bits give 7,168, 9,216 and 7,168 usable words. Three bits give only eight
rows in total.

Even relaxing the 16-row rule faces a dimension obstruction. Write
S(w) = Σᵢ (aᵢ + w bᵢ) fᵢ(w), with eight F-polynomials of degree below 2,048.
If the proposed five pivots exist at even one base-field point, the
corresponding 5 × 5 polynomial minor is nonzero. Over the rational function
field those five columns are independent. Varying those rows alone thus
injects 5 × 2,048 F words into S. Each fixed-S fiber has dimension at most
16,384 − 10,240 = **6,144**. It cannot accommodate every assignment of
6,176 freely varying data words, even allowing all other words to mask them.
This rules out that particular full-S hiding strategy for arbitrary tables.
Actual witness words are constrained, and a proof hiding only the observed
transcript could evade the bound.

## Price every tree

For q independent draws with replacement let D(h,q) = 2ʰ(1 − (1 − 2⁻ʰ)ᑫ).
A tree of height h requires Σ over i = 0,…,h−1 of
2D(i,q) − D(i+1,q) expected sibling digests. The first two controls use
[the existing estimator](../../dreggference/scripts/opening_budget.py#L69-L95)
and [wire sizes](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L619-L649).
Totals are rounded after summing. Only the first row is a shipped profile.

| Folds and schedule | Digest B | Paths B | Samples B | Final B | All other B | Total B |
|---|---:|---:|---:|---:|---:|---:|
| [6] Quarter, 58 | 48 | 28,578 | 27,370 | 10,280 | 27,632 | 93,860 |
| [6,2] same rate, 58 | 48 | 51,593 | 36,642 | 2,600 | 27,864 | 118,699 |
| [3,2,2] same rate, 58 | 48 | 94,085 | 17,627 | 5,160 | 27,856 | 144,729 |
| [3,2,2] same rate, 58 | 32 | 62,724 | 17,627 | 5,160 | 27,808 | 113,319 |
| [3,2,2] switch to 1/32, 58 then 25 | 32 | 36,620 | 9,701 | 5,160 | 27,808 | 79,289 |
| [3,2,2] switch to 1/32, 58 then 102 | 48 | 90,467 | 28,005 | 5,160 | 27,856 | 151,488 |

The correlated trees have heights 20, 18, 16. Switching after the first
fold changes these to 20, 14, 12. In the 25-draw row paths cost 24,619 +
6,798 + 5,203 B. For the switched rows price full initial leaves, one fresh
inner sample set and correlated final queries. With dᵢ the respective
expected distinct counts, samples cost 64d₀ + 40(4d₁ + 4d₂ − d₁ − d₂).
The subtractions credit computed inner values and the optimistic last-fold
codec. Other bytes start at 27,632 and add 80 per extra binary fold,
24 per extra tree and the change in total root bytes. Seven folds leave
128 low coefficients **plus** the high coefficient.

Both switched rows give the rate change a free proof. The first folded
domain has 2²⁰ points and the replacement has 2¹⁶. An arbitrary old query
cannot simply index the new tree. A [WHIR-style transition](../../dsig-v2/crates/dsig-whir/src/prover.rs#L573-L603)
would carry the old evaluations into fresh claims, bind the new root,
charge out-of-domain answers and update the sumcheck and hiding argument.
The current binary verifier follows [the same draws through every tree](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L3150-L3218).

## Which experiment is worth running?

At rate 1/32, 25 draws buy 62.5 ideal Johnson bits or 125 at hypothetical
capacity. The current [query screen](../../dsig-v2/crates/dsig-binfield/src/accounting.rs#L622-L635)
needs 264 − 9 = 255 bits even granting the full grinding credit. That
means at least 102 or 51 draws respectively before slack. Neither number
certifies a switched protocol. At a 2⁶⁴ oracle budget the [Merkle term](../foundations/digest-widths.md#could-the-quarter-opening-target-160)
alone with a 256-bit digest gives a bound of about 2⁻⁵¹·³⁴. The existing
reduction cannot certify Standard128 at that width.

Keep the six-bit first fold as a control. Even **free** later trees leave
28,578 B of paths and 29,690 B of full first leaves, plus 21,672 B of
circuit proof. That exceeds 79 kB before opening overhead. To beat it,
change what authenticates the first projection. The [mixed matrix query](../foundations/row-argument.md)
exposes another bank measurement when opened by sending the lanes.
The [separate challenge](../WORKSHOP_STATE.md) avoids that identity. To
reach 54,000 B with the same circuit, the entire opening including all
new commitments and hiding messages must fit in 32,328 B.
