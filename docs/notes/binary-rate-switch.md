# A binary WHIR transition for Quarter

These costs use the unshortened layout. [Shortening](../WORKSHOP_STATE.md) lowers the clear projection to 18,240 B and the second-tree break-even cost to 15,920 B, holding the leaf saving fixed.

**Keep the first projection clear at this size.** On the experimental
[32-row layout](../foundations/row-argument.md), sending the 512-element
projection costs 20,480 B and saves another 2,320 B in leaf preimages.
A second tree must therefore cost **less than 18,160 B all in**. A
concrete switch to rate 1/1024 costs about 38,747 B. The same construction
*can* save bytes on longer projections, including the eight-row proposal,
where [the hiding obstruction](quarter-stages.md) remains.

## What to commit, and when

Use the separate word challenge η and the permuted, padded 32 × 512
matrix. Keep K = GF(2⁶⁴), E = GF(2³²⁰). Follow the five row rounds to
the pending claim ⟨Y,W⟩ = σ. Here Y is the projected row over E and W
is public. This is a proposed recursive row check. It uses the ordering
of [WHIR §2.1.3](https://eprint.iacr.org/2024/1586) with additive RS
domains and ordinary multilinear row folds. It avoids carrying the
extra high coefficient of BinPcs's affine fold through the transition.

1. Reshape the 512 coefficients of Y into four rows of 128. Encode each
   over the same 131,072 distinct points in K, committing to columns of
   four E symbols. This halves the previous column domain, dividing the
   degree budget by four. Re-encoding on 4,096 points instead tests the
   proposed 1/32 rate. Both choices work algebraically.
2. After the new root, draw z uniformly from E outside K and send
   Y(z), evaluating Y in its original degree-below-512 basis. Only
   **one E answer** is needed for list separation at the sizes below.
   Bind it before drawing the 58 old column indices. Open those old
   columns and compute the corresponding 58 evaluations of Y by folding
   their authenticated K entries. No 58 extra E answers are needed.
3. Each old evaluation and the out-of-domain answer is a linear constraint
   on the reshaped coefficients. Add their evaluation vectors, weighted
   by successive positive powers of fresh γ, to W and add the corresponding
   weighted answers to σ. Two more quadratic row sumcheck rounds produce
   a 128-element row Z. Send Z, check the remaining inner product directly,
   then sample fresh inner columns. Verify their folds against Enc(Z).
   Reconstruct one missing E symbol per distinct new column using a
   nonzero row weight before hashing. Such a weight exists since they sum
   to one.

The [current verifier](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L3150-L3218)
would need a new transcript and commitment format. The later messages are
functions of the old sampled columns, Y and public coins. Any fixed-coin
pad translation preserving that view preserves these algebraic messages
too. The earlier batch, authenticators, aborts and adaptive challenges
still need a composed hiding argument.

## Alignment has a precise value

An old sample gives Y(x), even if x lies outside the new code. It does
not give four entries of an inner column. With a compatible basis and
domain, Y(x) can instead be a known linear combination of those entries.
If an inner query hits that column, count the rank of this equation
*together* with the fold-to-Z equation. At most one additional E symbol
can disappear per independent overlap. Even granting an injective mapping
of all 58 samples into the new domain, 54 independent uniform inner
draws on 131,072 points give at most 58 × 54 / 131,072 expected hits,
worth **under one byte**. Forcing these hits by choosing later indices
early invalidates the fresh-query argument.

There is a useful extreme. If enough distinct inner columns are opened
to interpolate every inner row, recover Y and recompute its whole tree.
Then omit all siblings and excess evaluations. Sending Y directly and
recovering five K entries per old column reaches the same linear payload
without paying for the switch. A digest of Y followed by old draws and
interpolation from those draws also spends this same 40 B per column.

## Numerical screen

Use the [common-column analysis](../foundations/row-argument.md#finite-soundness-screen-for-either-mode)
at both levels. For h row bits, row degree D and n columns, put
L = ⌊n(A−D)/(A²−nD)⌋ and B = h(2m+1)³n²/(3D) where m ≥ 3 is least
with (2m+1)²Dn ≤ (2mA)². These are the intersection and multilinear
fold bounds of [Dao, Kominers and Thaler, Theorem 5.12 and Corollary 7.8](https://opencryptology.org/2026/2056).

| Level | h | D | n | A | m | L | Draws | Grinding credit |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Old | 5 | 511 | 262144 | 12000 | 14 | 299 | 58 | 9 |
| New, 1/1024 | 2 | 127 | 131072 | 4312 | 9 | 281 | 54 | 0 |
| New, 1/32 | 2 | 127 | 4096 | 732 | 34 | 158 | 107 | 0 |

Fix the inner commitment before z. The probability two distinct inner
list members collide at z is at most C(L,2)·511/(2³²⁰−2⁶⁴). Therefore
at most one eligible Y survives before the old draws, except on that
event. A survivor satisfying the old scalar but inconsistent with every
valid outer candidate must miss the outer agreement threshold unless
the outer fold or scalar checks failed. If any carried constraint fails,
γ hides it with probability at most 59/2³²⁰ per inner candidate. The
two inner rounds add four roots per candidate. This gives a conservative
conditional screen summing, over the old and **one** new level,

    (B + 400L + 512L²) / 2³²⁰ + ((A−1)/n)^draws / 2^credit.

For the 1/1024 switch the terms give about 267.06 and 266.01 bits
respectively. In the [project envelope](../foundations/digest-widths.md#could-the-quarter-opening-target-160)
with 64 rounds and 2⁶⁴ oracle calls their sum gives 129.10 bits at
384-bit digests and 128.82 at 336. This assumes the round-by-round
reduction and nine bits of credit on the old draws alone. It is a sizing
test, with no claim of a new QROM or whole-spend theorem.

## Cost including the 21,672 B prefix

Use [expected merged paths](../../dreggference/scripts/opening_budget.py)
and independent sampling with replacement. The common fixed part is
21,672 + 5,960 − 15 × 80 = 26,432 B under the
[matrix estimate](../../dreggference/scripts/matrix_opening.py).
A switch adds 48 B of root, 24 B of vector framing, 40 B of answer
and 160 B of rounds. Samples include the recoveries above.

| Scheme | Outer paths | Outer data | Inner paths | Inner data | Final row | Total B |
|---|---:|---:|---:|---:|---:|---:|
| Clear Y | 31,361 | 12,527 | 0 | 0 | 20,480 | 90,800 |
| Switch to 1/1024 | 31,361 | 14,846 | 26,877 | 6,479 | 5,120 | 111,387 |
| Switch to 1/32 | 31,361 | 14,846 | 22,669 | 12,675 | 5,120 | 113,376 |

Totals use unrounded components. Sampling without replacement changes
the inner miss term to C(A−1,q)/C(n,q). At 1/32, 104 distinct draws
suffice for 266 sampling bits. Replacing each depth-i occupancy by
2ⁱ(1−C(n−n/2ⁱ,q)/C(n,q)) gives 22,428 B of paths and 12,480 B of
samples, still 112,940 B overall.

For a case where switching wins, reshape an **eight-row** first projection
of length 2,048 into eight rows of 256 over 2²⁰ columns. At 58 old
and 45 new draws, 48-byte digests and the same framing, this costs
119,554 B versus 146,512 B clear. The analogous thresholds are 48,611
and 17,426 with multiplicities 11 and 8. This is an algebraic comparison
only. The 32-row layout has a plausible hiding route and a much cheaper
clear projection.

At 42 B per digest the 32-row clear control falls to about **86,874 B**.
A smaller challenge field is harder. Even the first B alone exceeds
2⁴², so at 266 bits this estimate needs more than 308 field bits.
Keeping K as a subfield requires a multiple of 64, returning to 320.
Changing the packing field would also change the row dimensions, lane
proof and pad ranks. For Quarter the useful lever is the cost of
authenticating the *first* projection.
