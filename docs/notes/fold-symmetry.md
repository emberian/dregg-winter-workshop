# Which summaries commute with a random row fold?

A precommitted summary that lets the verifier compute d independent
linear measurements of the projected row needs **32d base words**.
At equality it is a reversible encoding of exactly the same d column
measurements on every row. The measurements may be selected *after*
the row challenges. This extends the [fixed query count](row-dimension.md)
to a family of alternative verifier queries, including mixtures of
different columns.

## The observation space

Write F ∈ K^(R×C), K = GF(2⁶⁴), E = GF(2³²⁰), R = 2ʰ. Take arbitrary
F on retained coordinates. Fold to Y = λᵀF where λᵢ = eq(r,i) for h
independent uniform r coordinates in E. Fix any function S of F with
at most |K|ᵇ outputs. For example, S could concatenate the full leaf
preimages at a set of sample indices, even if each leaf mixes columns.
Fix the index set independently of r. We ask which E-linear forms
Yx the verifier can compute from S and r for **every** F. Each x may
depend on r and the indices, but must be common to all F.

Let W annihilate the K-span of differences F−G with S(F) = S(G).
Then dim W ≤ b, since the values of a basis of W on F are determined
by S and realize all |K|^(dim W) possibilities. The computable forms
are exactly the kernel of

    x ↦ λ ⊗ x  modulo W extended to E.

Indeed, a form is computable precisely when it is constant on every
fiber of S. Extension of scalars preserves the kernel of the linear
equations given by the differences.

At the Boolean challenge selecting row i this kernel is the extension
of Uᵢ = {x ∈ K^C | eᵢ ⊗ x ∈ W}. The row spaces eᵢ ⊗ Uᵢ are disjoint
in direct sum. Some Uᵢ therefore has dimension at most ⌊b/R⌋. If
b < Rd then at that point a (C−d+1)-minor of the displayed map is
nonzero. Its degree is at most h(C−d+1), so the probability that d
forms are computable is at most h(C−d+1)/|E|. For 32 × 456 this is
below 2⁻³⁰⁸. Independent draws after the fold allow averaging this
bound over the sampled set.

At b = Rd the same argument applies unless every Uᵢ has dimension d.
Then W is exactly the direct sum above. Whenever all λᵢ are nonzero
the kernel is the intersection of the extended Uᵢ. Dimension d forces
all Uᵢ to be a single U. A basis of U measured on every row gives Rd
independent K symbols. S determines all of them, so at this alphabet
size it is a bijective recoding. Conversely this construction works
at every r. The excluded zero factors cost at most 2h/|E|.

When Y is supplied separately, these Rd symbols have exactly (R−5)d
free K coordinates at rank five. To see this, extend the basis of U to
all columns and apply the fold in that basis. Each of the first d
columns has its own rank-five constraint, and the others impose none
on those d. Thus even a nonlinear recoding at equality leaves **27d**
base words to reconstruct the leaf preimages given Y. This last count
conditions on Y alone. The [row argument](../foundations/row-argument.md)
and rank checks are needed to condition on the lanes and rounds too.

This concerns exact computation of folded values from a fixed summary.
It excludes a verifier using additional witness-dependent advice, choosing
its indices as a function of r, or checking a relation with a separate
proof in place of computing the values. It does not bound Merkle path
compression or the cost of a general commitment to linear forms.

## What if we fold another axis?

Split each row into two length-228 rows. A sixth binary sumcheck round
can fold this axis before or after the other five at fixed challenges.
Encode the two halves separately and pack both values into each leaf
of a single height-17 tree. This changes the target to a length-228
projection. Even though the projections commute, each sampled leaf now
needs 64 K words and the final projection still supplies just five.
Knowing both intermediate projections would give ten equations but
would double the terminal message back to 456 E elements.

At 56 independent draws, use [the row wire estimate](row-dimension.md)
with 48-byte digests, shared paths and 80 bytes per extra round. The
numbers are expected bytes rounded after summation. No new proximity
or composition bound is assumed for the split.

| Layout | Paths | Leaves | Projection | Other | Total | Mask slack in K |
|---|---:|---:|---:|---:|---:|---:|
| 32 × 456 | 30,417 | 12,095 | 18,240 | 26,432 | 87,184 | 1,219 |
| 64 × 228 | 27,730 | 26,426 | 9,120 | 26,512 | 89,788 | 557 |

Slack subtracts R·56 sampled K values, 5(C−56) projection coordinates
and 320+10h−5 lane and round coordinates from 5,376 mask words at 56
distinct samples. These counts presume full ranks. The direct even/odd
split **fails** the sample masking test. Its 48 data rows have only 36
pad coefficients each. Evaluation at 56 distinct points has rank 56 on
all coefficients and 36 on the pads, leaving 48·20 = 960 K dimensions
of sample variation that pads cannot conceal for arbitrary data.

One could permute the retained table and all weights to allocate eight
uniform rows, 32 rows with 63 leading pads and 24 with 64. This uses
exactly 5,376 masks and 9,216 other words. The leading coefficients
restore interpolation. The rank-375 test, earlier batch and adaptive
hiding would still need work. Even granting those checks, the split
already costs about 2,605 B more on average.

Run [fold_symmetry.py](../../dreggference/scripts/fold_symmetry.py)
with `python3 -B dreggference/scripts/fold_symmetry.py`. It enumerates
the equality cases for two rows and three columns over GF(2) and
computes the expected costs by exact rational occupancy.
