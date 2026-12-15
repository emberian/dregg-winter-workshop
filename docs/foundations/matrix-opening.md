# A row permutation changes which Quarter messages can be hidden

**Follow-up.** The [row argument](row-argument.md) rules out the mixed lane disclosure for generic hiding. The [measured experiment](../WORKSHOP_STATE.md) batches the word claim separately.

Pair adjacent rows and fold the five remaining row variables by ordinary
partial sumcheck. On the [Quarter](recursive-proof-budget.md#where-bilinear-compression-helps)
shape, **the placement of the eight uniform rows matters**. Keeping them
contiguous leaves a 20-dimensional shortfall in a sufficient hiding test.
A fixed XOR of two address bits closes the gap on three seeded trials.
This makes a smaller row commitment worth testing, though the projected
saving is only a few kilobytes. There is no new spend verifier here.

Run the [experiment](../../dreggference/scripts/matrix_opening.py) from the root.

```sh
python3 -B dreggference/scripts/matrix_opening.py
```

The script uses the project's Rust field operations, power basis and coset
coordinates. For an already built matching library, append
`--rlib target/debug/libdsig_binfield.rlib` to skip Cargo. It reads the 58
distinct indices from the seeded proof's expanded tree. For the larger
domain these select points in its first half. The challenges and single
ring-switch point are synthetic. They do not replay Fiat–Shamir.

## Which inner product to open

The existing final question is the trace of a two-by-two matrix. Write
`v = Dᵀt` and `z = aᵀFt + bᵀFv`. One could fix the two cross terms
`c = aᵀFv`, `d = bᵀFt` before drawing λ and open just

    (a + λb)ᵀ F (v + λt) = c + λz + λ²d.

For an already fixed F, a wrong z passes the polynomial identity with
probability at most 2/|E| over fresh uniform λ. This costs 80 bytes before
the opening and gives no direct way to authenticate F. It also inherits
all the work that produced a, b and t.

[Ligerito, sections 4–5](https://angeris.github.io/papers/ligerito.pdf#page=10)
suggests a better starting point. It accepts an **arbitrary** public
inner product. Stop [the current opening](../../dsig-v2/crates/dsig-binfield/src/pcs.rs)
at the ring-switch claim, before the six affine folds and eight tail
rounds. That claim already has the form ⟨F,W⟩ = σ. Use the following
variant of the single matrix check, transposed relative to the paper.

1. Keep the existing table and batch. To merge rows, map old address (u,y)
   to (u >> 1, 2y + (u & 1)). Each of 24 data rows now has 128 leading
   pad words, leaving 24 × 384 = 9,216 usable words. Eight entire rows
   remain uniform. For either layout with 2ʰ rows, let committed row i
   read logical row `i XOR ((i & 3) << (h − 2))`. Apply this permutation
   to **all** public weights too, including any separate word claim.
2. Use row *values* and column novel-basis coefficients. This is an
   invertible change from the original coefficient table. Evaluate each
   row on the same additive coset and commit once to columns of the
   encoded matrix before receiving claims. For a single bit claim the
   dual weight at (i,j) is φ of the logical row equality weight times
   the j-th column monomial, with φ applied to the whole product.
3. Sumcheck only the h row variables of Σᵢ⟨Fᵢ,Wᵢ⟩. Each round sends
   constant and quadratic coefficients. Their linear companion follows
   from the running claim. After fresh challenges r, send the row
   Y = Σᵢ eq(r,i) Fᵢ over E. Check the final scalar against
   ⟨Y, Σᵢ eq(r,i) Wᵢ⟩ directly. This costs verifier arithmetic over W.
4. At each sampled column j check Enc(Y)ⱼ against the same weighted sum
   of the authenticated entries. When the row weights span E over the
   base field K, this recovers five entries from the other entries and Y.
   The verifier must reconstruct the full leaf before hashing. A row
   commitment on its own still needs these preimages.

The construction would change the commitment, transcript and verifier.
No second proof for the original terminal trace is needed. Recursively
committing Y is a separate choice.

## What the rank experiment checks

Here K = GF(2⁶⁴) and E = GF(2³²⁰). Follow the fixed-coin translation argument in
[the current hiding implementation](../../dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs).
Pads can preserve the sampled values by interpolation. On the uniform rows
the five K coordinates of eq(r,i) must have rank five. Then changes
vanishing on the samples can also restore Y, coefficient by coefficient
in a basis for polynomials vanishing there.

To preserve both, use outer products of the kernel of those five rows
and the kernel of the sampled evaluation matrix. The script computes the
images of these shifts on 320 packed lane coordinates and 10h round
coordinates. It checks the ring-switch identity and every sumcheck
transition on the unit inputs. One E relation fixes the last scalar
from Y, so the target dimension is 320 + 10h − 5.

| Shape | Contiguous, seed 23, every column | Permuted, each of seeds 23–25 | Initial columns sufficient |
| --- | ---: | ---: | ---: |
| 32 × 512 | 345 / 365 | 365 / 365 | 190 |
| 64 × 256 | 355 / 375 | 375 / 375 | 101 |

With contiguous rows only the final quadrant can change. After folding
the first h−2 bits its surviving vector must be zero to leave Y fixed
when the last two selector factors are nonzero. The last two rounds
therefore contribute no variation, accounting for 2 × 2 × 5 missing
coordinates. This refutes that particular sufficient rank criterion.
Other shifts using the remaining data-row pads might still work.

The new first rank has a different calculation from the affine pencil
in [the earlier review](../../dsig-v2/notes/hiding.md#7a-an-outside-review-2026-12-12-unverified-here).
For the XOR permutation, each of the two high bits of a uniform row is
the complement of one low bit. Exclude challenges 0 and 1, costing
at most 2h/|E|. Up to a common factor the eight weights are square-free
monomials in three independent ratios x,y,z. Each linked pair of bits
gives a quotient of two independent uniform samples from E excluding
0 and 1. An unpaired bit gives one such sample. Each ratio has maximum
point mass 1/(|E|−2). At 64 rows fix the extra free bit and use eight
of the sixteen weights.

For independent uniform x,y,z in E put Q = |K|. The following counts
bound failure of the eight weights to span E.

* x in K costs Q⁻⁴. Otherwise U = span(1,x) has dimension two.
* For B = U + yU, dimension two implies y in K since the extension has
  prime degree five. This costs Q⁻⁴. Dimension three requires y to be
  a ratio of nonzero elements of U. Dividing pairs by common K scaling
  bounds this event by (Q²−1)² / ((Q−1)Q⁵) < 2Q⁻².
* If dim B = d, failure of B + zB requires some projective K-linear
  functional annihilating B also to annihilate zB. There are
  (Q^(5−d)−1)/(Q−1) choices. For each, multiplication gives a nondegenerate
  pairing, so z satisfies d independent constraints. This costs at most
  (Q+1)Q⁻³ for d=3 and Q⁻⁴ for d=4.

Multiplying the uniform bound by (|E|/(|E|−2))³ and adding the excluded
challenges gives less than 8Q⁻⁴ for h ≤ 6. This covers only the first
rank. The second rank is observed on three seeds. Its failure probability,
real word-claim weights, authentication leakage, aborts and adaptive
transcripts remain open. The eight-row layout cannot be enabled by
lowering the existing affine implementation's minimum.

## Conditional byte screen

Use [Dao, Kominers and Thaler, Theorem 5.12 and Corollary 7.8](https://opencryptology.org/2026/2056)
for the ordinary multilinear fold at Johnson agreement in characteristic
two. For k columns, n = 512k and D = k−1, choose the largest integer A
with ((A−1)/n)ᵠ ≤ 2⁻²⁵⁵. The script checks the multiplicity by integer
squaring. The exceptional probability for folding is bounded by
h(2m+1)³n² / (3D |E|). At 32 rows and 58 queries the numerator after
division by 3D is below 756,452,165,637. The list column uses the
classical intersection bound for common agreement across the rows.
These are separate terms. Neither establishes a composed QROM bound.

| Rows | Queries | A | m | List ≤ | Expected opening |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 57 | 11,799 | 26 | 562 | 68,440 B |
| 32 | 58 | 12,447 | 7 | 149 | 69,128 B |
| 64 | 57 | 5,900 | 25 | 533 | 70,133 B |
| 64 | 58 | 6,224 | 7 | 147 | 71,028 B |

Keep the 5,960 B remainder of the seeded 71,984 B opening, replacing
20 pairs of E elements by h pairs. Charge 40k bytes for Y, and use
[expected shared paths and samples](../../dreggference/scripts/opening_budget.py)
at 48 bytes per digest, independent draws with replacement and five
recovered symbols. At 32 rows and 58 queries, adding the unchanged
21,672 B prefix yields about **90,800 B**. This single matrix check
cannot by itself deliver the 22 kB design goal. Its most useful result
is the explicit layout and a check for future changes to the fold.
