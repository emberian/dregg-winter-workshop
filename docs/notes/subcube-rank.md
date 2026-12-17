# How many base-field masks hide one Ext5 evaluation?

For an 18-variable multilinear table, **nine consecutive slots starting at a
16-aligned offset** get within one bit of the 16-slot cube's rank guarantee.
The limiting factor here is the shared selector outside the cube.

Let K have p elements and E be its degree-five extension. Draw the m point
coordinates independently and uniformly from E. Place independent uniform
K masks at a fixed set of addresses. Conditional on the point, their
contribution is uniform on the K-span of their multilinear weights, since
each element of the image has equally many preimages. Below, failure means
this span has dimension less than five.

| Slots | Free address bits k | −log₂ failure inside block | −log₂ failure including selector, m = 18 |
|---:|---:|---:|---:|
| 8 | 3 | 241.955 | 241.955 |
| 9 | 4 | 301.943 | 300.484 |
| 16 | 4 | 484.588 | 301.136 |
| 32 | 5 | 727.542 | 301.243 |

Values use p = 2⁶¹ − 2⁵⁴ + 1 from dsig-field. Each of the m−k fixed
address bits contributes a common factor r or 1−r. Hence for internal failure
probability F, total failure is 1 − (1−F)(1−p⁻⁵)^(m−k). The numbers above
describe one independent draw. A joint transcript requires the rank of the
remaining mask space after conditioning on all other disclosures. These
numbers confer no guarantee for adversarially chosen points, reused masks,
or an entire Fiat–Shamir protocol.

## Exact law for complete cubes

Start with U = K. Adding a free address bit replaces U by the span of
(1−r)U and rU, exactly U + rU. This also works for r = 0 or 1. For
0 < dim U < 5, equality U + rU = U holds precisely for r in K.
Indeed, stability under r outside K implies stability under K[r] = E
by the tower law, which forces U = E.

Thus four coordinates outside K suffice. The converse fails. Choose
t outside K and take odds r/(1−r) equal to t, t², t³, 0. The first
three coordinates already produce 1, t, t², t³, t⁴ up to a common
nonzero factor, since t⁴ = t·t³. The fourth coordinate lies in K.

Write b = p⁻⁴, a = p⁻² − b, h = 1−b and c = 1−p⁻². For any current
space of the indicated dimension the transition probabilities are

| Current dimension | Stay | Grow by one | Grow by two |
|---|---:|---:|---:|
| 1 | b | h | 0 |
| 2 | b | a | c |
| 3 | b | a | c |
| 4 | b | h | 0 |
| 5 | 1 | 0 | 0 |

For dimension two and r outside K, growth by one means U intersects rU
in a line. Count ordered independent pairs u,v in U with r = u/v.
Every such r occurs p−1 times, one per nonzero vector on the line.
There are (p²−1)(p²−p)/(p−1) = p³−p such r, giving probability a.

For dimension three take a nonzero K-linear functional L on E. The pairing
L(xy) is perfect because multiplication by a nonzero x is bijective.
For r nonzero, (U + rU)⊥ = U⊥ ∩ r⁻¹U⊥, with dim U⊥ = 2. Inversion
permutes the nonzero field elements, so the same counts apply.

After k ≥ 3 steps failure allows at most three strict increases. With zero,
one or two increases all paths fail. With three, only 1 → 2 → 3 → 4 fails.
Choosing the positions of these increases gives the exact formula

    F(k) = b^k + k h b^(k−1) + binom(k,2) h² b^(k−2)
           + binom(k,3) h a² b^(k−3).

In particular F(3) ≤ 4p⁻⁴, F(4) ≤ 10p⁻⁸ and F(5) ≤ 20p⁻¹².
For these bounds, the first three terms are at most binom(k,2)b^(k−2)
by a union bound over k−2 coordinates in K. The last term is at most
binom(k,3)p⁻⁴ b^(k−3).

## Eight plus one

Use addresses 0000 through 0111 and 1000. Let U be the first three bits'
cube span and w the weight of its 000 corner. The fourth coordinate r gives
the span of (1−r)U and rw.

* Dimension at most three always fails. Its probability is
  L = b³ + 3hb² + 3hab.
* Dimension four with w = 0 also always fails. Its probability is
  D = 3p⁻⁵ h c. Exactly one of the first three coordinates must be 1
  and the other two must produce dimension four.
* In the remaining dimension-four case, failure has probability 1/p.
  For r ≠ 1, the odds r/(1−r) range bijectively over E excluding −1.
  Exactly p⁴−1 of these odds lie in U/w since w belongs to U. The
  exceptional r = 1 also fails, giving p⁴ failures out of p⁵.
* Dimension five fails precisely for r = 1.

Consequently the internal failure probability is exactly

    L + D + (F(3) − L − D)/p + (1 − F(3))/p⁵.

[SubcubeRank.lean](../../dsig-v2/lean/Dsig/Crypto/SubcubeRank.lean)
checks with `#guard` every transition on all 373 nonzero K-subspaces for
K = GF(2), E = GF(32), and compares the eight- and nine-slot formulas
against all 32³ and 32⁴ point choices using direct multilinear weights
(from `dsig-v2/lean` run `lake env lean Dsig/Crypto/SubcubeRank.lean`).
