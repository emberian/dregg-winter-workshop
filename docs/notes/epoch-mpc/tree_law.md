# Withdrawing from a large spanning-tree lottery

Freeze a connected network. Each labelled edge is one ticket. A ticket
pays one unit exactly when the edge belongs to a random spanning tree.
A tree's probability is proportional to the product of its positive
integer edge weights. A holder irrevocably taps one ticket at a time.
The next ticket may depend on the answers so far.

[tree_law.py](tree_law.py) implements this rule on networks formed by
substituting copies of the complete graph on four vertices (K₄) for edges.
The copy's first two vertices are the old edge's endpoints. Its other
vertices are fresh. Different edges can be expanded to different depths.

For full depth h, m = 6ʰ, the number of internal copies is (m−1)/5 and
the rank is 1 + 2(m−1)/5. **Unit weights take h node visits and at most
4h fair bits per tap**, with no determinant updates. The graph includes
K₄ already at depth one. It has far more than a fixed number of winners.
A skew expansion can instead have linear depth.

## Why the local choices suffice

A partially expanded edge has only two ways to participate in the final
tree. Its restriction must be acyclic, and every component must touch an
endpoint because no other vertex connects to the outside.

* T joins the endpoints in a spanning tree.
* F separates them in a spanning forest with two components.

At a leaf these alternatives weigh w and 1 respectively. At a K₄ copy,
contract the internal paths of its T children and ignore the endpoint
connections absent in F children. Equivalently, draw just the T edges
on the four local vertices. They must form a tree for T or a separating
forest for F. Conversely each such pattern, with any child realizations
of the indicated types, works. The program enumerates the 16 and 8
patterns by testing connectivity with the required edge count, adding a
terminal edge for the F test.

For child masses Tᵢ and Fᵢ, a pattern S has mass

    M(S) = ∏_{i in S} Tᵢ × ∏_{i outside S} Fᵢ.

Sum the masses in each row to get its parent mass. Any scale common to
both entries of a child cancels. If the six ratios Tᵢ/Fᵢ all equal r,
the row draws are uniform and the parent ratio is 16r³/(8r²) = 2r.
The code detects the special case of identical stored pairs. On unit
full trees only small powers of two are needed at setup.

Start the root in T. At the first visit to a copy, sample its entire
pattern conditional on its assigned row, keeping this choice private.
A subsequent visit reuses it. Return only the selected leaf bit. This
also commits some information about siblings. The algorithm does **not**
retain all completions consistent with the public answers in each
individual internal state.

To prove the transcript law, imagine independent coins for every copy
in advance. Conditional on a pattern, child realizations are independent.
The factors M(S) cancel the child normalizers down the tree. This gives
exactly the stated product law at the leaves. Revealing only the coins
needed along queried paths is equivalent under every adaptive query
policy using prior answers. Conditional on any positive-probability
answer history, future answers therefore have the eager conditional law.
This handles generated reveals. It does not import externally imposed
winners, change weights, or admit new tickets mid-draw.

The reference uses a sequential seeded test generator. Different exit
orders generally give different realized trees for the same seed. For
pathwise order independence one could assign independent tapes by pool
and occurrence address. A secure implementation would still have to
prevent selective abort, seed shopping, rollback and duplicate claims.

## Exact weighted draws

In a row of total mass D, store each cumulative boundary A as the pair
divmod(A × 2ᵏ, D), where b is the bit length of D and k is the larger of
16 and the bit length of b. Draw the k high bits uniformly. When these
avoid all boundary prefixes, the bucket is already determined. On a
match, draw **one** independent low digit uniformly in [0,D) by rejection
and compare pairs lexicographically. This is equivalent to a uniform
integer on [0,2ᵏ D) tested against boundaries A × 2ᵏ, including when
several boundaries share a prefix.

There are at most 15 boundaries, so fallback probability is at most
15/2ᵏ. A fallback takes fewer than two b-bit draws in expectation. Expected
extra bits per split are below 30. With bounded edge weights, k takes
O(log m) bits. The expected online work is constant per visited copy on a
word RAM with word-sized addresses, random words and expected constant
time dictionary access. The tail is unbounded. This gives no fixed
private circuit cost. Static tables on a balanced weighted network can
consume O(m log m) bits, since a subtree with s leaves has mass of O(s)
bits at bounded weights. Setup uses large integers.

## Checks and cost

Run `python3 -B docs/notes/epoch-mpc/tree_law.py`. The independent oracle
expands ordinary graph edges and searches all connected subsets of size
|V|−1 by graph traversal. Exact rational transcript distributions agreed
on 720 initial orders for K₄, 48 schedules covering each choice of one
weighted expansion, and one 16-edge network with 2,240 spanning trees
and two copies of a shared weighted description. A win reverses the
remaining query order. Separate draw tests hit both sides of every
boundary of a row with coincident prefixes and a forced rejection.

One local Python 3.15 run, single process, shuffled complete withdrawals.
Setup compiles the supplied spec. Tap time excludes the shuffle.

| Weights | Tickets | Rank | Setup ms | All taps ms | Splits | Random bits |
|---|---:|---:|---:|---:|---:|---:|
| Unit | 46,656 | 18,663 | 34.7 | 117.8 | 9,331 | 31,729 |
| Uniform integers 1…7 | 46,656 | 18,663 | 451.5 | 123.2 | 9,331 | 149,285 |
| Unit | 279,936 | 111,975 | 243.8 | 949.0 | 55,987 | 190,360 |

Weighted compilation performed 1,119,600 pattern multiplications (31,080
products over 64 bits) and 205,260 divmods (29,963 dividends over 64 bits).
The largest row total required 67,477 bits. No fallback occurred in that
timed run. Unit compilation skipped all pattern products and divisions.

For repeated descriptions the graph itself can stay implicit. Each of
19 compiled nodes describes one level of the depth-18 unit network.
The 101,559,956,668,416 labelled tickets have rank 40,623,982,667,367.
Sampling 4,096 distinct random ticket IDs took 39.2 ms for their taps,
opening 53,666 splits. Each occurrence uses a separate heap address even
when its static table is shared. The mutable state holds the visited
internal choices and redeemed IDs. No individually authenticated deposits
or per-owner records are being constructed in this measurement.

## What the lottery promises

Delete one vertex row from the oriented incidence matrix and scale each
column by the square root of its weight to form B. An unscaled maximal
minor is zero on a cycle by linear dependence and ±1 on a spanning tree by
leaf elimination. Thus the squared minors give the tree weights. The
generating polynomial is det(B diag(z) Bᵀ)/det(B Bᵀ) by Cauchy–Binet.
Writing K = Bᵀ(B Bᵀ)⁻¹B, changing just two z entries to 1+x and 1+y
gives a two-column determinant update with xy coefficient
KᵢᵢKⱼⱼ − Kᵢⱼ². The linear coefficients are Kᵢᵢ and Kⱼⱼ. Hence distinct
ticket covariance is −Kᵢⱼ².

On a unit K₄, each edge wins with probability 1/2. Adjacent edges win
together with probability 3/16, opposite edges with probability 1/4.
A nontrivial all-or-nothing kit requires positive covariance among its
pieces. This law cannot supply that. Nor does hiding the local patterns
provide participation privacy. Even the first adjacent result changes
the second edge's chance to 3/8 or 5/8, and a coalition observing every
other result knows the last bit by fixed rank. Accesses, timing and
internal state are cleartext in this experiment.

The two-state calculation extends directly to other bounded-size
two-terminal replacement graphs by enumerating their two rows. More
generally, a tree of matroid 2-sums has a binary interface per join.
By the basis rule for a 2-sum, the two incident bases use the shared
element on exactly one side and the element disappears. Enumerating
local bases and multiplying child masses with the complementary bit
therefore gives the same recursion on bounded-size pieces. The executable
tests cover the K₄ family. No balanced bounded-piece decomposition is
assumed for arbitrary regular matroids.

## How much can be promised before a draw?

Freeze the pool with positive weights. A portfolio S owns the aggregate
proceeds of some labelled edges. Each selected edge pays one fungible
unit with the same maturity and recourse. The minimum total in any draw
is exactly the number of components of the graph after deleting S, minus
one. Every tree must bridge those components using owned edges. Conversely,
span each component with unowned edges, contract the components and pick a
tree between them. All these choices have positive probability.

[claim_floor.py](claim_floor.py) evaluates this minimum on the same
recursive network. At a node keep the two minima F,T conditional on the
outside state. A tree can shed an edge on its terminal path to make a
separating forest. A separating forest can add a crossing edge to make
a tree. Consequently T−F is zero or one. Add the child F values, then
use the six difference bits to index a table of 64 pairs of corrections.
This follows by minimizing the child payouts over the sampler's legal
patterns. After building the tree, changing membership of one leaf needs
one such recombination per ancestor. This gives a guaranteed total. The
distribution of the residual for arbitrary holdings can still be complex.

On 11 edges the table agreed with explicit minimization over 192 trees
and with the deletion formula for all 2,048 portfolios. On a full depth
seven network, all 46,656 tickets in one top-level child pay **exactly**
18,662 plus its one connection bit. Among the six children exactly three
such bits pay. Pooling all six therefore frees three more certain units
than summing their separate minima. Those units cannot also be sold as
unencumbered contingent claims. Two equal-size portfolios scattered by
a seeded shuffle guaranteed 438 and 463 units. These are examples, not
a distributional estimate. Neither the certain amount nor the identity
of a bundle should be assumed safe to disclose.

One possible use is to irrevocably pledge a portfolio, issue a fixed
claim against its floor, then pay the residual to its owner when needed.
This requires control of the aggregate proceeds, a single accounting of
encumbrances through splits and exits, and independently usable backing.
It does not give the venue permission to reduce existing individual
payouts. There is no private custody, funding or availability protocol in
this calculation.

    python3 -B docs/notes/epoch-mpc/claim_floor.py
