# What a permanent archive learns from an opening

Neither current opening warrants an everlasting privacy claim. For a given
public statement and allowed outputs, compare the distributions of **all**
archived bytes from two valid witnesses, even after the observer gains
unlimited computation. Small total variation distance gives statistical
witness indistinguishability. Statistical zero knowledge additionally needs
an efficient simulator from the public input in the stated model. A proof
cannot hide information already determined by that input. Assess note
commitments, nullifiers, memos and traffic separately.

## Which equations can be hidden?

Fix the public coins. For an affine binary observation
`y = c + A d + B r`, take `r` uniform on m independent bits and write
`b = rank B`. Each reachable output has exactly 2^(m−b) preimages for
that d. Two data assignments have identical distributions iff their
difference maps into im B. Otherwise their supports are disjoint. On a
linear space of admissible changes represented by the columns of A,
`rank [B A] − rank B` counts the independent exposed linear coordinates.
Full row rank suffices. The weaker certificate
[`B X = A`](../../dsig-v2/lean/Dsig/Crypto/JointMaskTranslation.lean)
already supplies a reversible translation. Separate tests can miss a
disclosure, as in the pair (r, r XOR d).

For [RowLab with separate η](../foundations/row-argument.md), sampled
columns and Y are matched first. The remaining 320 packed lane coordinates
and ten extension elements give 370 coordinates over GF(2⁶⁴). The final
claim fixes five, leaving a target of **365** for the
[solver](../../dsig-v2/crates/dsig-binfield/src/row_shift.rs).
The [slab tests](../../dsig-v2/crates/dsig-slab/src/zk.rs) include the
earlier padded batch in fixed-coin comparisons, including a four-segment
Keccak fixture. A fixture does not bound rank failure or cover every spend.
The [scalar experiment](no-y-masks.md) checks a different 320-bit map
with synthetic claims. Its translation does not cover arbitrary extra
lattice messages.

Two gaps survive even a universal algebraic certificate.

* The [slab](../../dsig-v2/crates/dsig-slab/src/zk.rs) rebinds an
  [XofRng](../../dsig-v2/crates/dsig-field/src/rng.rs) to data and context.
  With one 32-byte seed and fixed input there are at most 2^256 possible
  streams. A 2,890-word bank has 184,960 bits. Its distance from uniform
  is at least 1 − 2^(256−184960). For a fixed linear observation ideally
  uniform on a rank-b image the analogous lower bound is 1 − 2^(256−b)
  when b > 256. This rules out replacing the real distribution by those
  ideals statistically. It alone gives no lower bound on the distance
  between two witnesses' real views.
* [Plain BinPcs](../../dsig-v2/crates/dsig-binfield/src/pcs.rs) is public.
  [RowLab](../../dsig-v2/crates/dsig-binfield/src/row_tree.rs) hashes tree
  ID, address and 32 field symbols with no separate leaf salt. Translated
  pads can change unopened columns, hence sibling digests, the root and
  challenges. Even with salts, consistency with many openings says nothing
  about their relative probabilities. Include every digest, the adaptive
  query schedule, rejection behavior and repeated uses in a joint proof.
  With public deterministic challenges, one possible argument sums matching
  transcript probabilities on branches where the challenges recompute
  correctly. This requires matching the complete branch and bounding the
  actual mass of bad branches. Independently uniform challenge estimates
  alone do not supply that bound.

## A possible statistical leaf commitment and its cost

Here is a design calculation for the 2^18-leaf row tree. Give each leaf
independent uniform 1,064-bit randomness R. Before challenges sample one
independent public uniform binary Toeplitz matrix T of shape 384 × 1,064.
Commit inside the tree to the pair

    H₀(address, R),  H₁(address, column) XOR T R

using distinct 384-bit hash domains and binding the matrix and tree
context. Reveal R with each sampled column. Two openings of the same
pair to distinct columns imply a collision in H₀ or H₁. Merkle binding
still needs its own computational assumption.

For fixed columns independent of T, revealing H₀ costs at most 384 bits
of average conditional min-entropy. By two-universal hashing, the second
component is within ½·2^((384+384−1064)/2) = 2^−149 of uniform jointly
with T and the first component. The Toeplitz family works because for a
nonzero input the extreme set bit gives a triangular system of 384 fresh
diagonals. Conditional on T, leaf coins are independent. Telescope the
product distributions and average over T to get ≤ 2^−131 for all pairs
against the ideal, hence ≤ 2^−130 between two fixed tables before opening.
Hashing those pairs into a tree preserves that bound.

This costs 133 bytes per distinct query (7,448 bytes for 56), 181 bytes
for the shared matrix seed with canonical padding, and **33.25 MiB of
independent randomness** per tree before algebraic masks. A short XOF
seed loses this statistical argument. This is a proposed commitment
bound only. For adaptive disclosure, suppose subsequent prover behavior
uses R only to reveal queried leaves. For each fixed table, extend both
the real and ideal pair vectors by the same conditional kernel. On first
query, draw R uniformly among openings to that column, reporting failure
for an empty fiber. Cache the answer. Independence given T and the table
makes this extension exact on the real side. Data processing bounds the
ideal failure probability and the distance to real by 2^−131 per table.
Thus the ideal wrapper needs only queried columns, even adaptively.
One still needs an algebraic hiding argument for those queries and all
messages conditional on the ideal vector. Efficient conditional sampling
may be hard. A simulator and a new soundness analysis remain open.

## Why hiding the last OuterLab71 vector cannot suffice

A hypothetical deterministic short-fat map of 8,348 × 70 binary
coordinates into 2,136 bytes averages 2^(584360−17088) = 2^567272
preimages over byte strings, counting empty fibers. A projection onto
the first 17,088 bits has exactly that count everywhere and leaks every
projected bit. For fixed inputs giving distinct roots, distance is one.
The actual [OuterLab71 root](../../dsig-v2/crates/dsig-lattice-pcs/src/commit.rs)
uses decomposed tier-one commitments, short blinders expanded from a
32-byte seed and optional bridge mask digits. A statistical argument
would need fresh conditional entropy and a proved mixing property of
the actual ring map for each allowed witness.

The [bit opening](../../dsig-v2/crates/dsig-lattice-pcs/src/prover.rs)
sends the exact Hamming weight. At the all-zero Boolean MLE point, the
zero table and a unit vector at any other address both evaluate to zero,
yet the weights are 0 and 1. Thus even the prefix perfectly separates
those inputs given the same requested evaluation. This tests hiding of
the **commitment plus opening** for a generic bit column. It does not
exhibit two valid spends. Even ideal fresh independent padding bits
cannot hide a one-bit weight difference exactly. With n such bits the
distance between the two shifted binomials is the central atom
`choose(n, floor(n/2)) / 2^n`, about 0.00183 for n = 184,960.

Other visible fields include FastBool's retry and 160 projections,
sumcheck messages and final evaluation, eight row evaluations in the
one-limb control, u_v and the row-fold nonce. The masked linear interface
also binds the mask evaluation. [OuterLab](../../dsig-v2/crates/dsig-lattice-pcs/src/outer_lab.rs)
sends t and h messages, JL projections and traces, and fold nonces.
A fresh Gaussian response at the end cannot alter any earlier marginal.

The [85-ceiling experiment](ring71-metric.md) has 22,431 bytes of z
and 19,224 of final t in a 71,082-byte body. That leaves **29,427 bytes**
elsewhere plus a separate 2,136-byte root. The 23,135-byte z belongs
to the [71,786-byte control](outerlab-breakdown.md). These are serialized
sizes, not independent leakage counts.

For a private scalar backend, bind the trace before weights and the
late carries before aggregation. Start from the permitted scalar outputs.
Eliminate or jointly mask weight, projections, cross-terms and row values
from the first round. Prove the prefix distribution including retries,
then prove the terminal response distribution conditioned on that prefix,
with fresh entropy and explicit norm and rejection bounds. Price this
complete protocol before assigning it a size target. Until then treat
both the archived hash transcript and any encrypted memo as requiring
separate longevity analysis. Off-chain delivery reduces replication but
cannot erase copies retained by observers.
