# Which heads can change a decision?

A low-rank exchange can move the entire error into a deciding head with **zero observed energy transfer**. A sound substitute is to weight earlier errors by how strongly the registered exchanges can transmit them. In a synthetic 32-head control this certifies 44 of 64 decisions at a precision where the global bound certifies none.

[Integer control](../../../scripts/epoch27/syndropil/head_flux.py) · [Scalar bound](../global-minimum.md) · [Private circuit costs](../lossless-proof.md)

## A rank-one counterexample

Start at (2,1). After absolute value, the exact state x is (2,1) and an admissible candidate y is (2,2), since each candidate dominates both signs of its input. Rounding upward to even integers gives exactly this candidate. Local excess energies are (0,3). Swap heads by I − vvᵀ with v = (1,−1). The candidate is unchanged, so even exact metering of its incoming and outgoing energies reports zero transfer on both heads. Now compare the first coordinate with 3/2. The proposed decision is wrong despite zero local excess on the deciding head. The error moved from (0,1) to (1,0). This embeds in any larger network by adding identity channels.

In general, for a linear exchange W the needed flux into k is

    ‖(We)ₖ‖² − ‖eₖ‖²         where e = y − x.

Knowing that expression on y alone misses the cross term with x. Rank bounds the dimension of the update. A single dimension suffices to change a scalar decision.

Exact conservation of each head's squared norm for every input does force block diagonal mixing. Input supported on one head must remain there. A claim about 32 *arbitrary* quadratic forms has no such automatic decomposition. With one positive definite form whitened to I, the mixer must be orthogonal and commute with each remaining symmetric matrix. For example a diagonal matrix with distinct entries forces diagonal signs, and one further matrix with every entry nonzero forces all signs equal. The projectors onto heads are a deliberate design choice. Within a head, any orthogonal map preserves the chosen norm.

## A certificate that follows the readout backward

Partition the network into segments of independent heads, with a fixed exact linear Wₜ between segments t and t+1. Within each segment use orthogonal mixes and absolute values with the candidate bounds above. Write dₜₖ for the candidate's final squared norm in head k minus its squared norm **at entry to this segment**, after the previous exchange. These are all nonnegative. If a,b are the true and proposed preactivations and h ≥ |b|, then

    (h−|a|)² ≤ (b−a)² + h²−b²

by h|a| ≥ ab. Summing and telescoping bounds each head's squared error at exit by its squared error at entry plus dₜₖ. The [pair sorting inequality](../global-minimum.md) also works inside a head.

Give segment t a nonnegative block diagonal metric Λₜ with one scalar λₜₖ times identity per head. At every exchange require

    Λₜ − Wₜᵀ Λₜ₊₁ Wₜ  positive semidefinite.

Multiply the local inequalities by their weights. The exchange condition pays for the next weighted entry error from the previous weighted exit error. With a common exact start,

    e_finalᵀ Λ_final e_final ≤ B = Σₜₖ λₜₖ dₜₖ.

An uncertain start needs its weighted error added. For each rival let g be the winner's readout row minus the rival's row and m the positive proposed margin including biases. Require gₖ = 0 wherever the final weight vanishes. Weighted Cauchy proves the reference strictly prefers the winner if

    m² > B Σ_{k with positive final weight} ‖gₖ‖² / λ_final,k.

Different rivals may use different metrics on the same charges. For two coordinate scores put final weights one on their heads, zero elsewhere and test m² > 2B. For a continuing sequence, account for all carried state and condition on earlier certified choices. A winning ID does not reset the error.

## Cheap checks for structured exchanges

Suppose every head splits orthogonally into bypass coordinates and designated ports, with only the ports mixed. Check the matrix condition on the port space and require incoming weights at least outgoing weights for every nonempty bypass. A rank bound alone does not specify these ports.

For a rotation R with rows (c,−s),(s,c) on two scalar ports with outgoing weights a,b, let u,v be the diagonal entries of Rᵀ diag(a,b) R and w = |cs(a−b)|. Choose incoming weights

    p = max(a, u+w),     q = max(b, v+w).

The difference matrix on the ports has nonnegative diagonal and determinant at least w²−w² = 0. Rounding each incoming weight upward at each backward step remains safe. Using max(a,b) for both instead gives a binary dependency cone when the terminal weights are binary. Whole-head permutations can simply permute the weights backward. Many weak exchanges can make the weighted bound loose. Retain the global test as an independent alternative.

## Exact arithmetic control

Run `python3 -B scripts/epoch27/syndropil/head_flux.py` from the repository root. For each of 64 seeded inputs, 32 eight-coordinate heads undergo eight segments of eight layers. A layer applies signed permutations, two normalized four-point Walsh transforms per head and absolute values. After each nonfinal segment, each of four readout heads rotates its first coordinate with that of a fresh other head using (c,s) = (399,40)/401. The update has rank eight on 256 coordinates. Largest first coordinate among the four readout heads wins, ties by lower ID.

The oracle retains rational values. The candidate rounds magnitudes up to multiples of 2⁻ᵇ on readout heads and four times that spacing elsewhere. Exchanges are exact. Each comparison checks the actual error against every bound by integer cross multiplication. The last column rounds the backward weights up to multiples of 1/256.

| b | Matching IDs | Global | Cone | Weighted | Rounded weights |
|---:|---:|---:|---:|---:|---:|
| 0 | 64 | 0 | 0 | 0 | 0 |
| 3 | 64 | 0 | 0 | 4 | 4 |
| 6 | 64 | 0 | 24 | 44 | 44 |
| 9 | 64 | 34 | 59 | 63 | 63 |
| 12 | 64 | 59 | 63 | 63 | 63 |

A stronger exchange at the **same rank** reverses the advantage. Swap the cosine and sine numerators, keeping b = 6 and the same inputs. All 64 decisions still match their new references. The global test certifies zero, the cone six and either weighted test five. For (a,b) = (1,0) the new incoming weights are (1, ≈1.09), so here the simple cone is cheaper and tighter.

The favorable schedule keeps later noise in each departing head away from the readout. A trained model with frequent dense exchanges is a separate test. This is a terminal decision experiment. It establishes neither a distribution nor an exact trace.

The fast path can emit 256 private segment charges. A streaming checker can accumulate three budgets given a claimed winner and registered weights. Checking charges requires the bound segment endpoints and exchanges. Reusing bypass squares needs 9 × 256 boundary squares plus 7 × 8 changed port squares, versus 512 endpoint squares globally. Both need the 16,384 local pairs of sign inequalities and all intervening linear wiring. The metric checks can be amortized at model registration. The relation requires one pass through the candidate network, with no reference pass. A clear streaming implementation can keep two 256-coordinate buffers. Retaining one candidate scalar per gate would take 32 KiB at 16 bits before any additional ports, proof data or range witnesses. Width and absence of wrap must be proved separately.

The script sees all values and uses no challenges. A hidden version needs binding of model, metric checks, request, prior state, candidate wires, charges and comparisons before any randomized checks, with only authorized outputs disclosed. A provider holding the clear input still learns it. Proof bytes, rounds and private wall time are unknown. The next useful comparison is a matched direct gate circuit, since local inequalities alone can already cost more than computing the exact absolute value.
