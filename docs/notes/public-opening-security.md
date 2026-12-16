# When does the public opening bind?

[Catgrad cut](../../scripts/epoch27/catgrad_cut.py) · [Exact argmax](argmax-proof.md) · [Interactive fork trees](cox-security.md) · [Small-field experiment](../../scripts/epoch27/public_opening_game.py)

A false linear opening gets at most **two exceptional nonzero challenges per fold** if the prover's group coefficients are fixed before each draw. This gives a conditional bound for both public controls without obtaining a tree of hash forks. The timing of that coefficient access is a substantive assumption. Neither Python verifier receives the coefficients.

Write p for the prime scalar order, N = p−1, and m for the number of sumcheck rounds. The field terms below bound acceptance of an incorrect public result. They exclude group relations and failures to bind the statement.

| Control | m | Field term for one interactive play |
|---|---:|---:|
| Catgrad, 64 products | 6 | 37/N |
| Argmax, five rows and three jobs | 10 | 61/N |
| Argmax, 248,320 rows and one job | 23 | 139/N |
| Argmax, 248,320 rows and 72 jobs | 30 | 181/N |

These are upper bounds under uniform interactive coins. The last two are parameter calculations. The classical random-oracle accounting below includes the prover's query budget.

## The coefficient experiment

Give each independently sampled generator label its own basis vector in a free vector space over F_p. Repeated labels denote the same vector. Expand known derived points, including registered model columns, in these coordinates. Other independent generators can occur in prover messages. Group operations act linearly. Equality in this experiment means coordinate equality.

For a vector of length 2ᵈ, let C be the commitment, q the public linear functional and a its claimed value. Require C to have zero coefficient on the fresh query generator U. The initial bases and target point are

    Bᵢ = Gᵢ + qᵢ U
    S  = C + a U.

Then S lies in span(B) exactly when C = Σ zᵢ Gᵢ with no other coordinates and a = ⟨q,z⟩. The G coordinates uniquely determine z even if q was chosen later. This is why a commitment to the products or bits must be fixed **before** the outer checks. A verifier-derived commitment may be computed later from a table already fixed at that time.

If U were available before an unrestricted commitment, one could include the correction (⟨q,z⟩−a)U in C when q and a are known. The displayed equivalence would fail. Freshness suffices here. For an independently derived C with known support, zero U coefficient already follows from its construction.

## A single fold

After seeing all earlier challenges the prover fixes arbitrary L and R. The verifier draws t ≠ 0 and sets

    B' = B_left + t⁻¹ B_right
    S' = S + t⁻¹ L + t R.

For an honest vector z the cross terms are L = ⟨z_left,B_right⟩ and R = ⟨z_right,B_left⟩. Expansion gives S' = ⟨z_left + t z_right,B'⟩.

Suppose instead S is outside V = span(B). Choose a linear functional λ vanishing on V with λ(S) ≠ 0, for instance a nonzero coordinate of S modulo V. Since span(B') is contained in V, child membership requires

    λ(L) + t λ(S) + t² λ(R) = 0.

The middle coefficient makes this a nonzero polynomial of degree at most two. This argument allows arbitrary auxiliary coordinates in L and R and arbitrary last scalars chosen after t. A final scalar equality implies membership in the final line. Starting outside, acceptance therefore requires some first transition into the span. Conditioning on each history still outside gives at most 1−(1−2/N)ᵈ ≤ 2d/N for uniform interactive challenges. The error does not multiply as (2/N)ᵈ.

This opening bound is tight for p > 3. Maintain a discrepancy eU from an honest point. Add 2kU and kU to the honest L and R, with k = −e/3. The next discrepancy multiplied by t is k(t−1)(t−2)U. Repeat after a miss and continue honestly after a hit. Allowing L or R to be chosen after t would permit correction at every t.

## Composition with the public statements

Assume canonical, immutable statements. Use a trusted graph or release whose complete meaning is fixed when its pin first enters the transcript. For adaptive selection one can use a pre-established catalog of such pins. Require distinct indexed generators, exact lengths, the prescribed ordering and field encodings. A commitment with a coordinate outside its intended family immediately forces a false opening, by freshness. Otherwise its coefficients give one table before any weighting challenge.

**Catgrad.** Fix the ordered SSA graph and public input, weights and claimed output. Substitute the committed products at all multiplication outputs. This fixes both input tables of the products and the output. Either some product residual is nonzero or a false output disagrees with that forced execution. A nonzero multilinear residual table vanishes at the initial random point with probability at most m/N. A false running sum can first become correct at each subsequent challenge only at a root of a nonzero cubic, costing at most 3m/N. The cubic is nonzero because its values at zero and one sum to the running discrepancy.

If the terminal check passes without such a transition, at least one claimed tip or the output is wrong. In [opening](../../scripts/epoch27/catgrad_cut.py) the transpose makes the remaining error the product-tip error plus independent multiples of the left, right and output errors. All four errors are fixed before the three multipliers. The last multiplier with nonzero coefficient costs at most 1/N. If only the constant is wrong no cancellation is possible. The remaining bad opening has m folds. The sum is (m + 3m + 1 + 2m)/N.

**Argmax.** Require the [integer and rounding contract](argmax-proof.md), authenticated activations and candidate row, and a consistent enrollment of the same matrix, row pins, scales and column commitments. Use the exact padding and job order in [argmax_proof.py](../../scripts/epoch27/argmax_proof.py). Let n denote the row-index bit count. Before ρ, the bit table Z and the true padded slack table D are both fixed. The later group operation `derived` computes the commitment to the job-weighted D, by linearity of the column commitments. It gives the prover no new choice of table.

* If Z has a nonbinary digit, track the Booleanity residual only. The same m/N and 3m/N arguments force a false terminal claim u unless a field exception occurred.
* Otherwise a wrong winner implies at least one negative slack. The unsigned 32-bit reconstruction of Z cannot equal that slack modulo p. Track the nonzero difference table on jobs and rows only. Its evaluation at the first m−5 sumcheck coordinates vanishes with probability at most (m−5)/N. The messages are adaptive but both tables were fixed before those coordinates. No separate randomness for reconstruction is needed.

The two cases are selected before ρ, so the larger bound 4m/N covers both. With u and the slack claim v fixed, the bits opening tests the error in u plus γ times the error of v against the reconstruction. The slack opening tests v against the true evaluation. If the latter is false, select it. Otherwise a nonzero pair of bits errors can cancel for at most one γ. This selects a necessary false opening **before either folding sequence**. Its cost is at most 2 max(m,n)/N = 2m/N, even when arbitrary first-opening messages precede the selected slack opening. The total is again (6m+1)/N. Summing the costs of both discrepancy tests and both openings also gives a valid looser bound.

## Classical adaptive queries

Here is a sufficient oracle model for the sequential hashes. It makes explicit which queries must expose representations.

1. Use independent, consistently labeled group samples and a classical random function returning 512-bit transcript states. A well-typed query carrying C, L or R supplies its formal representation **before the first answer**, including queries on discarded branches. Require the same coefficients on reuse, and representations when previously unqueried messages first enter final verification. Auxiliary points must be independent oracle samples or have known expansions. Final-output-only algebraicity does not give this timing.
2. Give each valid prefix one meaning. In Catgrad the graph and public vector precede the commitment, weights, sumcheck, tips and three mixing draws. The unit label uses the state after `output`. In argmax the release, ordered jobs and bit commitment precede ρ. Both tips precede `combine`, which determines the bits unit label. The state after `bits/end` includes the first final scalar and determines the slack unit label. Each fold hashes its prior state and both points under the appropriate label. Each verifier reconstructs q and a from this history. Reserve a fresh formal axis when the unit label becomes determined, even if its group oracle is queried later.
3. Count first answers across all attempts. With T distinct state and group requests including verifier completion, charge a state collision or a predecessor-state guess at most T²/2⁵¹². This uses separate, unambiguous query types with at most one transcript predecessor per request, including unit labels. The j-th new state can hit an earlier state or a predecessor named at or before that draw. Summing (j−1)+j over all request positions suffices. On a prefix before any such failure, its history is determined when the next answer is sampled. Out-of-order queries that later become relevant require one of the charged guesses. A repeat of an existing prefix earns no new draw.
4. For a nonzero multilinear polynomial in several coins, charge the **first** restriction turning it identically zero in the remaining variables. Some nonzero coefficient is affine in the current coordinate, hence at most one answer does this. For a cubic sumcheck message charge the first false-to-true transition, and for the selected opening charge the first entry into the span. The case selections above use only the prefix available at that draw. A fresh scalar query therefore has at most three exceptional answers. Apply the bound before each draw, without conditioning on future success or on the final selected transcript.

Let Q bound the prover's distinct scalar-challenge queries, including abandoned prefixes. For one final proof with at most m sumcheck variables, verification can add fresh draws along one path. Charge their respective degrees, at most 6m+1 in total. Each reduction of a uniform 512-bit state modulo N followed by adding one has maximum point probability μ = ⌈2⁵¹²/N⌉ / 2⁵¹². A conservative bound in this model is

    Pr[incorrect public result accepted]
       ≤ (3Q + 6m + 1) μ + T² / 2⁵¹² + ε_relation + ε_statement.

Cap at one. For a single d-fold opening alone replace the first term by 2(Q+d)μ, counting just fold challenges. For multiple submitted proofs include each verification's fresh challenges. The state term concerns the ideal transcript. The statement term covers any additional pin collision, ambiguity or late binding excluded by the catalog assumption, including graph and row digests. An inconsistent enrollment or unverified upstream computation lies outside the claimed relation entirely.

## What transfers to a cyclic group?

In the actual prime-order group every nonidentity point spans the group. The proof used a **formal** span. To transfer the conclusion, the experiment needs online representations as above and a bound ε_relation on producing a nonzero formal vector that evaluates to the identity. Inconsistent representations of one encoded point or a successful final equality with different formal sides supply such a vector by subtraction.

For ideal independent group samples there is a direct discrete-log reduction for that last event. Given a generator H and Y = xH, privately sample each oracle point as aᵢH + bᵢY with independent uniform scalars, resampling identity if excluded. Conditional on the returned points the hidden bᵢ remain independent uniform. A nonzero relation with coefficients cᵢ gives x by division unless Σ cᵢbᵢ = 0, of probability 1/p. A known H term goes in the numerator and cannot form a nonzero relation by itself. This costs at most the simulator's discrete-log advantage divided by 1−1/p, assuming the simulator can expand every derived point and the adversary sees only the point outputs and independent transcript answers.

Discrete-log hardness alone does not supply the online coefficients. The algebraic experiment reads the table at commitment time. It gives no general knowledge extractor from a proof string. The [three-way fork experiment](../../scripts/epoch27/challenge_game.py) instead takes accepting response trees as input. Obtaining them and independent unit forks from an unrestricted hashed prover is a separate task. The ideal group oracle also hides the sampling coins. The [implementation](../../scripts/epoch27/hidden_linear.py) exposes deterministic SHA-512 inputs and maps digest bytes to Ristretto. The reduction above does not simulate a public digest preimage of a programmed group point. No concrete SHA security level, quantum guarantee, hiding or end-to-end inference theorem follows.

For context, [Bulletproofs §3](https://web.stanford.edu/~buenz/pubs/bulletproofs.pdf#page=12) presents a related recursive inner-product protocol with different fold conventions. [Lipmaa, Parisella and Siim, §1](https://eprint.iacr.org/2023/1504.pdf#page=4) discuss how oracle samples enter algebraic representations. The bounds here use the explicit experiment above.

## Reproduce

Run `python3 -B scripts/epoch27/public_opening_game.py` with Python 3.10+. Add `--group` for the libsodium regression.

Over F₇ the program fixes q = (3,4), z = (2,5) and a target one too large. It tries all 117,649 pairs of three-coordinate messages and checks membership in the actual folded line at every nonzero t. Exactly 103,831 pairs have zero accepting challenges, 13,230 have one and 588 have two. The three-round adaptive example succeeds on 152 of 216 paths, attaining 1−(1−2/6)³. The optional regression feeds the real bits and slack IPA verifier scripted challenges. Both honest checks pass at 1, 2 and 3. Adding 2U and U to the cross terms and subtracting 3 from the target passes at 1 and 2 and fails at 3. These are interactive controls.
