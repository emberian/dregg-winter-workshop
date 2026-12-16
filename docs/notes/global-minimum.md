# How much would a different decision cost?

16 December 2026. With the program and input fixed, treat the entire sequence of proposed states as the optimization variables. There are two useful questions. Do we know the global optimum value before evaluating the program? Can we lower-bound the cost of crossing a decision boundary without computing the reference answer?

A generic sum of squared gate residuals has a known minimum of zero. Evaluating it can entail redoing every gate, and a small residual can have an enormous downstream effect. Here are two settings with stronger properties.

## 1. A linear relaxation with a known minimum

Fix an orthogonal mixer at each layer, followed by absolute values or pairwise descending [GroupSort](https://proceedings.mlr.press/v97/anil19a.html). The true trace starts at x₀. Allow a candidate y starting at the same point to choose any outputs satisfying these linear constraints after each mix.

* Absolute value on a scalar z permits any h ≥ z and h ≥ −z.
* Sorting a pair (a,b) permits any (h,l) with h+l = a+b, h ≥ a and h ≥ b.

Minimize **only the final squared norm** over this real polyhedron. The optimum value is ‖x₀‖². For a comparator the increase is

    h² + l² − a² − b² = 2(h−a)(h−b) ≥ 0.

For absolute value the increase is (h−z)(h+z) ≥ 0. Equality forces the intended local result in both cases. Orthogonal mixing preserves the sum. The true forward pass is the unique minimizing trace. Every local minimum is global in this real relaxation. Integer grids, varying the weights, and a union over autoregressive branches require separate arguments.

The feasible terminal set is convex. Since x_L is its point nearest the origin, differentiating squared norm along the segment from x_L to y_L gives ⟨x_L,y_L−x_L⟩ ≥ 0. Hence

    ‖y_L − x_L‖² ≤ ‖y_L‖² − ‖x₀‖² = D.

This also follows layer by layer from the overlap inequality below. There is no factor of depth. If the largest proposed coordinate leads by m, then **m² > 2D** certifies a unique reference winner, since the separating hyperplane has distance m/√2. A whole autoregressive answer can use induction up to the first possible incorrect token provided the initial state, carried state, branches and observations are linked. Correct winners alone do not give exact continuation state.

An alternative certificate follows directly from the optimization formulation. For each rival, add the linear condition that it ties or beats the claimed winner. A dual lower bound on that constrained minimum strictly above ‖x₀‖² rules the rival out. Infeasibility also suffices. This could exploit directions the scalar ball ignores. Its proof cost remains open.

## 2. A general convex objective for fixed Lipschitz layers

Let sᵢ > 0 bound the **squared** Lipschitz constant of Fᵢ. For candidate input x and output y define

    dᵢ(x,y) = sup over a of [ ‖y−Fᵢ(a)‖² − sᵢ ‖x−a‖² ].

This is the least local budget covering every comparison input. Taking a = x bounds the squared one-step error from above by dᵢ. The Lipschitz condition gives zero at y = Fᵢ(x). With suffix weights wᵢ = ∏_{j>i} sⱼ and a fixed starting point, define

    J(y₁,…,y_L) = Σᵢ wᵢ dᵢ(yᵢ₋₁,yᵢ).

Plug in the exact predecessor as the comparison input at each step. Intermediate squared errors cancel, so ‖y_L−x_L‖² ≤ J. Positivity of the weights gives J = 0 exactly on the true trace. Large gains can still amplify errors.

**J is convex in the proposed trajectory**, including for nonlinear Fᵢ. Expand each dᵢ into ‖y‖² − sᵢ‖x‖² plus the supremum of

    2sᵢ⟨x,a⟩ − 2⟨y,Fᵢ(a)⟩ + ‖Fᵢ(a)‖² − sᵢ ‖a‖².

These are affine in (x,y) for fixed a. All intermediate quadratics cancel in J. The remaining terms are a convex terminal quadratic, a fixed input term and convex suprema. This is an extended-real objective. For the identity map at s = 1 the supremum is infinite off the correct graph. Convexity gives no general efficient oracle.

The cancellation is essential. A review raised the scalar example F(a) = |a| at s = 2. Its local defect d(−1,1) = d(1,1) = 0 while d(0,1) = 1. This rules out joint convexity of the isolated charge. In a chain, the preceding weighted term contributes +2x², so the relevant function is 2x²+d(x,y), a convex function with values 2, 1, 2 at those endpoints and midpoint in increasing x order. Fixing the initial input matters.

For a comparator, h+l = a+b and h ≥ a,b imply ⟨(h,l), sort(r)⟩ ≥ ⟨(a,b),r⟩ for every r. Expanding squared distances gives the local budget ‖(h,l)‖²−‖(a,b)‖². Choosing r = 0 shows it is tight. For s = 1 the general construction is related to [Fitzpatrick losses](https://arxiv.org/abs/2405.14574). Put p = (x+y)/2 and u = (x−y)/2 and define pₐ,uₐ similarly for (a,F(a)). The expression inside the supremum equals 4⟨p−pₐ,uₐ−u⟩. For related lifted neural objectives see [Gu, Askari and El Ghaoui](https://proceedings.mlr.press/v108/gu20a.html).

### Lossy gates

For a proximal layer y* = prox_ψ(z*) with ψ proper closed convex, put v* = z*−y*. For the candidate require y+v = z. A usable local budget is twice the [Fenchel–Young gap](https://arxiv.org/abs/1901.02324),

    d = 2(ψ(y) + ψ*(v) − ⟨y,v⟩).

Here ψ* denotes the convex conjugate. Apply the two supporting-plane inequalities at (y*,v*) and expand z−z* to get

    ‖y−y*‖² + ‖v−v*‖² ≤ ‖z−z*‖² + d.

Thus discarded information can participate in evidence. For ReLU require y ≥ 0, y ≥ z and charge 2⟨y,y−z⟩. For [clipping](ClippedSignal.lean) to [0,c] with v = u−l and nonnegative u,l, the existing charge equals twice the gap plus 2c min(u,l). Simultaneous upper and lower spill adds cost.

For z = Wx+b, expand d as ‖y‖²+‖v‖²−‖z‖²+2ψ(y)+2ψ*(v). The weighted sum is again convex under the affine wiring since s‖x‖²−‖Wx+b‖² has positive semidefinite curvature whenever s ≥ ‖W‖². These local tests still cost work. A terminal energy check alone would lose the dissipated part.

### Two useful distinctions

For pairwise GroupSort, use the **reflection** of projection onto the cone of descending pairs. Projection averages an out-of-order pair. Reflection through that average swaps it. For a reflected proximal gate with input z and proposed output y, put p = (z+y)/2 and u = (z−y)/2. Against any exact pair p*,u* one obtains

    ‖y−y*‖² − ‖z−z*‖² = −4⟨p−p*,u−u*⟩ ≤ 4(ψ(p)+ψ*(u)−⟨p,u⟩).

This is a usable upper bound on the supremum discrepancy. Equality with the least bound is a separate question. For an orthogonal mixer with bias b, the telescoping calculation simply charges the gate relative to ‖Wx+b‖². The final budget therefore subtracts Σ(2⟨Wx,b⟩+‖b‖²) over candidate inputs x in addition to subtracting the initial squared norm.

For [monotone equilibrium networks](https://arxiv.org/abs/2006.08591), the exact operator matters. Suppose A+∂ψ is μ-strongly monotone and has a zero x*. Given y, set z = prox_ψ(y−A(y)). Then v = y−A(y)−z belongs to ∂ψ(z). Strong monotonicity and Cauchy give ‖z−x*‖ ≤ ‖A(z)+v‖/μ. This verifies a solution to tolerance independently of the route taken by a solver. Substituting ‖y−z‖/μ as a bound on ‖y−x*‖ fails already for A(y) = 2y, ψ the indicator of [0,∞), y = 1 and μ = 2. Here z = x* = 0. Strong monotonicity of the residual map itself would justify that substitution. A nonsymmetric linear operator with a nonzero skew component also need not be a scalar energy gradient.

## 3. A precision experiment

[Exact integer experiment](../../scripts/epoch27/sort_energy.py) · [output](sort-energy.json). The same 128 random inputs traverse the same 64 layers at each precision. Each layer uses a signed permutation, a normalized four-point Walsh transform and pairwise sorting, width 128. The reference carries exact dyadic numerators. The candidate rounds the larger value up and the smaller down. Positive homogeneity lets us change grid precision while keeping the real problem fixed.

| Fractional bits | Matching winners | Depth times energy | Energy alone | Rounding accounted separately |
|---:|---:|---:|---:|---:|
| 0 | 127 | 0 | 0 | 0 |
| 1 | 126 | 0 | 0 | 0 |
| 2 | 128 | 0 | 0 | 6 |
| 3 | 128 | 0 | 0 | 36 |
| 4 | 128 | 0 | 0 | 78 |
| 5 | 128 | 0 | 0 | 103 |
| 6 | 128 | 0 | 0 | 113 |
| 8 | 128 | 0 | 16 | 124 |

Why does the depth-free bound abstain so often? Moving a sorted pair outward by η per coordinate costs 2η² + 2η|a−b| in energy, even though the local squared distance is just 2η².

For the last column let a,b be the **doubled** mixer outputs in candidate ticks. They have common parity t ∈ {0,1}. Require 2(h+l) = a+b and 2h−t ≥ a,b. The pre-round pair is (2h−t,2l+t). Its energy increase relative to (a,b) is nonnegative. Consequently

    4D − Σ_pairs [4t(h−l) − 2t²] = Σ_pairs 2(2h−t−a)(2h−t−b) ≥ 0.

Demand equality. Every pre-round pair then sorts its actual candidate inputs correctly. The only discrepancy left is a forced outward half-step at each odd pair. With M odd pairs across L nonexpansive layers, the triangle inequality and Cauchy give ‖y_L−x_L‖² ≤ LM/2 in tick units. Test m² > LM. The extra parity checks and products are genuine costs. The script also checks an overextended pair that preserves sums and inequalities but leaves positive excess.

## 4. A literal KL version for probability flows

Let a reference distribution p move through fixed row-stochastic kernels K. The candidate sends nonnegative flow fᵢⱼ with row sums qᵢ and next distribution q′ equal to its column sums. The start agrees. Charge the local budget

    C = Σᵢⱼ fᵢⱼ log(fᵢⱼ / (qᵢ Kᵢⱼ)).

Zero-mass terms cost zero. Positive mass on a forbidden edge costs infinity. This is jointly convex in the flows and source mass. For p′ = pK, the joint laws on edges are f and diag(p)K. The [chain rule and data processing for relative entropy](https://www.comp.nus.edu.sg/~scarlett/CS3236_notes/01-Measures.pdf) give

    KL(q′ ‖ p′) ≤ KL(f ‖ diag(p)K) = KL(q ‖ p) + C.

Thus the sum of charges has a known global minimum of zero attained by the reference flows. It bounds the terminal KL in the **candidate to reference** direction. An equivalent addition rule for autoregressive distributions takes an expectation over candidate histories. A single sampled path generally cannot certify that expectation.

Let a > b be the largest two proposed terminal probabilities. The least KL(q ‖ r) to any distribution r where a rival ties or wins is

    T(a,b) = a log(2a/(a+b)) + b log(2b/(a+b)).

For a given rival, maximize Σ qᵢ log rᵢ subject to the reversed order. The two constrained coordinates pool to their average and the others remain unchanged, by the simplex multiplier equations or the log-sum inequality. The derivative with respect to b is log(2b/(a+b)) ≤ 0, so the runner-up is cheapest. Use continuity at zero. **Σ C < T(a,b)** proves the winner. Equality can fail when ties favor another index.

[Exact ratio experiment](../../scripts/epoch27/kl_flow.py) uses integer flow of N units and compares exp(N times each bound) as ratios of integers. This avoids transcendental evaluation at the cost of potentially huge integers. It checks 3,542 differing-winner pairs of three-state distributions with denominator 12 and finite KL. It then rounds each row of eight successive four-state kernels by largest remainder on 128 fixed fixtures. With N = 16, 64, 256 and 1024, respectively, 107, 124, 127 and 128 winners agreed and 0, 4, 66 and 117 were certified. The reference uses exact probability propagation and is only needed as an oracle.

For a softmax readout with logits z, negative entropy Ω on the simplex gives Ω(q)+Ω*(z)−⟨q,z⟩ = KL(q ‖ softmax(z)). A signed Walsh network itself is Euclidean. Reinterpreting its squared coordinates as probabilities does not turn its signed mixing into a fixed Markov kernel.

## Scope and reproduction

[GlobalMinimum.lean](GlobalMinimum.lean) proves integer local exactness, existence and uniqueness at zero, composition for positive integer gains, boundary telescoping, comparator overlap and the rounding identity. The real convex analysis, decision tests, KL argument and rounded trajectory error bound above are paper derivations. The two scripts are synthetic arithmetic controls. No trained quality, protocol performance, privacy or malicious soundness is inferred. Model, input, feedback, wiring, ranges, parity, comparisons and all claimed charges would need binding. An untrusted terminal scalar alone establishes nothing.

    lean +v4.37.0-rc2 -j2 docs/notes/GlobalMinimum.lean
    python3 -B scripts/epoch27/sort_energy.py
    python3 -B scripts/epoch27/kl_flow.py

## Follow-up. Can a different flow certify the same decision?

The [new arithmetic control](../../scripts/epoch27/kl_coupling.py) holds all the rounded state distributions from §4 fixed. The original per-source integer rounding produced a valid coupling between consecutive states. The certificate can use **any** coupling with the same marginals if all we need is the terminal comparison. This substitution changes the conditional path law and would be invalid for a promise about who paid whom, or for verification of those particular rounding operations.

Let q and b be successive proposed distributions, K a strictly positive row-stochastic matrix, and v any nonnegative, nonzero column of length d. Use elementwise vector operations. Compute

    z = K v
    e = b − v ⊙ Kᵀ(q / z)
    Tᵢⱼ = Kᵢⱼ vⱼ / zᵢ + eⱼ.

The entries of e sum to zero. Hence each row of T sums to one and qᵀT = bᵀ exactly. Require eⱼ maxᵢ zᵢ + vⱼ minᵢ Kᵢⱼ ≥ 0 for each j. This sufficient test can abstain. When it passes, fᵢⱼ = qᵢ Tᵢⱼ is an admissible coupling. The uncorrected multiplicative tilt alone would generally have the wrong second marginal.

By log u ≤ u−1 and expansion, the local KL charge is at most the following χ² cost, with Hᵢⱼ = 1/Kᵢⱼ (entrywise).

    ⟨q / z², K(v²)⟩ − 1 + 2⟨v,e⟩ Σᵢ qᵢ/zᵢ + ⟨e², Hᵀ q⟩.

This uses a constant number of vectors and fixed matrix applications. The dense K, reciprocal table, column minima, arithmetic widths and their authentication still matter. The script proposes v proportional to b / (Kᵀq), rescaled and rounded to integers in 0…4095. No optimality condition on v is needed.

For top probabilities a,b use the lower bound (a−b)²/[2(a+b)] + (a−b)⁴/[12(a+b)³]. This retains the first two positive terms in the tie cost expansion in (a−b)/(a+b), with the endpoint obtained by continuity. Compare the sum of the upper charges to this lower threshold strictly.

| Mass units | Correct IDs | Original KL certificate | Positivity passed all steps | Implicit coupling | Rounded charge sum |
|---:|---:|---:|---:|---:|---:|
| 16 | 107 | 0 | 120 | 0 | 0 |
| 64 | 124 | 4 | 128 | 38 | 38 |
| 256 | 127 | 66 | 128 | 96 | 96 |
| 1,024 | 128 | 117 | 128 | 124 | 124 |

The 128 fixtures have four states and eight transitions each. The control independently expands every accepted step, checks both marginals and compares the exact χ² charge. No original success was lost on these fixtures. Eight instances at 16 units abstained at the positivity check. Rounding each charge up and the threshold down to multiples of 2⁻³² preserved all decisions. Exact reduced denominators reached 863 bits across a trajectory and 179 bits within a single step. The rounded experiment still computed exact charges before rounding. A bounded finite-field implementation remains open.

    python3 -B scripts/epoch27/kl_coupling.py
