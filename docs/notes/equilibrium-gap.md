# One matrix application can certify an approximate equilibrium decision

16 December 2026 · [Exact experiment](../../scripts/epoch27/equilibrium_gap.py) · [Residual caveat](global-minimum.md#two-useful-distinctions)

The contract is the winning coordinate of the unique solution to

    0 ∈ A(x*) + ∂ψ(x*).

Assume ψ proper closed convex, A μ-strongly monotone with μ > 0, and a solution exists. The solver can run independently at any precision. The checker needs a proposed state y in the domain of ψ. It can abstain. This contract says nothing about the last iterate of a specified solver.

## A gap centered at the scaled proximal step

Compute A(y) once. Define

    g(t) = ψ(t) + ⟨A(y),t−y⟩ + μ‖t−y‖²
    z    = argmin g = prox_{ψ/(2μ)}(y − A(y)/(2μ))
    G    = ψ(y) − g(z).

The supporting plane with slope −A(x*) at x* and strong monotonicity of A give g(x*) ≤ ψ(y). Also g(y) = ψ(y). Since g is 2μ-strongly convex with minimum at z,

    μ max(‖x*−z‖², ‖y−z‖²) ≤ G.

Thus if the top two coordinates of z differ by m with **μm² > 2G**, both x* and y have z's unique winner. Each tie plane is at least m/√2 away. For a linear readout, test each positive logit margin squared times μ against G times the squared norm of the corresponding row difference.

G vanishes exactly at equilibrium. When A(y) = My−b with symmetric part of M at least μI, G is convex in y. Indeed G is the supremum over t of ψ(y)−g(t). For fixed t the quadratic part outside ψ(y) is yᵀ(M−μI)y. This constructs a convex merit function even with skew coupling. Its gradient need not equal A.

For ReLU let ψ be the indicator of the nonnegative orthant and let M = μI + S with S skew. Require y ≥ 0. All arithmetic below works in common integer ticks.

    h = [2μy − A(y)]₊ = 2μz
    D = ‖h‖² − 4μ⟨b,y⟩ = 4μG
    accept if (largest h − second largest h)² > 2D.

In fact it suffices to show **h ≥ 0 and h ≥ 2μy−A(y)**. With either choice the affine inequalities imply

    ⟨h,x*⟩ ≥ μ‖x*‖² + ⟨b,y⟩
    ⟨h,y⟩  ≥ μ‖y‖²  + ⟨b,y⟩.

For the first, use 2μI−M = Mᵀ and complementarity, Mx* ≥ b with ⟨b,x*⟩ = μ‖x*‖². Expand the squares to get the same two distances bounded by D after scaling by 2μ. The equality D = 4μG uses the minimal h. With an additional positive semidefinite term P in M, add 4μ yᵀPy to D. Obtain that scalar from ⟨My,y⟩−μ‖y‖² without another matrix application.

## What if the only statistic is the original fixed-point residual?

Take any γ > 0. Write u = prox_{γψ}(y−γA(y)) and e = y−u. For affine A the inclusion residual at u is

    R = A(u) + e/γ − A(y) = (I−γM)e/γ.

Strong monotonicity gives μ‖u−x*‖² ≤ ⟨R,u−x*⟩. Complete the square to put x* in the ball centered at u−R/(2μ) with radius ‖R‖/(2μ). The triangle inequality from y gives

    ‖y−x*‖ ≤ (‖I+γM‖ + ‖I−γM‖) ‖e‖ / (2γμ).

The matrix norms can be upper-bounded at model registration. The checker then needs only e. The incorrect coefficient 1/μ can accept a **wrong winner**, even on the block below at γ = 1.

    b  = (19,−64,−64,−64,−64,−64,−64,60)
    y  = (23,4,4,0,4,0,0,12)
    x* = (98,0,0,0,0,0,0,101) / 5

Here ‖e‖² = 58 and y leads by 11. The incorrect test accepts since 121 > 2·58/4, yet the last coordinate wins. All four checks below abstain.

## Measured coverage

Run `python3 -B scripts/epoch27/equilibrium_gap.py`. The width-eight block has μ = 2 and the fixed signed skew matrix S in the script, with SᵀS = 7I. Its ReLU fixed point solves x* = [x*−A(x*)]₊. The unprojected unit-step map has norm √8. The projected step of size 1/8 is contractive before rounding, with squared factor at most 43/64. The solver starts at zero and rounds each projected step to nearest, half up.

For 512 fixed integer inputs, a separate oracle enumerates active sets and checks exact rational complementarity. One input has a tie. Matches count lowest-index tie breaking. All certificates demand unique winners. Each test shares the same A(y).

* **Fixed** applies the literal unit-step residual bound above. The coefficient is 1 + 1/√2.
* **Inclusion** uses rᵢ = Aᵢ(y) for yᵢ > 0 and min(Aᵢ(y),0) otherwise, the minimum-norm inclusion residual at y. Test the ball centered at y with radius ‖r‖/μ.
* **Shifted** completes the square with that same residual. Test the ball centered at 2μy−r with radius ‖r‖ for 2μx*.
* **Gap** uses h and D. Every acceptance in this column had D > 0 and y ≠ x*.

| Fractional bits | Steps | y matches | Fixed | Inclusion | Shifted | Gap |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 32 | 476 | 47 | 273 | 386 | 386 |
| 2 | 4 | 404 | 1 | 31 | 212 | 215 |
| 2 | 8 | 486 | 57 | 290 | 382 | 382 |
| 2 | 16 | 507 | 259 | 435 | 480 | 480 |
| 2 | 32 | 507 | 263 | 436 | 480 | 480 |
| 2 | 64 | 507 | 263 | 436 | 480 | 480 |
| 4 | 32 | 511 | 451 | 498 | 505 | 505 |
| 8 | 32 | 512 | 510 | 511 | 511 | 511 |

The relaxed checker also rejected all 10,240 attempts to inflate another coordinate one tick above the lead. Most of the gain came from retaining the residual direction. At two fractional bits, doubling 32 steps to 64 helped none of the tests. Increasing precision helped all four.

A direct 32-step trace checks 32 matrix applications and 256 scalar projected rounding operations. For the relaxed gap, a public claimed winner and positive proposed lower margin require one matrix application, 24 coordinate inequalities for y and h, seven comparisons against rivals, a positive margin check and one strict quadratic comparison. The quadratic uses eight h squares, one margin square and eight bᵢyᵢ terms, linear when b is public. The verifier must bind the matrix, input, state, arithmetic ranges and readout. These are relation counts. They omit cryptographic costs, including the cost of range checks. The solver still runs. This synthetic control measures neither trained accuracy nor FP8 behavior.
