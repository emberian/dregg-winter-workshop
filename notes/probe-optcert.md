# probe-optcert: optimization and equilibria by certificate, not by simulated solver

Three outside-model ideas, one verdict each. Everything here is cleartext and measured on
synthetic instances. The scripts are in `scripts/probe_optcert/`; each states its kill criterion in
its docstring, written before it ran.

The pattern behind all three: an approximate solver plus an exact check works when the
certificate has **slack**, so that rounding the solver's output still passes. In (b) the slack is
the 0.5% gap and the solver margin; in (c) it is the CCE margin δ. An exact-vertex certificate
(zero slack, as in (a)) needs the solver to land exactly. In fixed point, in few iterations, it
doesn't.

Two corrections came from the Grok and Devin reviews, and the note now reflects both. (b) was
first reported as a kill of PDHG. A fair margin, ergodic checks and PDLP on a de-noised matrix
reversed that to "needs PDLP in fixed point". Several numbers were also overstated; see the
commit history.

## (a) Entropic Sinkhorn, round to a vertex, lock with Farkas: KILL as stated

Source: `ideas/raw/gemini-2-0551-exact-simulation-fallacy.md` §4. The claim: "8 fast Sinkhorn /
Chambolle–Pock matrix-vector steps" on `int16`/`field61` get within rounding distance of the
optimum, which is then rounded to the exact vertex and locked by a Farkas duality-gap check.

**Falsifier** (`sinkhorn_exact.py`, `sinkhorn_eps_scaling.py`): n×n assignment, integer costs
uniform in [0, C], 20 instances per cell, Hungarian ground truth. A *hit* means the rounded
Sinkhorn potential `u` together with `v_j = min_i (c_ij − u_i)` is an exact optimal integer dual
(`Σu + Σv = OPT`). That is the certificate a lock would check. Kill criterion: no setting with at
most 32 iterations reaches a 90% hit rate at n ≥ 64, C ≥ 100.

Hit rates by iteration count (8/32/128/512). `log` is float64 log-domain, which has no precision
limit. `fixed61` keeps `K = exp(−βc)` as a 60-bit fixed-point kernel, the branch-free (+,×) form
the idea proposes, with float scalings (generous to the idea):

| n | C | β·C | log 8/32/128/512 | fixed61 8/32/128/512 | fixed61 underflow |
|---|---|---|---|---|---|
| 16 | 100 | 160 | 0.05/0.65/0.90/0.90 | 0.00/0.30/0.25/0.25 | 0.25 |
| 16 | 100 | 640 | 0.00/0.05/0.90/1.00 | 0.00/0.00/0.00/0.00 | 1.00 |
| 16 | 1000 | 640 | 0.00/0.15/0.70/1.00 | 0.00/0.00/0.00/0.00 | 1.00 |
| 64 | 100 | 160 | 0.00/0.15/0.10/0.10 | 0.00/0.15/0.10/0.10 | 0.00 |
| 64 | 100 | 640 | 0.00/0.20/0.75/0.75 | 0.00/0.00/0.00/0.00 | 0.65 |
| 64 | 100 | 2560 | 0.00/0.00/0.20/1.00 | 0.00/0.00/0.00/0.00 | 1.00 |
| 64 | 1000 | 640 | 0.00/0.00/0.15/0.25 | 0.00/0.00/0.00/0.00 | 0.80 |
| 64 | 1000 | 2560 | 0.00/0.00/0.00/0.85 | 0.00/0.00/0.00/0.00 | 1.00 |
| 256 | 100 | 640 | 0.00/0.10/0.10/0.10 | 0.00/0.10/0.10/0.10 | 0.00 |
| 256 | 100 | 2560 | 0.00/0.00/0.45/0.45 | 0.00/0.00/0.00/0.00 | 0.95 |

The strongest variant is log-domain ε-scaling, with β annealed geometrically over the iteration
budget and potentials carried across stages:

| n | C | final β·C | 8 | 32 | 128 | 512 |
|---|---|---|---|---|---|---|
| 64 | 100 | 2560 | 0.00 | 0.20 | 0.85 | 1.00 |
| 64 | 1000 | 10240 | 0.00 | 0.05 | 0.55 | 1.00 |
| 64 | 10000 | 40960 | 0.00 | 0.00 | 0.75 | 0.95 |

Findings:

1. **Eight steps produced no certificate in any instance tested.** It is 0/20 in every cell with
   n ≥ 64 and C ≥ 100, in every model and at every β. At 32 steps the best is 20%. A certificate
   is reliable only around 512 log-domain iterations. This holds for this instance family and
   this extraction (rounded potentials plus a column-min repair). A matching-based extraction
   was not tried, and it is itself a solver step.
2. **The 61-bit (+,×) kernel underflows in the regime exactness needs.** Rounding to the exact
   dual needs β·C in the hundreds to thousands, but `exp(−βc)` falls below 2^-60 once
   β·c > 41.6. Every fixed61 failure in the table is a row or column of K that is all zero at
   60 bits before the first iteration. Re-running the same instances, no scaling became
   non-finite in 512 iterations. At n ≤ 64 and β·C ≥ 640 that is 13–20 of 20 instances.
   Subtracting row and column minima first (a round of secret comparisons) removes empty rows but
   not the precision floor. The working fix, log-domain stabilization, costs n² secret
   `exp`/`log` per iteration in MPC, not "8 int16 GEMVs".
3. **Primal rounding fails on degenerate instances even at convergence.** When costs have many ties
   (C small relative to n), the optimal face is not a vertex. The entropic plan converges to the
   face's max-entropy point, and row-argmax gives an optimal permutation in at most 25% of
   instances (n = 16, C = 10), 20% (n = 64, C = 100) and 0% (n = 256, C ≤ 100), at the best
   setting (log domain, 512 iterations). With few ties it reaches 75–90% (C = 1000, n ≤ 64), but
   only at 512 log-domain iterations. Tie-breaking is a solver step of its own.
4. **The dual repair is not free.** `v_j = min_i(c_ij − u_i)` is n² secret comparisons, one
   tropical mat-vec. That is the same order of work as an auction-algorithm round, and the auction
   algorithm gives exact integer duals directly.

**What would change it:** an instance class with a large gap between the best and second-best
vertex (gap ≫ log n / β at β·C ≤ 40). Then the fixed kernel suffices and few iterations might do.
Random integer costs are not that class. Real dispatch cost data was not tested.

**What survives:** "approximate solver + exact certificate" is sound, but only for a certificate
with slack. See (b) and (c).

## (b) Warm-started fixed-point PDHG with public topology, plus a lock: NEEDS PDLP-grade PDHG in fixed point (vanilla PDHG misses; PDLP mostly meets the threshold in float)

Source: `ideas/wall-response-3.md` §II.1 (outside-model response #3). With public topology the
products `A x` and `Aᵀ y` cost nothing in 3PC and only the clamps cost comparisons. Warm-start from
the previous tick (15–30 steps instead of ~1,000), then lock feasibility and the duality gap. The
response's own falsifier: "16-bit fixed-point PDHG on a 50-bus DC-OPF with warm start across a
sharp step (eclipse entry); if it needs > 150 iterations, add a public preconditioner."

**Instance** (`pdhg_dcopf.py`): synthetic 50 buses, 78 lines (random spanning tree plus chords,
reactance 0.05–0.3 p.u.), 12 units (two zero-cost "solar"), load on 36 buses. Eight lines are
capped below their merit-order flow while both cases stay feasible. The step loses both solar
units and raises load 10%. On seeds 0–3, cost rises 66–115%, with 4–6 lines binding after the
step. Seeds 0–3 and 5–7; seed 4's stepped case is infeasible and is skipped. For the second sweep
point, the same generator builds 300 buses, 470 lines, 60 units and 216 loads (seeds 0–3).

**What "solved" means**: the checks a lock could make with public linear algebra, done here in
float64 with a 1e-12 box tolerance. They stand in for an exact check, which was not
reconstructed. (1) Generation is slack-balanced, then checked line by line against the **true**
limits with the public PTDF matrix. The solver runs against limits tightened by a margin so its
approximate iterate can land inside. (2) Every variable is boxed, so any dual iterate `y`
(sign-projected) gives a lower bound `L(y) = qᵀy + Σ_j min(l_j r_j, u_j r_j)` with `r = c − Aᵀy`.
Its right-hand side is the **true** problem's: a first version used the tightened right-hand
side, which is not a bound on the true problem, and made a 10% margin look like it passed in 140
iterations. In the B-θ form the angle box is `Σ F_l x_l` along a tree path from the reference
bus, which the line limits imply. A first version used ±π, which they don't. (3)
`(cᵀg − L(y)) / OPT ≤ 0.5%`.

**PDHG**: Chambolle–Pock with Ruiz scaling computed from public `A` alone, step 0.95/‖A‖, primal
weight swept over {1, 3, 10, 30, 100}, with and without KKT-decay restarts (cuPDLP's rule). Both
the last iterate and the running (ergodic) average are checked at every step. Fixed point uses
public per-coordinate scales: box widths for `x`, a public price cap for `y`. Each cell is the best
iteration count over all weights and restart settings.

The solver's margin decides what can certify. If the tightened LP's optimum is already more than
0.5% above the true one, only iterates that leave the tightened set can pass. A fixed 1% margin
did that on 4 of 7 seeds (Grok review), which was unfair to PDHG. Each cell below therefore takes
the **best margin per seed** from {0.1%, 0.2%, 0.3%, 0.5%, 1%}. This is an oracle choice in
PDHG's favour, since the right margin depends on private data. Weights {1, 3, 10, 30, 100} and
both restart settings are swept; a second sweep over weights {100, 300, 1000} found nothing
better. Iterations to a certified 0.5% gap (`pdhg_margin_sweep.py`; `—` = not within 3000 at any
margin):

| buses / units / lines | seed | warm 16-bit | warm float | cold 16-bit | cold float |
|---|---|---|---|---|---|
| 50 / 12 / 78 | 0 | 312 | 360 | 356 | 332 |
| | 1 | 1306 | 489 | 820 | 588 |
| | 2 | 824 | 580 | 599 | 488 |
| | 3 | 360 | 376 | 337 | 428 |
| | 5 | 540 | 601 | 831 | 666 |
| | 6 | 735 | 551 | 525 | 380 |
| | 7 | 413 | 463 | 713 | 544 |
| 300 / 60 / 470 † | 0 | 1751 | 494 | — | 1078 |
| | 1 | — | 787 | 2404 | 950 |
| | 2 | — | 880 | — | 1142 |
| | 3 | — | 529 | 2333 | 1032 |

† The 300-bus row predates the noise-row fix below. At 50 buses that fix left vanilla PDHG's
counts within the same range.

**Noise rows.** Lines whose flow no generator affects (2–8 per 50-bus seed) have PTDF·G rows
made only of float noise, around 1e-17. They are now zeroed and dropped from the LP, and
`certify` still checks every line. They hardly moved vanilla PDHG, but PDLP stopped with
`NUMERICAL_ERROR` on every seed but one until they were removed.

- With the margin chosen per seed, every 50-bus seed certifies in 16 bits. An earlier version of
  this note reported 16-bit failures at 50 buses; those came from the fixed margin. At 300 buses,
  warm-started 16-bit fails on 3/4 seeds even at the best margin. Which check fails (feasibility,
  dual bound, or clipping at the public scale) was not isolated.
- The best margins (warm float, 50 buses) are 0.2–1%. At those margins the tightened optimum sits
  0.08–0.41% above the true one.
- At 50 buses, warm start is no better than cold across this step. At 300 buses it roughly halves
  the float count.
- The B-θ form (62 variables) needed ≥ 2048 iterations, or did not finish within 5000 on most
  seeds. That run predates the review fixes (±π box, last iterate only), so it is not reported as
  a number.

The idea's threshold is 150. Vanilla PDHG with restarts, ergodic checking and an oracle-chosen
margin misses it on every seed at both sizes, by 2–4× (warm float, 50 buses).

**PDLP** (`pdlp_dcopf.py`): Google's PDLP from OR-tools (adaptive step sizes, primal-weight
updates, adaptive restarts, optional feasibility polishing; presolve off, one thread) runs on the
same cleaned LP. It stops on its own relative tolerance, swept loosest-first from 1e-2 to 1e-4,
and its output goes through the same lock. Margins are oracle-chosen per seed as above. Warm
start is the HiGHS base optimum. PDLP's own base solve stopped with `NUMERICAL_ERROR`, and the
duals were checked to reproduce the optimum. PDLP's iteration count at the loosest tolerance
whose output certifies is below. It evaluates termination every 64 iterations, so the counts are
upper bounds at that granularity. Without polishing, the counts include every PDHG step. With
polishing, whether the polishing sub-solves are counted was not checked. Its output at a hard
iteration cap is not its current iterate (it repeated across caps and violated variable bounds),
so capped runs were not used.

| buses / units / lines | seed | warm | cold | warm + polish | cold + polish |
|---|---|---|---|---|---|
| 50 / 12 / 78 | 0 | 64 | 64 | 64 | 64 |
|  | 1 | 192 | 192 | 192 | 192 |
|  | 2 | 320 | 128 | 256 | 192 |
|  | 3 | 128 | 128 | 100 | 128 |
|  | 5 | 192 | 192 | 192 | 192 |
|  | 6 | 192 | 128 | 192 | 100 |
|  | 7 | 128 | 128 | 128 | 192 |
| 300 / 60 / 470 | 0 | 192 | 192 | 100 | 204 |
|  | 1 | 128 | 128 | 140 | 100 |
|  | 2 | 128 | 192 | 100 | 100 |
|  | 3 | 128 | 128 | 100 | 100 |

At 50 buses, PDLP without polishing certifies in **64–320** iterations, and in ≤ 150 on 5/7 seeds
(the better of warm and cold). At 300 buses it is **128–192**, ≤ 150 on 3/4. This is float, with
an oracle margin. **So the idea is not dead.** A PDLP-grade solver roughly meets its own
threshold in float. Vanilla PDHG does not, and neither does vanilla PDHG in 16 bits.

**Needs (in order):**
1. *PDLP in fixed point.* 16-bit and field61 fixed-point PDLP are untested; only vanilla PDHG was
   run in fixed point. PDLP's adaptive step needs a norm ratio per step (a secret division or a
   comparison against public candidates). Its restart rule needs a normalized duality gap
   (norms, a square root). Both cost comparisons in MPC.
2. *A public margin rule.* The margin here is chosen per seed with knowledge of the private data.
   The MPC needs either a public margin (the 0.1–1% range all worked for some start) or a
   fallback that retries with a second public margin, visibly.
3. *Per-iteration cost.* Each iteration is two public mat-vecs (free) and about 2·(lines + units)
   clamps (comparisons). At ~150 iterations that is ~150 sequential comparison layers, plus
   PDLP's adaptive steps.
4. *The lock's statement and private data* (items 3–4 under "Needs before anything is built"
   below): the ℚ conclusion and committed `b`.

**The alternative** (`warm_simplex_pivots.py`): HiGHS dual simplex (floating point) on the PTDF LP
with the true limits (margin 0: an exact method needs no margin), with balance plus one
two-sided row per line (79 rows at 50 buses, 471 at 300), warm-started from
the base case's optimal basis with presolve off. Pivots across the same step:

| buses | seeds | warm pivots | cold pivots |
|---|---|---|---|
| 50 | 11 feasible of 0–11 | 4–15 (median 6) | 5–14 |
| 300 | 0–5 | 8–15 | 22–43 |

These are HiGHS's floating-point counts on its own row/slack basis. Not measured: the MPC
algorithm this alternative proposes. That algorithm would be a bounded-variable dual simplex whose
basis is the active set (about one row per unit), a ratio test as an oblivious argmin over the
rows, and a padded public pivot cap with a visible abort when it is exceeded. Fifteen pivots is
the most seen in 17 runs, which does not establish a cap of 16. Sequentially, 16 padded pivots
at about log₂(79) ≈ 7 comparison layers each make ~110 layers. PDLP's ~130–190 iterations take
at least one layer each. That is the same order, so the choice is not about round count. The
simplex route ends on an exact vertex instead of a 0.5% gap, and it pays an oblivious row and
column selection per pivot. This is an estimate, not a measurement.

**Needs before the simplex alternative is built** (items 3–4 apply to both routes):
1. *An exact certificate from the final basis.* Reconstruct the vertex and its duals over ℚ (or
   dyadic) from the basis HiGHS ends on, and check primal feasibility, dual sign and
   complementarity exactly. Not done here.
2. *Exactness of the pivot arithmetic.* A basis inverse over ℚ grows in bit size. Either use a
   fraction-free (Bareiss) update in field61 with a measured bound on entry size, or recompute
   `B⁻¹` once per tick. Unmeasured.
3. *The lock's statement.* `compileFarkasDescriptor_sound` concludes
   `¬ ∃ x : List Int, …`: no **integer** point. A gap or optimality lock on continuous dispatch
   needs the rational conclusion. The proof already derives `Σᵢ yᵢAᵢⱼ = 0` and `Σᵢ yᵢbᵢ < 0` as
   integer facts, so the ℚ corollary is a refactor that factors those out as a lemma.
4. *Private data in the descriptor.* The descriptor reads `A` **and** `b` as public columns.
   Dispatch has a public `A` but private demand, bounds and costs (`b`, `c`), so it needs a variant
   with committed `b` and an objective row. `vars ≤ 62` covers the 12-unit and 60-unit PTDF forms.

## (c) Dark coarse correlated equilibrium mediator: PROMOTE, narrowed

Source: `ideas/raw/gemini-7-0702-fresh-ideas.md` §3. CCE is linear in the joint distribution μ.
The idea is to compute a welfare-maximizing μ in 3PC from secret-shared utility tables, lock
incentive compatibility with `farkas_circuit.rs`, sample one joint action, and tell each party only
its own `a_i`. Its falsifier: a 10-satellite, 20-action game, solved and certified in < 15 ms.

**As written, it can't be built.** μ over all joint actions of 10 agents with 20 actions each has
20^10 ≈ 1.0 × 10^13 entries. Two restrictions make it tractable, and both are needed:
- *Succinct game.* Conjunction costs are pairwise, so the game is polymatrix:
  `u_i(a) = pref_i[a_i] − Σ_{j≠i} P_ij[a_i, a_j]`. The 200 CCE rows (each `i`, each deviation
  `a'`) are then cheap to evaluate at any pure profile.
- *Pool support.* μ lives on a pool S of pure profiles, here sampled from Hedge no-regret dynamics.
  The certified statement is "μ is an exact CCE". Welfare-optimality holds **only relative to the
  pool**: certifying it over all 10^13 profiles needs a pricing oracle, which is a MAP problem on a
  dense pairwise model.

**Falsifier** (`cce_polymatrix.py`, `cce_margin_welfare.py`, `cce_pdhg.py`): 10 agents, 20 slots,
`pref` uniform in [0, 50), same-slot penalty 100w and adjacent-slot penalty 20w, with pair weight
w ∈ {0..3} (w = 0: the pair never interacts). Two kinds, seeds 0–4 (the margin study
`cce_margin_welfare.py` ran seeds 0–3):
- *potential*: symmetric penalties, `P_ji = P_ijᵀ`. This is what a pure conjunction-avoidance game
  is, and it is an exact potential game.
- *general*: each side's penalty drawn independently, and 30% of interacting pairs have one side's sign flipped (one
  side gains from co-location, a pursuit or jamming pair). Not a potential game.

The LP is solved with HiGHS, re-solved on its basis over ℚ (python-flint), and checked exactly in
integers. Kill criterion: no exact CCE with |S| ≤ 4096 within 60 s, or certificate integers above
2^60.

Results:

1. **Symmetric conjunction games don't need correlation.** Best response converged to a pure Nash
   equilibrium from 20/20 random starts on every potential seed. With those equilibria in the pool,
   the welfare-maximizing CCE *is* the best pure NE (support 1, denominator 1). A pool of Hedge
   samples alone did worse, at 348–434 against 445–470. In this case the mediator is a private
   pure-NE selector: no sampling, and the certificate is 200 integer inequalities with 10-bit
   coefficients.
2. **General games: exact CCE always found.** Best response found no pure NE on 4/5 general seeds.
   An exact CCE over a pool of 64 Hedge samples was found on 5/5 seeds. The LP took 6–35 ms and
   the exact ℚ re-solve 0.3–5 ms, with support 15–24.
3. **The welfare-maximizing vertex doesn't fit a field element.** On general games its common
   denominator is 87–130 bits and its integer slacks 96–137 bits. That is far past one field61
   element, and past `farkas_circuit`'s 24-bit range window.
4. **A slack margin fixes the size, at small cost.** Maximize welfare subject to every CCE slack
   ≥ δ, then round μ to the smallest dyadic denominator 2^k whose integer check passes exactly.
   With δ = 0.5: k = 12–14 and slacks ≤ 23 bits on general seeds 0–3 at every pool size, which fits the
   existing 24-bit window. Welfare drops 1.3–8% at T = 64 and ≤ 0.7% at T ≥ 512 (for example,
   447.65 → 446.20).
5. **Pool size, not the certificate, sets welfare.** General-game welfare over the pool rises from
   189–276 at T = 64 to 481–624 at T = 4096, still rising. The pool generator is the open quality
   question.
6. **The margin lets an approximate solver work.** Plain float PDHG on the max-min-slack LP
   (`max t s.t. Dμ ≥ t, Σμ = 1, μ ≥ 0`; Ruiz scaling, KKT restarts, no pivoting) produced a μ whose
   dyadic rounding (k ≤ 16) passes the exact check in **16–288 iterations** (32–128 at primal weight
   1), on 7/8 seed and pool cases. The failure (seed 3, T = 64) has the thinnest optimal margin,
   t* = 1.32, and did not pass within 20,000 iterations. This is the inverse of (a): there the
   certificate had zero slack, and no few-step solver produced it.

**What the lock is.** It is not Farkas. A CCE certificate is primal: integers `μ_s ≥ 0`,
`Σ μ_s = 2^k`, and `(D μ)_{i,a'} ≥ 0` for 200 rows, which means inner products over the support
plus range checks of ≤ 24 bits. Farkas enters only if welfare-optimality over the pool must be
certified as well (a dual on the pool LP), and then needs the ℚ conclusion and committed-`b` variant
from (b). `D` is computed from private `P` tables, so unlike (b), `Dμ` is a secret-by-secret
product.

**Cost: not measured, and probably not < 15 ms.** Counting from the dimensions at T = 512: Hedge
needs T·n·(n−1)·m² ≈ 1.8 × 10^7 secret products plus T·n·m secret exponentials. Building D needs
T·n·m·(n−1) ≈ 9 × 10^5 secret table lookups. PDHG at ~128 iterations is 128 · 200 · T ≈
1.3 × 10^7 products. That is seconds of 3PC on a LAN, not 15 ms. Measure it in dark-coord's 3PC
before believing either number.

**Semantics caveats the source omits.** (i) CCE obedience is ex ante: a party commits to follow the
recommendation before seeing it. The mediator protocol needs that commitment step, or it should use
correlated equilibrium, whose 3,800 rows (n·m·(m−1)) go through the same pipeline. (ii) `a_i`
itself carries information about the others' utilities. That is inherent to any correlated
recommendation.

**Build plan (small; dsig-certs is mine):**
1. A Lean Bool checker `checkPolymatrixCce` that evaluates the 200 rows from the polymatrix tables
   at the support profiles. Its soundness theorem, with the conclusion stated against the
   joint-utility function `u_i : (Fin n → Fin m) → ℤ` and not against the checker's own sums: for
   every `i` and `a'`, `Σ_s μ_s u_i(s) ≥ Σ_s μ_s u_i(a', s_{−i})`.
2. The Rust pipeline in `crates/dsig-certs`: pool, δ-margin LP, dyadic rounding, exact check.
   Negative tests named for what they reject: a μ that drops one profile's weight, a μ with one
   unit moved onto a profile where some deviation pays, and a pool profile whose deviation table is
   computed against the wrong opponent.
3. Only then the dark-coord 3PC: Hedge pool, D, PDHG, rounding, the check, private sampling, and
   delivery of `a_i`. That one is dark-coord's to own.
