# probe-optcert: optimization and equilibria by certificate, not by simulated solver

Three outside-model ideas, one verdict each. Everything here is cleartext and measured on
synthetic instances. The scripts are in `scripts/probe_optcert/`; each states its kill criterion in
its docstring, written before it ran.

The pattern behind all three: an approximate fixed-point solver plus an exact check works only
when the certificate has **slack**, so that rounding the solver's output still passes. An
exact-vertex certificate (zero slack) needs the solver to land exactly. In fixed point, in few
iterations, it doesn't.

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
| 256 | 100 | 2560 | 0.00/0.00/0.45/0.45 | 0.00/0.00/0.00/0.00 | 0.95 |

The strongest variant is log-domain ε-scaling, with β annealed geometrically over the iteration
budget and potentials carried across stages:

| n | C | final β·C | 8 | 32 | 128 | 512 |
|---|---|---|---|---|---|---|
| 64 | 100 | 2560 | 0.00 | 0.20 | 0.85 | 1.00 |
| 64 | 1000 | 10240 | 0.00 | 0.05 | 0.55 | 1.00 |
| 64 | 10000 | 40960 | 0.00 | 0.00 | 0.75 | 0.95 |

Findings:

1. **Eight steps never produce a certificate.** It is 0/20 in every cell with n ≥ 64 and C ≥ 100,
   in every model. At 32 steps the best is 20%. A certificate is reliable only around 512
   log-domain iterations.
2. **The 61-bit (+,×) kernel underflows in the regime exactness needs.** Rounding to the exact
   dual needs β·C in the hundreds to thousands, but `exp(−βc)` falls below 2^-60 once
   β·c > 41.6. At β·C ≥ 640 a whole row of K vanishes in 65–100% of instances. The working
   fix (log-domain stabilization) costs n² secret `exp`/`log` per iteration in MPC, not "8 int16
   GEMVs".
3. **Primal rounding fails on degenerate instances even at convergence.** When costs have many ties
   (C small relative to n), the optimal face is not a vertex. The entropic plan converges to the
   face's max-entropy point, and row-argmax gives an optimal permutation in at most 25% of
   instances (n = 16, C = 10), 20% (n = 64, C = 100) and 0% (n = 256, C ≤ 100), at the best
   setting (log domain, 512 iterations). With few ties it reaches 75–90% (C = 1000, n ≤ 64), but
   only at 512 log-domain iterations. Tie-breaking is a solver step of its own.
4. **The dual repair is not free.** `v_j = min_i(c_ij − u_i)` is n² secret comparisons, one
   tropical mat-vec. That is the same order of work as an auction-algorithm round, and the auction
   algorithm gives exact integer duals directly.

**What would change it:** an instance class with a large integrality gap between the best and
second-best vertex (gap ≫ log n / β at β·C ≤ 40). Then the fixed kernel suffices and few
iterations might do. Random integer costs are not that class, and real dispatch costs are not
either.

**What survives:** "approximate solver + exact certificate" is sound, but only for a certificate
with slack. See (b) and (c).

## (b) Warm-started fixed-point PDHG with public topology, plus a lock: KILL PDHG, REDIRECT to warm-started dual simplex

Source: `ideas/wall-response-3.md` §II.1 (outside-model response #3). With public topology the
products `A x` and `Aᵀ y` cost nothing in 3PC and only the clamps cost comparisons. Warm-start from
the previous tick (15–30 steps instead of ~1,000), then lock feasibility and the duality gap. The
response's own falsifier: "16-bit fixed-point PDHG on a 50-bus DC-OPF with warm start across a
sharp step (eclipse entry); if it needs > 150 iterations, add a public preconditioner."

**Instance** (`pdhg_dcopf.py`): synthetic 50 buses, 78 lines (random spanning tree plus chords,
reactance 0.05–0.3 p.u.), 12 units (two zero-cost "solar"), load on 36 buses. Eight lines are
capped below their merit-order flow while both cases stay feasible. The step loses both solar
units and raises load 10%. Cost rises 66–115%, with 4–6 lines binding after the step. Seeds
0–3 and 5–7; seed 4's stepped case is infeasible and is skipped.

**What "solved" means**: the checks a lock can make with public linear algebra only.
(1) Generation is slack-balanced, then checked line by line against the **true** limits with the
public PTDF matrix. The solver runs against limits tightened by a margin so its approximate iterate
can land inside. (2) Every variable is boxed, so any dual iterate `y` (sign-projected) gives a valid
lower bound `L(y) = qᵀy + Σ_j min(l_j r_j, u_j r_j)` with `r = c − Aᵀy`. Its right-hand side is the
**true** problem's: a first version of the script used the tightened right-hand side, which is
not a bound on the true problem, and made a 10% margin look like it passed in 140 iterations.
(3) `(cᵀg − L(y)) / OPT ≤ 0.5%`.

**PDHG**: Chambolle–Pock with Ruiz scaling computed from public `A` alone, step 0.95/‖A‖, primal
weight swept over {1, 3, 10, 30, 100}, with and without KKT-decay restarts (cuPDLP's rule).
Fixed point uses public per-coordinate scales: box widths for `x`, a public price cap for `y`.
Each cell is the best iteration count over all weights and restart settings.

PTDF form (12 variables, 157 rows), 1% margin, iterations to a certified 0.5% gap
(`pdhg_margin_sweep.py`; `—` = not within 3000):

| seed | warm 16-bit | warm float | cold 16-bit | cold float |
|---|---|---|---|---|
| 0 | 640 | 449 | 1063 | 473 |
| 1 | — | 1152 | — | 1240 |
| 2 | — | 2681 | — | — |
| 3 | 320 | 305 | 961 | 306 |
| 5 | — | 1498 | — | 1258 |
| 6 | — | 1283 | 1454 | 916 |
| 7 | — | 818 | — | 771 |

- At 3%, 5% and 10% margins nothing certifies 0.5% on any seed. The only exception is one 16-bit
  run at 2319 iterations, which is quantization luck. The tightening costs more than the gap.
  The margin can't buy feasibility cheaply.
- The B-θ form (62 variables, the sparse public-Laplacian shape the idea pictures) takes ≥ 2048
  iterations, or doesn't finish within 5000 on most seeds (`pdhg_dcopf.py`). Those runs used the
  tightened bound, so their true counts are at least this.
- Warm start is no better than cold across a sharp step. The binding set changes almost
  completely: base and stepped optima each have 11 active constraints, and their symmetric
  difference is 10–14 on seeds 0–3.
- 16-bit iterates fail on 4/7 seeds: at 2^-15 of a public price cap, the dual bound's rounding
  error exceeds 0.5% of the cost.

The idea's threshold is 150. Vanilla PDHG with restarts misses it on every seed, by 2× to more
than 18×. PDLP's full heuristic set (adaptive steps, primal-weight updates, feasibility polishing)
usually gains 2–5×, which still misses on most seeds. I haven't run full PDLP. If someone wants to
reopen this, that's the run to do.

**The redirect** (`warm_simplex_pivots.py`): HiGHS dual simplex on the same PTDF LP, warm-started
from the base case's optimal basis with presolve off, takes **4–15 pivots (median 6)** across the
same step on 11 feasible seeds (cold: 5–14). It ends on an exact vertex, so the lock is an exact
basis certificate, not a 0.5% gap. In MPC a pivot is one ratio test (an argmin over ~157 secret
values, about 8 comparison layers deep) plus a rank-1 update of a 12×12 basis inverse. Padding
to a public pivot cap of 16 hides the count. That is roughly 16 × 8 comparison layers in sequence,
against ~1000 PDHG iterations of 157 parallel clamps each, so about 10× fewer sequential comparison
rounds. Most of the MPC cost is then the oblivious row/column selection.

**Needs before anything is built:**
1. *Exactness of the pivot arithmetic.* A basis inverse over ℚ grows in bit size. Either use a
   fraction-free (Bareiss) update in field61 with a measured bound on entry size at m = 12, or
   recompute `B⁻¹` once per tick from the public topology plus the secret basis choice. Unmeasured.
2. *The lock's statement.* `compileFarkasDescriptor_sound` concludes
   `¬ ∃ x : List Int, …`: no **integer** point. A gap or optimality lock on continuous dispatch
   needs the rational conclusion. The proof already derives `Σᵢ yᵢAᵢⱼ = 0` and `Σᵢ yᵢbᵢ < 0` as
   integer facts, so the ℚ corollary is a refactor that factors those out as a lemma.
3. *Private data in the descriptor.* The descriptor reads `A` **and** `b` as public columns.
   Dispatch has a public `A` but private demand, bounds and costs (`b`, `c`), so it needs a variant
   with committed `b` and an objective row. `vars ≤ 62` covers the 12-unit PTDF form, but not a
   B-θ form at 50 buses (62 variables plus the reference fix).
