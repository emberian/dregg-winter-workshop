# Optimization-certificate backends

## Assignment (Sinkhorn + polish)

Code: `crates/dsig-dark-coord/src/optcert/assignment.rs` (the LP, generator, exact
shortest-augmenting-path solver, negative tests), `optcert/sinkhorn.rs` (log-domain ε-scaled
Sinkhorn in `f64` and fixed point, `certify`), measurement
`crates/dsig-dark-coord/examples/optcert_assignment.rs`. Commits 58de683, c316ed4, 543f7b0.

**What is certified.** `certify(&Assignment, &Params) -> Result<Certified, CertifyError>` returns
an `LpCertificate` on `Assignment::to_lp()` (x = a permutation matrix, y = −(u, v)) only after
`LpCertificate::check` passes with `GapBound::Absolute(0)`. Sinkhorn only chooses the starting
potentials of the polish; the polish (Hungarian/JV augmentations from `u = round(f)`,
`v = column_min(u)`, `u = row_min(v)`) is exact whatever Sinkhorn returned, so every row of the
measurement certified the cold solver's optimum (asserted in the binary). `Assignment::from_lp`
recognizes an LP that is exactly an assignment program, for routing from `optcert::solver`.

**Fixed-point design** (module doc of `sinkhorn.rs`). Integer costs and potentials in units of
2^-24, potentials carried in i128; per stage two public integers `Λ = round(β/ln2 · 2^32)` and
`Inv = round(2^64 / Λ)` (the reciprocal of the rounded Λ, so exponent and logarithm use the same
λ). Per entry: `w = c − g` once, `m = min w` (so `d = w − m ≥ 0` and one term is exactly 2^52),
`t = (d·Λ) >> 44` (λd in units 2^-12), `term = EXP2[t mod 2^12] >> (t div 2^12)` (zero once the
shift reaches 52), `S = Σ term` in u64. Per row: `log2 S` = leading-bit position + `LOG2[next 12
bits]`, `f = m − (L·Inv) >> 20`. The row-minimum stabilization is why the fixed kernel does not
underflow (the probe's 60-bit `exp(−βc)` kernel did once β·c > 41.6); it costs a tropical
mat-vec per half-iteration. The fixed potentials track the f64 ones to < 0.05 cost units once
β ≥ 1 (test `fixed_point_potentials_track_the_f64_potentials`).

**Domains, refused rather than wrapped.** Both engines take costs `|c| ≤ 2^28` (so `c·2^24` is
exact in f64 and i64); `Λ` must round into `[1, 2^40]` and fixed potentials stay below `2^80`;
an f64 potential that is not finite or does not round into i64 is an error. Every one of these is
a `SinkhornError` that `certify` returns, never a clamp. The exact solver carries potentials,
reduced costs and sums in i128 for any i64 costs and warm-start potentials (the bound argument is
in the module doc of `assignment.rs`), and claimed dual bounds are summed in exact rationals.

**Protocol ideal per iteration** (row half + column half, n×n):

| | n = 64 | n = 256 | per iteration |
|---|---|---|---|
| exp (f64) / EXP2 lookup + secret shift (fixed) | 8 192 | 131 072 | 2n² |
| comparisons (row/column minima) | 8 192 | 131 072 | 2n² |
| subtractions (`c − g` once per entry, then `− m`) | 16 384 | 262 144 | 4n² |
| products by public β / Λ (+ truncation) | 8 192 | 131 072 | 2n² |
| additions | 8 192 | 131 072 | 2n² |
| logarithms (ln / leading bit + LOG2) | 128 | 512 | 2n |

A 3PC running the fixed form does per iteration `2n²` secret comparisons, `2n²` truncations of
public-constant products, `2n²` bit decompositions of `t` into `(k, φ)`, `4n²` public-table
lookups at secret indices (`EXP2[φ]` and `2^{−k}`), **`2n²` secret×secret products**
(`EXP2[φ] · 2^{−k}`), and `2n` leading-bit extractions, table lookups and public products for
the logs; certificate extraction adds one more tropical mat-vec (`n²` comparisons for
`column_min`). The polish is data-dependent (Dijkstra searches) and is not costed for MPC here.

**Measurement.** Counts (iterations, augmentations, dual steps, scans, bits) are deterministic
and come from the code at 8cfaf62. Wall times come from an exclusive timing run on a quiet box
(four reserved cores) at 543f7b0: the f64 kernel there differs from 8cfaf62 only by one
redundant subtraction per entry, but the fixed kernel there was the earlier one (i64
potentials, `P = 20`, `Inv` from the unrounded λ), so the fixed-point times are for that kernel; the
timing run at 8cfaf62 is queued. All counts at 543f7b0 were identical on two machines. Release,
`-C target-cpu=native`, scalar code (no SIMD written). Instances
`Assignment::generate(n, family, seed)`, seeds 0–4. Schedule `β_k = min(β₀·g^k, κ·ln n)`,
`β₀ = 1/max|c|`. 1640 JSON rows per run.

Cold exact solver (ground truth and the baseline): augmentations, dual steps with positive Δ,
median wall time.

| n | family | cold aug | cold dual steps | cold ms |
|---|---|---|---|---|
| 64 | uniform C=100 | 13.6 | 21 | 0.07 |
| 64 | uniform C=1000 | 13.8 | 47 | 0.04 |
| 64 | uniform C=10000 | 13.8 | 64 | 0.07 |
| 64 | tied (16 levels, C=15) | 9.6 | 0 | 0.11 |
| 256 | uniform C=100 | 45.6 | 16 | 2.57 |
| 256 | uniform C=1000 | 55.6 | 139 | 1.16 |
| 256 | uniform C=10000 | 58.2 | 282 | 1.33 |
| 256 | tied (16 levels, C=15) | 11.0 | 0 | 1.53 |

Iterations to an exact dual **without polish** (first k with `Σ round(f) + Σ column_min = OPT`;
— = not within the 4096 cap), per seed 0–4, and median wall time per iteration:

| n | family | g / κ | f64 iters | fixed iters | f64 µs/iter | fixed µs/iter (543f7b0 kernel) |
|---|---|---|---|---|---|---|
| 64 | C=100 | 1.02 / 4 | 325 344 372 250 — | 325 326 369 250 346 | 39 | 22 |
| 64 | C=100 | 1.05 / 4 | 143 149 147 106 173 | 143 149 147 104 170 | 45 | 23 |
| 64 | C=100 | 1.05 / 16 | 143 149 147 106 184 | 143 149 147 104 179 | 45 | 23 |
| 64 | C=1000 | 1.02 / 4 | 293 327 329 380 328 | 294 330 327 379 330 | 35 | 22 |
| 64 | C=1000 | 1.05 / 4 | 124 140 135 171 146 | 124 140 133 173 145 | 37 | 23 |
| 64 | C=1000 | 1.05 / 16 | 124 140 135 171 146 | 124 140 133 173 145 | 37 | 23 |
| 64 | C=10000 | 1.02 / 4 | 421 447 437 358 360 | 417 444 428 361 360 | 53 | 21 |
| 64 | C=10000 | 1.05 / 4 | 193 2111 209 157 163 | 193 2103 213 157 163 | 62 | 22 |
| 64 | C=10000 | 1.05 / 16 | 193 — 209 157 163 | 193 — 213 157 163 | 61 | 22 |
| 64 | tied | 1.05 / 4 | 91 97 97 93 90 | 90 97 97 93 90 | 35 | 23 |
| 256 | C=100 | 1.02 / 4 | 375 376 — — 355 | 374 378 — — 353 | 785 | 395 |
| 256 | C=100 | 1.05 / 4 | 158 158 — — 151 | 158 157 — — 151 | 882 | 398 |
| 256 | C=100 | 1.05 / 16 | 158 158 414 — 151 | 158 157 412 — 151 | 869 | 393 |
| 256 | C=1000 | 1.02 / 4 | 466 646 504 458 — | 472 714 510 470 — | 1049 | 359 |
| 256 | C=1000 | 1.05 / 4 | 249 572 222 206 — | 257 566 225 206 — | 1099 | 347 |
| 256 | C=1000 | 1.05 / 16 | 285 1277 218 206 1444 | 304 1269 220 206 1488 | 1095 | 338 |
| 256 | C=10000 | 1.02 / 4 | 449 491 473 454 504 | 449 500 475 450 498 | 1012 | 368 |
| 256 | C=10000 | 1.05 / 4 | 203 329 280 189 834 | 199 409 259 190 867 | 1093 | 336 |
| 256 | C=10000 | 1.05 / 16 | 203 464 283 189 2503 | 199 722 258 190 2600 | 1103 | 327 |
| 256 | tied | 1.05 / 4 | 64 65 57 57 74 | 64 65 57 57 74 | 556 | 325 |

**With polish** (fixed point, g = 1.05, κ = 4). "plan" = the polish's initial matching takes
tight pairs in decreasing Sinkhorn log-plan (`solve_guided`); "row" = row order, first tight
column. Polish work is the Dijkstra column scans (each `O(n)`) in Sinkhorn-iteration equivalents
(`scans / 2n`), comparable with the Sinkhorn column. Means over 5 seeds; times are medians of the
plan-ordered runs (cold rows: row order).

| n | family | Sinkhorn iters | exact before polish | aug row | aug plan | dual steps (plan) | polish work row / plan (iter-equiv.) | Sinkhorn ms | polish ms (plan) | check ms | cert bits |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 64 | C=100 | 0 (cold) | — | 13.6 | — | 21.0 | 1.5 | 0 | 0.06 | 9 | 4 |
| 64 | C=100 | 64 | 0/5 | 11.2 | 9.6 | 14.4 | 1.3 / 1.1 | 1.4 | 0.06 | 10 | 4 |
| 64 | C=100 | 256 | 4/5 | 6.8 | 0.6 | 0.0 | 0.3 / 0.1 | 5.3 | 0.02 | 10 | 4 |
| 64 | C=1000 | 0 (cold) | — | 13.8 | — | 46.8 | 0.9 | 0 | 0.04 | 11 | 8 |
| 64 | C=1000 | 64 | 0/5 | 10.4 | 10.6 | 36.2 | 0.9 / 1.0 | 1.4 | 0.05 | 12 | 7 |
| 64 | C=1000 | 256 | 5/5 | 0.6 | 0.0 | 0.0 | 0.0 / 0.0 | 5.3 | 0.02 | 12 | 7 |
| 64 | C=10000 | 0 (cold) | — | 13.8 | — | 63.8 | 1.6 | 0 | 0.07 | 13 | 11 |
| 64 | C=10000 | 64 | 0/5 | 12.8 | 13.6 | 59.2 | 1.2 / 1.2 | 1.4 | 0.05 | 13 | 11 |
| 64 | C=10000 | 256 | 4/5 | 0.8 | 0.2 | 1.6 | 0.0 / 0.0 | 5.3 | 0.02 | 13 | 11 |
| 64 | tied | 0 (cold) | — | 9.6 | — | 0.0 | 3.1 | 0 | 0.11 | 5 | 2 |
| 64 | tied | 64 | 0/5 | 11.4 | 5.0 | 2.8 | 3.1 / 0.9 | 1.4 | 0.06 | 6 | 2 |
| 64 | tied | 256 | 5/5 | 9.6 | 5.0 | 0.0 | 3.0 / 1.2 | 5.3 | 0.07 | 6 | 2 |
| 256 | C=100 | 0 (cold) | — | 45.6 | — | 15.6 | 6.5 | 0 | 2.51 | 147 | 3 |
| 256 | C=100 | 64 | 0/5 | 68.6 | 61.4 | 63.2 | 7.5 / 5.1 | 21.2 | 2.47 | 171 | 4 |
| 256 | C=100 | 256 | 3/5 | 40.0 | 8.6 | 1.0 | 5.6 / 1.0 | 89.1 | 0.65 | 118 | 2 |
| 256 | C=100 | 1024 | 3/5 | 40.2 | 8.4 | 0.8 | 5.7 / 1.0 | 291.6 | 0.65 | 116 | 2 |
| 256 | C=1000 | 0 (cold) | — | 55.6 | — | 139.4 | 2.6 | 0 | 1.15 | 178 | 6 |
| 256 | C=1000 | 64 | 0/5 | 72.8 | 72.2 | 223.0 | 4.6 / 4.3 | 21.2 | 1.99 | 198 | 8 |
| 256 | C=1000 | 256 | 2/5 | 16.0 | 2.0 | 1.0 | 0.4 / 0.2 | 88.7 | 0.27 | 178 | 6 |
| 256 | C=1000 | 1024 | 3/5 | 17.2 | 1.4 | 0.4 | 0.4 / 0.1 | 288.0 | 0.27 | 180 | 6 |
| 256 | C=10000 | 0 (cold) | — | 58.2 | — | 282.0 | 2.7 | 0 | 1.27 | 200 | 9 |
| 256 | C=10000 | 64 | 0/5 | 72.0 | 73.4 | 416.6 | 4.1 / 4.1 | 21.3 | 1.89 | 220 | 11 |
| 256 | C=10000 | 256 | 2/5 | 4.2 | 1.0 | 1.6 | 0.0 / 0.0 | 88.6 | 0.24 | 204 | 9 |
| 256 | C=10000 | 1024 | 5/5 | 4.2 | 0.0 | 0.0 | 0.0 / 0.0 | 286.9 | 0.23 | 204 | 9 |
| 256 | tied | 0 (cold) | — | 11.0 | — | 0.0 | 5.0 | 0 | 1.42 | 78 | 1 |
| 256 | tied | 64 | 3/5 | 11.6 | 7.2 | 0.8 | 5.1 / 1.7 | 21.2 | 0.92 | 144 | 2 |
| 256 | tied | 256 | 5/5 | 11.0 | 6.0 | 0.0 | 5.0 / 1.3 | 101.4 | 0.83 | 76 | 1 |
| 256 | tied | 1024 | 5/5 | 11.0 | 6.0 | 0.0 | 5.0 / 1.3 | 378.5 | 0.85 | 76 | 1 |

At 16 iterations (in the JSON) the polish needs 17–20 (n=64) and 97–122 (n=256)
augmentations, more than cold, at every family.

**Where each variant wins, at these settings:**

- *CPU wall time and total arithmetic: the cold exact solver wins at every setting measured.*
  The cold polish is 1–6.5 Sinkhorn-iteration equivalents of scan work (0.04–0.11 ms at n = 64,
  1.2–2.6 ms at n = 256); the cheapest Sinkhorn budget that removes the polish's dual steps
  (256 iterations, 5 ms and 90 ms in the earlier fixed kernel) is 40–280× more arithmetic. The case for
  Sinkhorn here is the shape, not the count: a fixed, data-independent sequence of `n²`-wide maps
  and reductions (MPC, accelerators), against data-dependent Dijkstra searches.
- *Fixed point vs f64:* the same hit counts at g = 1.05, κ = 4 (fixed also hits n = 64, C = 100
  seed 4 at g = 1.02, which f64 misses) and the same medians; single instances differ by up to
  24% at that schedule (n = 256, C = 10000, seed 1: 329 vs 409) and up to 56% at κ = 16, both
  directions. Time per iteration on the quiet box, earlier fixed kernel: 1.7–3.4× less than f64
  (table lookup plus shift against scalar libm `exp`/`ln`).
- *Short budgets lose to cold:* 16 and 64 Sinkhorn iterations make the polish need more
  augmentations and more dual steps than column reduction does, on every uniform family.
- *Converged warm start (≥ 256 iterations) plus the plan-ordered matching* leaves 0–9
  augmentations and ≤ 2 dual steps; the plan-ordered matching needs 4–12× fewer augmentations (or none where row order still needs some)
  than row order on the uniform families once Sinkhorn has converged (about 2× on the tied
  family), and does not help at 16–64 iterations.
- *Schedule:* g = 1.05 needs about half the iterations of g = 1.02 at no loss of hit rate;
  κ = 16 instead of 4 turned 2 of the 3 n = 256 misses into hits and slowed several hits.
- *Exact dual without polish within 4096 iterations* (g = 1.05, κ = 4), both arithmetics:
  n = 64: 20/20 (one C = 10000 seed only after 2100 iterations); n = 256: 3/5 (C=100),
  4/5 (C=1000), 5/5 (C=10000), 5/5 (tied).
- *Public perturbation* (δ·p_ij, p ∈ [0, n), δ = ⌊2^24/n²⌋, so every permutation's perturbation
  is below one cost unit): no measurable effect. Over 320 paired runs the augmentation count is
  unchanged in 259 (plan-ordered) and 275 (row order) and moves by ±1–5 otherwise, in both
  directions. Narrow scope: this perturbation size and κ = 4; a larger perturbation (resolved by
  a larger β) was not tried.
- *Certificate size:* ≤ 15 bits per entry (integer duals). The exact `LpCertificate::check` over
  `n² = 65 536` BigRational variables is ~75–220 ms at n = 256 and is the largest single cost of
  `certify` once Sinkhorn has converged; an assignment-specific integer check (`u_i + v_j ≤ c_ij`
  and the permutation) would be `n²` i64 operations.

**Roofline per iteration on current hardware** (n = 256; cost matrix f32 for accelerators: 256 KiB,
read twice per iteration (row half and column half) = 512 KiB if streamed, but it is resident
in L2/shared memory/VMEM on every device below, so bytes from HBM are ~0 after the first
iteration; 2n² = 131 072 exps, ~10 n² = 655 360 other flops):

| device | exp unit | exp throughput (source) | exp time / iter | what binds |
|---|---|---|---|---|
| NVIDIA B200 | SFU (`MUFU.EX2`), 16/clk/SM | ~5×10¹² /s (148 SMs × 16 × ~1.9 GHz; CUDA guide throughput table) | ~26 ns | two grid-wide reductions per iteration: ~1–3 µs each (launch or grid sync) |
| NVIDIA GB300 (Blackwell Ultra) | SFU, doubled exp rate | 10.7×10¹² /s (NVIDIA Blackwell Ultra announcement, "TeraExponentials") | ~12 ns | same synchronization bound |
| AMD MI300X | VALU transcendental (`v_exp_f32`), assumed quarter rate | ~1×10¹³ /s (304 CUs × 16 × 2.1 GHz; rate assumed) | ~13 ns | kernel launch / grid sync |
| AMD MI355X | as MI300X | ~1×10¹³ /s (256 CUs × 16 × 2.4 GHz; rate assumed) | ~13 ns | same |
| TPU v6e / v7 | VPU / transcendental unit (EUP); the MXU does not run exp or min | not published per op | — | the n×n map and two reductions are vector-unit work; MXU idle |
| CPU AVX-512 | no exp instruction: ~12–15 FMA-equivalents per vector (polynomial); AMX runs tile matmul only, so it cannot run exp or the tropical min | ~3×10⁹ f64 exp/s per core at 8 lanes, 2 FMA ports, 3 GHz | ~40 µs per core | compute (exp); measured scalar code on the quiet box is ~0.8–1.1 ms (f64) / ~0.33–0.40 ms (fixed) |

So on accelerators one iteration is synchronization-bound at roughly 2–6 µs, i.e. 256 iterations
≈ 0.5–1.5 ms, the same order as the cold CPU solve at n = 256 (1.2–2.6 ms); at n = 64 the cold CPU
solve (0.1 ms) wins outright. These are estimates from public specs and stated assumptions, not
measurements; no accelerator run was made. The fixed-point form maps to integer ALUs plus a
4096-entry table in shared memory, the same unit count as the f32 form without the SFU.

**Open:**
- The quiet-box timing run of the 8cfaf62 fixed kernel.
- Polish in MPC: the Dijkstra searches are data-dependent; an oblivious polish (auction rounds
  at ε < 1/n from the Sinkhorn duals) is the natural candidate and is not built.
- Vectorized CPU kernels (the measured per-iteration times are scalar).
- The n = 256 stalls: a per-instance β_max or a final rounding-aware step.

## The common certificate

Every backend returns an `optcert::lp::LpCertificate` for `min cᵀx` over rows `aᵢx ≤ bᵢ` or
`aᵢx = bᵢ` and a finite box on every variable: a primal point `x` and row multipliers `y`. The
check (`LpCertificate::check`) is exact over the rationals: `x` in the box, every row holds, `yᵢ ≥ 0`
on inequality rows, and `cᵀx − D(y)` within the stated gap bound, where
`D(y) = −bᵀy + Σⱼ min(rⱼloⱼ, rⱼhiⱼ)`, `r = c + Aᵀy`. Because every variable is boxed, any `y` of the
right signs gives a valid lower bound; the box absorbs the residual `r`, at a price of `|rⱼ|`
times the width it is charged against. That is what lets a rounded approximate dual remain a
certificate.

Links to the Lean side:
* `LpCertificate::farkas_rows` writes the dual half as an integer Farkas certificate for
  `{A x ≤ b, box, cᵀx ≤ L}`, `L < D(y)`, accepted by `dsig_certs::lrat_farkas::check_farkas_unsat`.
  Lean: `farkasUnsat_implies_infeasible_rat` (no rational `x`), so the LP optimum is at least `D(y)`.
* The circuit for a committed right-hand side is `lp_bound` (`compileLpBoundDescriptor_sound`:
  every rational `x` with `A x ≤ b`, `b` the committed column, has `claim ≤ c·x`). The pinned
  instance is 16 rows × 3 variables; the dispatch LPs below need 340+ rows (with box rows) and 90
  or 530 variables, beyond the descriptor's 62-variable tuple arity. Open: a multi-bus layout,
  a user-dimension `dsig-emit` kind, and the `LpCertificate → lp_bound` bridge.
* Infeasibility goes through the same certificate: `Lp::elastic` zeroes the costs and gives every
  row slacks of cost 1; a checked certificate of the relaxation with `D(y) > 0` proves the LP
  infeasible.

Bit sizes: the exact simplex vertex and duals have 150–177-bit entries at 50 buses and 971–991 at
300, so they fit neither `i128` nor the circuit's 24-bit window. Rounded to `2^-12`, the 50-bus
seed-0 step dual loses 7.33 of 42075.44 (0.017%) to the box charge and exports as an `i128`
Farkas certificate.

## DC-OPF across the step (dual simplex, PDHG)

Instances (`optcert::dcopf`): synthetic networks of the probe's shape from a seeded XOF, in
cycle form: unit outputs and line flows as boxed variables, one balance row per bus and one
Kirchhoff row per chord, integer data. 50 buses: 90 variables, 79 rows, 339–421 nonzeros.
300 buses: 530 variables, 471 rows, 2667 nonzeros (seed 0). The step drops both zero-cost units
and raises every load by 10%; the step optimum is 1.46–2.41× the base optimum at 50 buses and 1.21–1.29× at 300. 50-bus seed 6's
stepped case is infeasible, certified by the elastic relaxation at 54.64 MW, and is excluded below.

Measured on a shared build box at load ~30 (`examples/optcert_dcopf*`, 9fded82–8eb78c0). Pivot and iteration
counts do not depend on load; times are upper bounds. The `--timing` run on a quiet timing core
is queued.

**Exact bounded dual simplex**, step solved cold (slack basis) and warm (the base's optimal basis):

| buses | seeds | cold pivots | warm pivots | float ms cold / warm | exact step ms | cert bits | lifting steps |
|---|---|---|---|---|---|---|---|
| 50 | 7 | 87–93 | 5–12 | 0.9 / 0.2–0.3 | 16–22 | 150–177 | 16 |
| 300 | 3 | 510–532 | 12–19 | 222–290 / 42–47 | 1100–1360 | 971–991 | 64–128 |

After b3c2852 (sparse Dixon residual and integer verification) the exact step on the same box
is 10–14 ms at 50 buses (seeds 0–1) and 665–788 ms at 300 (seeds 0–1), 1.5–1.7× less.

The warm counts agree with the HiGHS probe's 4–15 and 8–15 on the earlier instances. Warm start
cuts float time 4–6×, but the exact step (two Dixon solves of the basis, mod the dsig field
prime, then rational reconstruction) is 98% of a warm solve at both sizes. Speeding up the
pivots further cannot pay; the exact step is the cost to attack (incremental exact updates of
the previous basis's factorization instead of a fresh lift, or certifying with a rounded dual).

**PDHG**, iterations to a certificate passing the exact check at a 0.5% relative gap. The solver
runs on the LP with line limits tightened by the margin and is certified against the true LP.
Cap 5000 (50 buses) and 3000 (300 buses). Run at 8eb78c0 (primal weight started at PDLP's
`‖c̃‖/‖b̃‖`). Cells: certified/seeds, then median iterations and range. "fixed weight" is PDLP's
adaptive steps and restarts with the primal-weight update switched off.

| buses | margin | start | PDLP | PDLP, fixed weight | vanilla | fixed point 2^-16 = 2^-32 |
|---|---|---|---|---|---|---|
| 50 | 0.1% | cold | 6/7: 536 (304–912) | 7/7: 544 (304–2224) | 7/7: 1184 (672–3744) | 6/7: 1704 (1280–3296) |
| 50 | 0.1% | warm | 6/7: 456 (320–912) | 7/7: 512 (336–2848) | 6/7: 1056 (688–1584) | 6/7: 2048 (944–3184) |
| 50 | 0.2% | cold | 6/7: 536 (304–912) | 7/7: 560 (320–2000) | 7/7: 1184 (672–3584) | 6/7: 2008 (1280–3296) |
| 50 | 1% | cold | 2/7 | 2/7 | 2/7 | 1/7 |
| 300 | 0.1% | cold | 3/3: 768 (704–912) | 2/3: 1984, 2272 | 0/3 | 0/3 |
| 300 | 0.1% | warm | 3/3: 640 (512–800) | 3/3: 1264 (640–1664) | 1/3: 1824 | 0/3 |
| 300 | 0.2% | cold | 3/3: 768 (768–928) | 3/3: 1984 (1920–2880) | 0/3 | 0/3 |
| 300 | 1% | cold | 2/3: 1024, 1824 | 0/3 | 0/3 | 0/3 |

Crossover: at 50 buses the primal-weight update is what stalls seed 0. Ablating each heuristic
on that seed, only switching the update off let it certify. Holding the weight certifies 7/7.
At 300 buses the update halves the count, 768 against 1984 cold. Neither setting wins at both
sizes. The fixed-point grids 2^-16 and 2^-32 gave identical counts throughout.

What the failures are, from the run's own diagnostics (`NoCertificateWithin` carries them):
* At 1% margin most seeds fail for a structural reason. Tightening the binding lines raises the
  tightened optimum by about the margin, so the certified primal is about 0.5% over the optimum
  before any solver error, and the 0.5% budget is spent.
* Extraction needed feasibility polishing. Before the room-weighted least-norm correction of the
  equality residual (2c3486f), every 50-bus seed-0 extraction was refused `OutOfBox`: the exact
  repair put the whole residual on line flows sitting at the tightened limit. A polishing pass
  is kept only if it adds no inequality violation, and the unpolished point is tried second
  (308b4a7, 4e3a145).
* The constant-step variants (vanilla, and fixed point with its guaranteed `√(‖Ã‖₁‖Ã‖∞)` step and
  doubling restarts) mostly finish 3000 iterations at 300 buses with no iterate inside the float
  gap screen. Their step is 2–4× below the adaptive one. Open: a public step schedule for the
  fixed-point variant that keeps the adaptive rule's speed (for example, a step computed once in
  the clear from public `A` by the adaptive rule on a public proxy instance).

Warm start from the base optimum cuts PDHG medians by 6–36% (largest for the fixed weight at 300 buses), against 8–40× fewer pivots for the simplex.

**Where the time goes (Amdahl).** One PDHG iteration costs about 12 µs at 300 buses: 3000
vanilla iterations ran in 37 ms. The certified PDLP runs took 1.3–5.4 s, so exact extraction
(an equality-row Dixon solve and a rational check per attempt) is about 99% of the time. Making
the iteration free would change nothing; the extraction is the thing to make cheaper (fewer
attempts gated by a tighter float screen, an integer-only check with a common power-of-two
denominator, or a repair reusing one factorization).

**Protocol ideal and roofline per PDHG iteration.** Two sparse mat-vecs (`Ãx`, `Ãᵀy`): 4·nnz
flops and about 2·nnz·12 bytes (f64 value plus u32 index), plus 5(n + m) vector entries.
* 50 buses: about 1.5 kflop and 9 KB. 300 buses: about 10.7 kflop and 64 KB plus 40 KB of vectors.
  Both are L1/L2-resident on any CPU and inside the on-chip SRAM of any accelerator. The physical
  floor is then launch and synchronisation latency (about 2–5 µs per iteration on a GPU), not
  bandwidth. Against the measured ~12 µs per CPU iteration at 300 buses, an accelerator could gain
  at most 3–6× on the iteration and nothing on extraction, which dominates.
* Where accelerators would matter is at interconnection scale (about 10⁵ buses, nnz about 10⁶,
  about 24 MB per iteration). From public HBM bandwidths: B200 or GB300 (8 TB/s) about 3 µs,
  MI355X (8 TB/s) about 3 µs, MI300X (5.3 TB/s) about 4.5 µs, TPU v7 (7.4 TB/s) about 3.3 µs,
  TPU v6e (1.6 TB/s) about 15 µs, a 12-channel DDR5 AVX-512 server (about 0.45 TB/s) about 53 µs.
* Tensor and matrix units (FP8/FP4 MMA, MXU, AMX) do nothing for an irregular SpMV. They apply
  only to a block-dense formulation (PTDF blocks per area), which trades nnz for dense flops.
  That variant is not built.

**3PC cost of the fixed-point variant** (dispatch: public `A`; private `b`, `c` and boxes):
* The mat-vecs are public-times-secret, so they are local and cost no products.
* Each iteration needs `2n` secure comparisons for the box clamps (DC-OPF has no inequality rows)
  and `n + m` truncations after the power-of-two step shifts.
* At 48-bit comparisons of about 48 AND gates each: 50 buses is 180 comparisons and 169
  truncations, about 8.6k AND gates per iteration. 300 buses is 1060 comparisons and 1001
  truncations, about 51k per iteration.
* At the measured 1280–3300 fixed-point iterations on 50 buses (median about 1700), that is about
  1.1–2.8×10⁷ AND gates. The adaptive heuristics would add secret inner products and a division per step, which is
  why the fixed variant drops them.
* Not built: extraction in MPC. The exact repair and the check are run in the clear here. In the
  dark setting they need either an MPC linear solve or a proof (`lp_bound`) that consumes a
  rounded dual without a primal.

## CCE mediator

Code: `crates/dsig-dark-coord/src/optcert/cce.rs` (tests in `cce_tests.rs`), measurement
`examples/optcert_cce.rs`, Lean fixture `lean/Dsig/CertCheckers/PolymatrixCceKat.lean` (checks
against `Dsig.CertCheckers.Cce.checkCce`).

**Pipeline.** `make_game(seed, kind, n, m)` is the probe's conjunction game (`pref` in 0..50,
same-slot penalty 100w, adjacent 20w, pair weight w in 0..4; `General` draws the second side's
weight on its own and flips its sign with probability 3/10). It draws from `XofRng`, so the
instances are not the probe's numpy ones. `build_pool` runs T rounds of Hedge (the probe's
learning rate), samples one profile per round, adds the pure NE that best response finds from 20
starts, and merges duplicates. `margin_lp` maximizes welfare over distributions on the pool with
every equilibrium row at slack ≥ δ. Rows that are zero on every pool profile are exempt (they read
0 ≤ 0 at every μ). The LP goes through `solver::solve`: the dual simplex gives the exact vertex,
and PDHG (row margin 1/8 on top of δ) gives a repaired dyadic point. `round_to_passing_dyadic`
takes the smallest k for which ⌊μ·2^k⌋, with the deficit added to the largest entry (total exactly
2^k), passes the exact check.

**Check.** `check_cce` follows Lean's `checkCce` definition for definition: a positive total of
natural weights, then `wsum μ (devPay i a') ≤ wsum μ (util i)` for every (i, a'). `check_ce`
checks the n·m·(m−1) correlated-equilibrium rows (deviating a → a' over the profiles that
recommend a). The Lean fixture holds `make_game(0, General, 3, 3)`, its exact welfare-max CCE over
all 27 profiles (support 5, 22-bit weights), that μ with one profile dropped, and that μ with one
unit moved onto a profile where a tight row's deviation pays. Its `#guard` lines carry the Rust
verdicts. `lean_kat_matches_the_rust_fixture` renders the block and requires the Lean file to
contain it verbatim, with the `#guard` verdicts taken from a reference evaluation that shares no
arithmetic with `check_cce`. The module is in the `Dsig` library and imported from `Dsig.lean`,
so `lake build Dsig` fails on a guard that does not hold. It elaborates with every guard holding
(0.24 s, 472 MB). A separate Python evaluation of the printed tables gives the same verdicts. The
file also holds a game whose penalty sum leaves 64 bits (two penalties of 2^63 − 1): payoffs are
computed in `i128`, exact for every game `Polymatrix::new` accepts (n, m ≤ 2^16), so the Rust
check is Lean's `Int` check there too.

**Negative tests** (27 tests, `cargo test -p dsig-dark-coord --lib optcert::cce`, all pass on a shared build
box at 3ad0d76; verdicts compare against `ref_is_cce` / `ref_is_ce`, which evaluate the joint utility
in `BigInt` by their own loops). Each one rejects a specific mutation:
- `check_cce_rejects_mu_with_one_profile_dropped`
- `check_cce_rejects_one_unit_moved_onto_a_profile_where_a_deviation_pays`
- `check_cce_rejects_zero_total_weights`: every row reads 0 ≤ 0, so only the total rejects it.
- `check_cce_rejects_a_profile_outside_the_game`
- `dev_pay_equals_util_at_the_deviated_profile`, together with
  `dev_pay_reading_the_wrong_opponent_differs_from_util_at_the_deviated_profile` and
  `check_with_wrong_opponent_dev_pay_disagrees_with_the_joint_utility_definition`: a table read
  against agent j+1 instead of j changes some verdict relative to `IsCce` evaluated on `util` at
  the deviated profile, while the real check agrees on every weighting.
- `check_ce_tells_apart_a_cce_that_is_not_a_ce`: rock–paper–scissors on the diagonal.
- `check_cce_rejects_a_deviation_whose_gain_overflows_i64`: two penalties of 2^63 − 1, which an
  `i64` sum wraps into an accepted non-CCE.
- `margin_lp_refuses_a_positive_margin_on_a_row_zero_over_the_pool`.
- The Lean side: with either guard flipped (the CCE fixture's or the overflow game's), elaborating
  the fixture file fails.

**Mediator.** `Mediator::new` refuses a μ that fails the check. In CCE mode every party must
`commit` (Follow or Fixed(a')) before `recommend`, because CCE obedience is ex ante. In CE mode
commitment is optional. `recommend` draws s ~ μ exactly (rejection-sampled below the BigUint total)
and returns n messages. Party i's message carries s_i, or for a party that committed to a fixed
action, the echo of that action. It carries nothing else of the draw. Public: n, m, the
equilibrium kind and the fact that μ passed. s_i is correlated with s_{−i} under μ; that leak is
inherent to any correlated recommendation.

**Measurement** (`optcert_cce -- 4 64 512` at 3b01d1d, seeds 0–3, on a shared build box under load
13–21, so times are indicative only; the run on a quiet timing box is queued). Since then Hedge
samples from integer weights (exact for its quantized strategy, so the pools differ slightly) and
a positive margin on a row that is zero over the pool is refused instead of dropped (no measured
case had such a row). Every weighting the
pipeline produced passed the exact check.

| size, kind | T | feasible over pool | exact vertex: support, μ denominator bits, slack bits | δ = 1/2 simplex route: k, slack bits, welfare loss | PDHG route: iterations, k, loss |
|---|---|---|---|---|---|
| 10×20 potential | 64, 512 | 8/8 | 1, 1, 10 (the best pure NE) | k = 0, 10, 0% | 64–192, k = 0, 0% |
| 10×20 general | 64 | 3/4 | 12–16, 70–97, 78–105 | 11–13, 20–22, 1.0–1.4% | 256–288, 11–13, 1.2–1.7% |
| 10×20 general | 512 | 4/4 | 9–25, 57–118, 65–126 | 12–14, 21–23, 0.13–0.64% | 96–416, 11–14, 0.19–0.82% |
| 20×20 potential | 64, 512 | 8/8 | 1–2, 1–9, 10–19 | 0–10, 10–20, ≤ 0.02% | 32–288, 0–9, ≤ 0.54% |
| 20×20 general | 64 | 0/4 | (no CCE on a 64-profile pool) | | |
| 20×20 general | 512 | 4/4 | 22–27, 151–174, 160–184 | 13–14, 22–24, 0.39–1.11% | 416–704, 13–14, 0.47–1.37% |

- Potential games: best response finds 16–20 distinct pure NE. The welfare-max CCE is a pure
  profile in 15/16 cases. Twice at 20×20, T = 512 the pool held something better than best
  response found: seed 3 a pure NE at 889 against BR's best of 825, and seed 2 a support-2 CCE
  (not a CE) at 833.3 against 814.
- General games: the exact welfare-max CCE was never a CE (11/11 feasible cases). Its 57–174-bit
  denominators rule out one field61 element. The δ = 1/2 rounding keeps slacks at ≤ 24 bits at
  both sizes, but 20×20 reaches 24 bits exactly (seeds 1 and 3), the edge of `farkas_circuit`'s
  window. A larger size needs a wider window or a smaller δ.
- Pool size: a 64-round pool held no CCE on 1/4 general 10×20 seeds and 4/4 general 20×20 seeds.
  At 512 rounds every case was feasible.
- CE through the same pipeline at 10×20 with T = 64: infeasible on 4/4 seeds (3,189–3,323
  non-exempt rows). This shows the 64-profile Hedge pool holds no CE on these seeds. It does not
  say a CE is hard to find. Hedge has no swap regret, so its samples are a CCE pool, not a CE pool.
  The T = 512 CE runs are in the queued timing job.
- Times on the loaded box: the float simplex took 45 ms–5.3 s (T = 512, 20×20 the slowest), the
  exact basis solve 0.09–3.2 s, the exact check 0.03–1.1 ms, and rounding ≤ 10 ms. The probe's
  HiGHS took 6–35 ms at T = 64. Our dense-`B⁻¹` dual simplex is the slow part.

**Secret operations for dark-coord's 3PC** (`secret_counts(n, m, T, pool, iters, eq)`; pool
profiles are secret, so the check and PDHG run dense over the pool):

| | 10×20 CCE | 10×20 CE | 20×20 CCE | 20×20 CE |
|---|---|---|---|---|
| Hedge products, T = 512 | 1.84e7 | 1.84e7 | 7.78e7 | 7.78e7 |
| Hedge exps / sampling comparisons | 1.02e5 / 1.02e5 | same | 2.05e5 / 2.05e5 | same |
| gain-matrix table lookups, pool = 512 | 9.2e5 | 9.2e5 | 3.9e6 | 3.9e6 |
| PDHG products, 128 iterations | 2.62e7 | 4.98e8 | 5.24e7 | 9.96e8 |
| exact check products / range checks | 1.02e5 / 200 | 1.95e6 / 3,800 | 2.05e5 / 400 | 3.89e6 / 7,600 |
| sampling comparisons | 512 | 512 | 512 | 512 |

PDHG takes two secret matrix–vector products per iteration (Aμ and Aᵀy). The probe note's
1.3 × 10^7 counted one.

**Hedge on accelerators** (one round of one game: n(n−1) products `pen_ij σ_j`, 2·n(n−1)·m²
flops, and as many BF16 bytes if the tables stream from HBM, so 1 flop/byte; datasheet dense BF16
and HBM figures. B300's BF16 is taken equal to B200's, because NVIDIA lists Blackwell Ultra's gain
for FP4. TPU v7's BF16 is half its listed 4,614 FP8 TFLOP/s):

| chip | BF16 TFLOP/s | HBM TB/s | 10×20 round: compute / memory ns | 20×20 round: compute / memory ns |
|---|---|---|---|---|
| B200 | 2,250 | 8.0 | 0.032 / 9.0 | 0.135 / 38 |
| GB300 (B300) | 2,250 | 8.0 | 0.032 / 9.0 | 0.135 / 38 |
| MI300X | 1,307 | 5.3 | 0.055 / 13.6 | 0.233 / 57 |
| MI355X | 2,500 | 8.0 | 0.029 / 9.0 | 0.122 / 38 |
| TPU v6e | 918 | 1.64 | 0.078 / 43.9 | 0.331 / 185 |
| TPU v7 (Ironwood) | 2,307 | 7.37 | 0.031 / 9.8 | 0.132 / 41 |

The tables are 72 KB (10×20) or 304 KB (20×20) in BF16, which fits in L2 or VMEM. A round is
therefore far below a kernel launch, and T sequential rounds cost about T launches unless the loop
runs as one persistent kernel. Batching games does not raise the intensity (each game has its own
tables). Rounds cannot be batched, because round t + 1 needs round t's strategies. This is
arithmetic from specs, not a measurement.

**Open.**
- A pool generator with swap regret (Blum–Mansour over Hedge) for CE pools.
- A faster LP backend at T ≥ 512: sparse LU instead of the dense `B⁻¹`.
- The isolated `--timing` run, with T = 2048 and CE at T = 512.
- The 3PC itself, which is dark-coord's.
