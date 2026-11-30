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
2^-24; per stage two public integers `Λ = round(β/ln2 · 2^20)` and `Inv = round(2^32 · ln2/β)`.
Per entry: `d = c − g − m` (m = row minimum, so d ≥ 0 and one term is exactly 2^52),
`t = (d·Λ) >> 32` (λd in units 2^-12), `term = EXP2[t mod 2^12] >> (t div 2^12)` (zero once the
shift reaches 52), `S = Σ term` in u64. Per row: `log2 S` = leading-bit position + `LOG2[next 12
bits]`, `f = m − (L·Inv) >> 20`. The row-minimum stabilization is why the fixed kernel does not
underflow (the probe's 60-bit `exp(−βc)` kernel did once β·c > 41.6); it costs a tropical
mat-vec per half-iteration. The fixed potentials track the f64 ones to < 0.05 cost units once
β ≥ 1 (test `fixed_point_potentials_track_the_f64_potentials`), and the iteration counts to an
exact dual agree with f64 to ±2% on every instance below.

**Protocol ideal per iteration** (row half + column half, n×n):

| | n = 64 | n = 256 | per iteration |
|---|---|---|---|
| exp (f64) / EXP2 lookup + secret shift (fixed) | 8 192 | 131 072 | 2n² |
| comparisons (row/column minima) | 8 192 | 131 072 | 2n² |
| subtractions | 16 384 | 262 144 | 4n² |
| products by public β / Λ (+ truncation) | 8 192 | 131 072 | 2n² |
| additions | 8 192 | 131 072 | 2n² |
| logarithms (ln / leading bit + LOG2) | 128 | 512 | 2n |

A 3PC running the fixed form does per iteration `2n²` secret comparisons, `2n²` truncations of
public-constant products, `2n²` bit decompositions of `t` into `(k, φ)`, `4n²` public-table
lookups at secret indices (`EXP2[φ]` and `2^{−k}`), **`2n²` secret×secret products**
(`EXP2[φ] · 2^{−k}`), and `2n` leading-bit extractions, table lookups and public products for
the logs; certificate extraction adds one more tropical mat-vec (`n²` comparisons for
`column_min`). The polish is data-dependent (Dijkstra searches) and is not costed for MPC here.

**Measurement.** A shared 24-core build box ( load average ~30 from other jobs during the run, so wall times
are upper bounds; an exclusive `--timing` run at 543f7b0 is queued and has not run
yet), release, `-C target-cpu=native`, scalar code (no SIMD written). Instances
`Assignment::generate(n, family, seed)`, seeds 0–4. Schedule `β_k = min(β₀·g^k, κ·ln n)`,
`β₀ = 1/C`. Raw JSON lines: one run, 1640 rows.

Cold exact solver (ground truth and the baseline): augmentations, dual steps with positive Δ,
wall time.

| n | family | cold aug | cold dual steps | cold ms |
|---|---|---|---|---|
| 64 | uniform C=100 | 13.6 | 21 | 0.14 |
| 64 | uniform C=1000 | 13.8 | 47 | 0.09 |
| 64 | uniform C=10000 | 13.8 | 64 | 0.14 |
| 64 | tied (16 levels, C=15) | 9.6 | 0 | 0.24 |
| 256 | uniform C=100 | 45.6 | 16 | 5.16 |
| 256 | uniform C=1000 | 55.6 | 139 | 2.13 |
| 256 | uniform C=10000 | 58.2 | 282 | 2.06 |
| 256 | tied (16 levels, C=15) | 11.0 | 0 | 3.38 |

Iterations to an exact dual **without polish** (first k with `Σ round(f) + Σ column_min = OPT`;
— = not within the 4096 cap), per seed 0–4, and median wall time per iteration:

| n | family | g / κ | f64 iters | fixed iters | f64 µs/iter | fixed µs/iter |
|---|---|---|---|---|---|---|
| 64 | C=100 | 1.02 / 4 | 325 344 372 250 — | 323 344 372 249 — | 76 | 42 |
| 64 | C=100 | 1.05 / 4 | 143 149 147 106 173 | 143 148 147 106 174 | 87 | 46 |
| 64 | C=1000 | 1.02 / 4 | 293 327 329 380 328 | 294 330 327 386 328 | 84 | 38 |
| 64 | C=1000 | 1.05 / 4 | 124 140 135 171 146 | 124 140 135 173 147 | 81 | 40 |
| 64 | C=10000 | 1.02 / 4 | 421 447 437 358 360 | 426 445 428 359 360 | 88 | 31 |
| 64 | C=10000 | 1.05 / 4 | 193 2111 209 157 163 | 189 2085 200 157 164 | 94 | 38 |
| 64 | tied | 1.05 / 4 | 91 97 97 93 90 | 90 97 97 93 90 | 80 | 40 |
| 256 | C=100 | 1.02 / 4 | 375 376 — — 355 | 374 378 — — 356 | 1302 | 463 |
| 256 | C=100 | 1.05 / 4 | 158 158 — — 151 | 158 157 — — 151 | 1364 | 453 |
| 256 | C=100 | 1.05 / 16 | 158 158 414 — 151 | 158 157 412 — 151 | 1312 | 528 |
| 256 | C=1000 | 1.02 / 4 | 466 646 504 458 — | 474 649 517 462 — | 1405 | 454 |
| 256 | C=1000 | 1.05 / 4 | 249 572 222 206 — | 248 559 219 204 — | 1291 | 572 |
| 256 | C=1000 | 1.05 / 16 | 285 1277 218 206 1444 | 281 1259 215 204 1570 | 1366 | 468 |
| 256 | C=10000 | 1.02 / 4 | 449 491 473 454 504 | 450 490 476 451 506 | 1733 | 465 |
| 256 | C=10000 | 1.05 / 4 | 203 329 280 189 834 | 199 338 286 190 859 | 1437 | 372 |
| 256 | tied | 1.05 / 4 | 64 65 57 57 74 | 64 65 57 57 74 | 1255 | 543 |

(κ = 16 at n = 64 equals κ = 4 except seed 1 at C=10000, which it loses; the full grid is in
the JSON.)

**With polish** (fixed point, g = 1.05, κ = 4; f64 iteration and augmentation counts agree with
fixed to within one augmentation). "plan" = the polish's initial matching takes tight pairs in
decreasing Sinkhorn log-plan (`solve_guided`); "row" = row order, first tight column. Polish
work is the Dijkstra column scans (each `O(n)`) expressed in Sinkhorn-iteration equivalents
(`scans / 2n`), so it is comparable with the Sinkhorn column. Means over 5 seeds; times medians.

| n | family | Sinkhorn iters | exact before polish | aug row | aug plan | dual steps (plan) | polish work row / plan (iter-equiv.) | Sinkhorn ms | polish ms (plan) | check ms | cert bits |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 64 | C=100 | 0 (cold) | — | 13.6 | — | 21.0 | 1.5 | 0 | 0.14 | 12 | 4 |
| 64 | C=100 | 64 | 0/5 | 11.2 | 9.8 | 14.6 | 1.3 / 1.1 | 2.5 | 0.13 | 13 | 4 |
| 64 | C=100 | 256 | 3/5 | 6.8 | 0.8 | 0.2 | 0.3 / 0.1 | 9.7 | 0.05 | 12 | 4 |
| 64 | C=1000 | 0 (cold) | — | 13.8 | — | 46.8 | 0.9 | 0 | 0.08 | 16 | 8 |
| 64 | C=1000 | 64 | 0/5 | 10.4 | 10.6 | 36.4 | 1.0 / 0.9 | 2.6 | 0.11 | 17 | 7 |
| 64 | C=1000 | 256 | 5/5 | 0.6 | 0.0 | 0.0 | 0.0 / 0.0 | 9.7 | 0.04 | 16 | 7 |
| 64 | C=10000 | 0 (cold) | — | 13.8 | — | 63.8 | 1.6 | 0 | 0.12 | 17 | 11 |
| 64 | C=10000 | 64 | 0/5 | 12.8 | 13.6 | 58.8 | 1.2 / 1.2 | 2.0 | 0.13 | 16 | 11 |
| 64 | C=10000 | 256 | 4/5 | 0.8 | 0.2 | 1.6 | 0.1 / 0.0 | 8.6 | 0.04 | 16 | 11 |
| 64 | tied | 0 (cold) | — | 9.6 | — | 0.0 | 3.1 | 0 | 0.23 | 8 | 2 |
| 64 | tied | 64 | 0/5 | 11.4 | 5.0 | 2.8 | 3.1 / 0.9 | 2.6 | 0.15 | 9 | 2 |
| 64 | tied | 256 | 5/5 | 9.6 | 5.0 | 0.0 | 3.0 / 1.2 | 10.1 | 0.15 | 8 | 2 |
| 256 | C=100 | 0 (cold) | — | 45.6 | — | 15.6 | 6.5 | 0 | 4.95 | 193 | 3 |
| 256 | C=100 | 64 | 0/5 | 68.8 | 61.6 | 63.8 | 7.5 / 5.1 | 37.6 | 4.41 | 230 | 4 |
| 256 | C=100 | 256 | 3/5 | 40.0 | 8.6 | 1.0 | 5.6 / 1.0 | 143 | 1.32 | 166 | 2 |
| 256 | C=100 | 1024 | 3/5 | 40.4 | 8.4 | 0.8 | 5.7 / 1.0 | 464 | 0.90 | 155 | 2 |
| 256 | C=1000 | 0 (cold) | — | 55.6 | — | 139.4 | 2.6 | 0 | 2.23 | 220 | 6 |
| 256 | C=1000 | 64 | 0/5 | 72.6 | 72.0 | 221.6 | 4.6 / 4.3 | 26.5 | 3.68 | 239 | 8 |
| 256 | C=1000 | 256 | 3/5 | 15.6 | 2.0 | 0.8 | 0.4 / 0.1 | 116 | 0.55 | 216 | 6 |
| 256 | C=1000 | 1024 | 3/5 | 17.6 | 1.4 | 0.4 | 0.4 / 0.1 | 418 | 0.45 | 219 | 6 |
| 256 | C=10000 | 0 (cold) | — | 58.2 | — | 282.0 | 2.7 | 0 | 2.05 | 231 | 9 |
| 256 | C=10000 | 64 | 0/5 | 71.4 | 72.8 | 417.2 | 4.1 / 4.1 | 18.7 | 3.49 | 281 | 11 |
| 256 | C=10000 | 256 | 2/5 | 3.4 | 1.0 | 1.6 | 0.0 / 0.0 | 87.8 | 0.37 | 207 | 9 |
| 256 | C=10000 | 1024 | 5/5 | 4.4 | 0.0 | 0.0 | 0.0 / 0.0 | 289 | 0.28 | 212 | 9 |
| 256 | tied | 0 (cold) | — | 11.0 | — | 0.0 | 5.0 | 0 | 3.36 | 110 | 1 |
| 256 | tied | 64 | 3/5 | 11.6 | 7.2 | 0.8 | 5.1 / 1.8 | 35.6 | 2.00 | 201 | 2 |
| 256 | tied | 256 | 5/5 | 11.0 | 6.0 | 0.0 | 5.0 / 1.3 | 177 | 1.84 | 107 | 1 |

At 16 iterations (in the JSON) the polish needs 17–20 (n=64) and 97–122 (n=256)
augmentations, more than cold, at every family.

**Where each variant wins, at these settings:**

- *CPU wall time and total arithmetic: the cold exact solver wins at every setting measured.*
  The cold polish is 1–6.5 Sinkhorn-iteration equivalents of scan work; the cheapest Sinkhorn
  budget that removes the polish's dual steps (256 iterations) is 40–280× more arithmetic. The
  case for Sinkhorn here is the shape, not the count: a fixed, data-independent sequence of
  `n²`-wide maps and reductions (MPC, accelerators), against data-dependent Dijkstra searches.
- *Fixed point vs f64:* the same iteration counts (±2%), and 1.8–3.9× less time per iteration on
  this CPU (table lookup plus shift against scalar libm `exp`/`ln`).
- *Short budgets lose to cold:* 16 and 64 Sinkhorn iterations make the polish need more
  augmentations and more dual steps than column reduction does, on every uniform family.
- *Converged warm start (≥ 256 iterations) plus the plan-ordered matching* leaves 0–9
  augmentations and ≤ 2 dual steps; the plan-ordered matching needs 4.5–8.5× fewer augmentations
  than row order on the uniform families once Sinkhorn has converged (about 2× on the tied family), and does not help at 16–64 iterations.
- *Schedule:* g = 1.05 needs about half the iterations of g = 1.02 at no loss of hit rate;
  κ = 16 instead of 4 turned 2 of the 3 n = 256 misses into hits and slowed several hits.
- *Exact dual without polish within 4096 iterations* (g = 1.05, κ = 4): n = 64: 20/20 (one C = 10000
  seed only at 2111 iterations); n = 256: 3/5 (C=100), 4/5 (C=1000), 5/5 (C=10000),
  5/5 (tied).
- *Public perturbation* (δ·p_ij, p ∈ [0, n), δ = ⌊2^24/n²⌋, so every permutation's perturbation
  is below one cost unit): no measurable effect. Over 320 paired runs the augmentation count is
  unchanged in 263 (plan-ordered) and 276 (row order) and moves by ±1–5 otherwise, in both
  directions. Narrow scope: this perturbation size and κ = 4; a larger perturbation (resolved by
  a larger β) was not tried.
- *Certificate size:* ≤ 15 bits per entry (integer duals). The exact `LpCertificate::check` over
  `n² = 65 536` BigRational variables is ~105–280 ms at n = 256 and is the largest single cost of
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
| CPU AVX-512 | no exp instruction: ~12–15 FMA-equivalents per vector (polynomial); AMX runs tile matmul only, so it cannot run exp or the tropical min | ~3×10⁹ f64 exp/s per core at 8 lanes, 2 FMA ports, 3 GHz | ~40 µs per core | compute (exp); measured scalar code is ~1.3 ms (f64) / ~0.45 ms (fixed) |

So on accelerators one iteration is synchronization-bound at roughly 2–6 µs, i.e. 256 iterations
≈ 0.5–1.5 ms, the same order as the cold CPU solve at n = 256 (2–5 ms); at n = 64 the cold CPU
solve (0.1 ms) wins outright. These are estimates from public specs and stated assumptions, not
measurements; no accelerator run was made. The fixed-point form maps to integer ALUs plus a
4096-entry table in shared memory, the same unit count as the f32 form without the SFU.

**Open:**
- The exclusive `--timing` run for unloaded wall times.
- Polish in MPC: the Dijkstra searches are data-dependent; an oblivious polish (auction rounds
  at ε < 1/n from the Sinkhorn duals) is the natural candidate and is not built.
- Vectorized CPU kernels (the measured per-iteration times are scalar).
- The n = 256 stalls: a per-instance β_max or a final rounding-aware step.
