# Lane lattice-tail: the exact-l2 folding tail, and the int8 Ajtai commitment path

Two parts of the lattice PCS, built beside the shipped path:

1. `crates/dsig-lattice-pcs/src/tail.rs`: the last `R` folds of the `lab.rs` commit-and-fold
   skip the gadget decomposition and bound the norm in l2, over both rings (`Phi_71` through
   `lab::Ring71`, `X^64 + 1` through `lab_ring64::Ring64`), with the extraction loss proved in
   `lean/Dsig/Crypto/TailExtraction.lean`.
2. `crates/dsig-lattice-pcs/src/ajtai_int8.rs`: the leaf-tier Ajtai product of `commit_fp` as
   one int8 GEMM over byte planes, bit-exact against the NTT path, with AVX-512 VNNI and
   AVX-VNNI kernels, and a cost model for tensor and matrix units.

## 1. The exact-l2 tail

### Protocol

A plan (`tail::plan`) fixes each round's width, arity, rank and output treatment.
`Tail::SHIPPED` is the `lab.rs` schedule, and the test
`shipped_tail_is_the_lab_proof_byte_for_byte` checks that the engine reproduces
`lab::prove`'s proof exactly. `Tail::l2(R)` changes the last `R` folds:

* every tail fold has arity 2 and opens with a 256-row JL projection `p = Pi u` of its
  committed input (the last decomposed witness for the first tail fold, against the digit bound;
  the previous raw output for the later ones). `Pi` has entries in `{-1, 0, 1}` with
  probabilities `1/4, 1/2, 1/4`, drawn from the transcript after `u` is committed. The verifier
  checks `||p||^2 <= 256 B^2` over the integers, absorbs `p`, and draws three batching vectors
  `beta_1..3`. For each, the prover sends `v_t = <l_t, u>` with `l_t` the trace dual of
  `sum_j beta_(t,j) Pi_j`; the verifier checks `Tr(v_t) = <beta_t, p>` and adds `gamma (l_t, v_t)`
  to every lane. One batch would be a single `F_p` equation, passed by a wrong `p` with
  probability `2^-61`; three give `2^-183`;
* the final fold's output is sent and checked against `||z||_2^2 <= B_K^2` over the integers.

`B` is the honest bound: `B_0` is the worst-case digit norm, and `B_(i+1)^2 = G(a) B_i^2`, where
`G(a)` exceeds the measured `max_k E||x^k||^2` with margin. Only completeness depends on `G`.
Honest plans and structured witnesses at the input bound pass
(`structured_witnesses_stay_under_the_plan_bounds`).

### Extraction loss (proved)

For a fold whose input carries a projection, the modular JL lemma ([BS23, Lemma 2.2], from
[GHL21]; cited, not proved) gives `||u|| <= 16 B_in / sqrt 30`. The accepted output `z` and
`sum_b x^(a-1-b) u_b` open the same folded commitment, so they are equal, or their difference is
a Module-SIS solution of norm at most

    Z + (sum_(k<a) ||x||_1^k) * 16 B_in / sqrt 30,

where `Z` is what the verifier proves about `z`: `B_K` for the sent final output, or
`16 B_out / sqrt 30` (the next projection's conclusion) for a raw one.
`TailExtraction.fold_residual_bound` proves this inequality (and `fold_residual_pow_bound` with
the powers taken in the ring) over integer coefficient lifts in `Z[X]/(X^m - eps)`. Its pieces
are Minkowski, Young's `||x v|| <= ||x||_1 ||v||` and `||x^k||_1 <= ||x||_1^k`, with norms kept
squared. **No inverse of a challenge difference appears**, so the relaxation by `x - x'` that the
probe feared does not arise for these folds, in either ring. The challenge enters through
`||x||_1` (68 for `Phi_71`, 16 for `X^64 + 1`), which is why the later tail folds have arity 2:
the weight is `1 + L` instead of `1 + L + L^2 (+ L^3)`.

`tail::sis_bound_sq` computes that norm in integers, and `tail::sis_rank` gives the least rank
at which Module-SIS at that norm meets `params.rs`'s `delta_0 <= 1.0045`. The test
`jl_round_ranks_meet_the_root_hermite_criterion` recomputes both in floating point.

**Not covered:** the rounds before the tail keep the shipped protocol's Vandermonde-relaxed
extraction, a loss nobody has computed, for the shipped protocol either. Every tail fold,
including the first, has a projected input and is covered. The JL lemma and the extractor's
rewinding are not modelled in Lean. For `Phi_71` the residual is bounded in the lift
`Z[X]/(X^71 - 1)`, which is the canonical-embedding geometry; the reduced-coefficient norm can be
up to `1 + sqrt 70` larger. Module-SIS is priced in that geometry: the coefficient criterion is
evaluated at `71^(1/140) beta` to account for the smaller covolume (`SIS_GEOMETRY_SQ`).

**Which link this closes:** it gives the Module-SIS norm at which the tail's commitments bind,
the "slack" column of `notes/probe-lattice.md` (b). The statement is about the same object
`tail.rs` checks: coefficient lifts of `z` and `u_b`, and the ranks `tail.rs` uses.

### Sizes and times

MEASURED-TABLE

## 2. The int8 Ajtai path

### Construction

The leaf commitment `A_2 s` (rank 12, `cols` ring columns, `s` short) equals `A_T s` for the
public `768 x 64 cols` matrix `A_T` of negacyclic coefficients, with `-a` stored as `p - a`.
Each entry is split into 8 unsigned byte planes and each witness coefficient (`|s| < 2^14`) into
2 balanced signed byte planes. One `u8 x s8 -> i32` GEMM then has `M = 6144`, `K = 64 cols` and
`N = 2` per slice: 12,288 int8 multiply-adds per witness coefficient. It is flushed to `i64`
every `2^13` k-quads and reduced mod p61 once. The output is the same p61 element, so
`dsig-compress::bridge` is untouched. `commit_fp_int8` builds the same prover state as
`commit_fp` (`int8_commit_fp_matches_commit_fp`). Every kernel is checked against
`ajtai_mul` bit for bit, including at the range ends.

The int16 form (`Int16Ajtai`, `vpdpwssd`) puts the shipped limbs (`|s| <= 1024`) in one signed
16-bit plane and `A_T` in four balanced 16-bit digits: 3,072 multiply-adds per coefficient at two
per lane, half the int8 form's instructions. Its `i32` lanes are widened into `i64` every 24 pairs.
Both forms emit coefficient form, which is what the next tier reads. The NTT path's output also
goes through an inverse NTT there, and the bench charges it to the NTT side.

### Amdahl gate and CPU timings

AMDAHL-TABLE

### Accelerators, from public specs

Per witness coefficient: the int8 path costs 24,576 int8 ops. The FP8 variant needed where
INT8 was cut uses nibble planes (16 of `A` x 3 of `s`, exact in E4M3 with FP32 accumulation over
short `K` chunks) and costs 73,728. The NTT path is modelled at about 15 61-bit mulmods (3
butterflies and 12 pointwise products) of about 16 int32 operations each: 240 int32 ops. **The
int8 path wins where the int8 matrix rate exceeds about 100x the int32 vector rate** (about 300x
for FP8 nibbles). The int32 rates below are assumptions, half the published FP32 vector rate
(the RTX Blackwell whitepaper lists INT32 at half FP32 for its parts); they are not published
figures for these parts.

| part | matrix rate used (dense) | int8 / FP8 path, ps per coeff | int32 rate assumed | NTT path, ps per coeff | int8 path / NTT |
|---|---|---|---|---|---|
| NVIDIA B200 | INT8 4.5 POPS | 5.5 | 40 T | 6.0 | 0.91 |
| NVIDIA B300 / GB300 | INT8 0.15 POPS (30:1 below FP8) | 164 | 40 T | 6.0 | 27 |
| NVIDIA B300 / GB300 | FP8 4.5 PFLOPS, nibble planes | 16.4 | 40 T | 6.0 | 2.7 |
| AMD MI300X | INT8 2.6 POPS | 9.5 | 41 T | 5.9 | 1.6 |
| AMD MI355X | INT8 5 POPS | 4.9 | 79 T | 3.1 | 1.6 |
| Google TPU v6e | INT8 1836 TOPS | 13.4 | (no wide integer multiply unit) | | MXU only |
| Google TPU7x | FP8 4614 TFLOPS (no INT8 listed), nibbles | 16.0 | | | MXU only |
| Intel Xeon with AMX | 2048 int8 ops / cycle / core | 12 cycles | | NTT path measured below | |

Sources: arXiv 2608.11693 Table I (H200/B200/B300 dense tensor peaks); AMD MI300X and MI355X
product pages (peak INT8 matrix 2.6 and 5 POPs dense); Google Cloud TPU v6e and TPU7x pages;
Intel AMX figures (2048 int8 ops per cycle per core). On B200 and MI355X the int8 path is at
parity with the modelled NTT path before memory traffic. On B300 it needs the FP8 nibble form and
loses about 3x. On TPUs it is the only route onto the MXU. On a Xeon with AMX it is about 12
cycles per coefficient. None of these parts is on our LAN, so every row is a cost from specs,
not a measurement.
