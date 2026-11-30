//! Design for an honest-verifier zero-knowledge BitZ bridge over `BinExt = GF(2^320)`.
//!
//! [`crate::bitz_bridge`] masks its published integers `(hat, R)` and nothing else. This module
//! records the construction that closes every remaining channel, component by component, with
//! the simulator of each and the theorem (Lean or paper) that justifies it. Components that are
//! implemented say where; the ones that are not are listed under *Status*. Every simulator here
//! is per component, at fixed verifier coins, and some (the sumchecks) are relative to a shared
//! final value. `Dsig.Crypto.BitzZkBridge.bridge_zk_composition` composes them after the integer
//! round: in the interactive model with ideal commitments, at fixed coins satisfying its
//! good-coin, spanning and \[Dia25, Lemma 4.4\] hypotheses, and given its honest-prover couplings,
//! the views after `(hat, R)` of two witnesses with the same GKR claims are related by an explicit
//! bijection of the prover's randomness (`mapRand_involutive`). `Dsig.Crypto.BitzZkHvzk.bridge_hvzk`
//! composes that with the integer round: for every test of the whole view, the real and simulated
//! acceptance counts differ by at most `(n + m) 2^-s` of the coin space, the round's statistical
//! distance. That is the sense, and the only one, in which the bridge is statistically HVZK:
//! interactive model, ideal commitments (no salted Merkle roots or paths) and no Fiat-Shamir; fixed
//! verifier coins satisfying the good-coin and spanning conditions (over random coins their failure
//! probability adds to the bound and is not stated); \[Dia25, Lemma 4.4\] assumed; the honest-prover
//! couplings and the abstract model assumed (the Rust code's instantiation is tested on runs, not
//! proved); and the simulator's post-round state is an argument fixed before the witness with
//! witness-free conditions, not constructed, with its running time not modelled.
//!
//! # Notation
//!
//! `K = BinExt`, `|K| = 2^320`, characteristic 2 (`a + a = 0`, so `-a = a`). A sumcheck on
//! `sum_{x in {0,1}^n} f(x) = H` with round polynomials `s_k` of degree `d_k` binds variable `k`
//! to challenge `r_k` in round `k = 0, ..., n - 1`. `P_k = prod_{j < k} r_j` (`P_0 = 1`).
//!
//! # 1. Zero-knowledge sumcheck in characteristic two
//!
//! Libra's mask `g = sum_k g_k(x_k)` \[XZZPS19, §4.1\] has hypercube sum `2^(n-1) sum_k (g_k(0) +
//! g_k(1))` and round-`k` contribution `2^(n-k-1) g_k(X) + const`; in characteristic 2 every
//! power of two above `2^0` vanishes, so only the last round is masked. This is the failure that
//! `dsig_field::libra` refuses (commit "Libra refuses characteristic two") and that the Binius64
//! specification works around by restricting to `eq`-weighted MLE-checks \[Binius64, §6.3,
//! following Gru24\]. We use a mask that works for an arbitrary summand:
//!
//! ```text
//! g(x) = sum_k g_k(x_k) * prod_{j != k} x_j,        deg g_k = d_k.
//! ```
//!
//! * Hypercube sum: `G = sum_x g(x) = sum_k (g_k(0) + g_k(1))` (each `prod_{j != k}` is `1` on
//!   exactly one point of the remaining cube). No power of two appears.
//! * Round `k` (variables `< k` bound to `r`, variable `k` free, the rest summed):
//!   `s^g_k(X) = P_k g_k(X) + X c_k`, with
//!   `c_k = sum_{i < k} g_i(r_i) prod_{j < k, j != i} r_j + P_k sum_{i > k} (g_i(0) + g_i(1))`.
//!   The fresh `g_k` enters with the coefficient `P_k`, nonzero unless an earlier challenge is 0.
//! * Final value `g(r) = sum_k g_k(r_k) prod_{j != k} r_j`.
//!
//! Protocol: the prover commits the coefficients of `g_0, ..., g_{n-1}` (§5), sends `G`; the
//! verifier draws `rho`; the parties run the sumcheck of `f + rho g` on `H + rho G`; after the
//! last round the prover opens `e_k = g_k(r_k)` for every `k` from the commitment and the
//! verifier reduces to the claim `f(r) = s_{n-1}(r_{n-1}) - rho sum_k e_k prod_{j != k} r_j`.
//!
//! Simulator (Lean, `Dsig.Crypto.ZkSumcheckChar2`): for fixed `rho != 0` and `r_0, ..., r_{n-2}`
//! all nonzero, two witnesses whose honest round polynomials are consistent with the same claim
//! `H` and the same final value `f(r)` give identical transcripts `(G, s_0, ..., s_{n-1}, e_0,
//! ..., e_{n-1})` under the explicit mask translation `g -> g + delta`,
//! `delta_k(X) = D_k(X) / P_k + X D_k(r_k) / P_{k+1}` (`D_k = (W_k - W'_k) / rho`, the last
//! correction term absent), which is a bijection of the mask space; so the transcript
//! distribution under a uniform mask depends on the witness only through `(H, f(r))`. The
//! simulator is the honest prover on any witness with the same `(H, f(r))`. Distance: the
//! probability that `rho = 0` or some `r_j = 0` (`j <= n - 2`), at most `n / 2^320`.
//!
//! # 2. Zero-knowledge grand-product layers
//!
//! [`crate::bitz_gkr`] reveals, per layer `m`, the children `V_m~(0, y*)`, `V_m~(1, y*)`, which are
//! multilinear evaluations of the product tree. Following Libra's randomized low-degree extension
//! \[XZZPS19, §4.1\] (the vanishing factor `x (1 + x)` of `{0, 1}` in characteristic 2), layer `m`
//! (variables `(x_0, y)`, `x_0` the child bit) is replaced by
//!
//! ```text
//! V'_m(x_0, y) = V_m~(x_0, y) + y_t (1 + y_t) * R_m(x_0, y_w),    R_m(x_0, w) = a_m + b_m x_0 + c_m w,
//! ```
//!
//! for fixed distinct `y`-indices `t` (the last) and `w` (the first), with `(a_m, b_m, c_m)` fresh
//! and committed (§5). `V'_m = V_m` on the cube, so every layer relation is unchanged; `V'_m` is
//! still linear in `x_0`, so the child pair still determines the merged claim
//! `V'_m(lambda, y*) = A + lambda (A + B)`. Layer `m + 1`'s sumcheck proves
//!
//! ```text
//! V'_m(z) = sum_y eq(z, y) [ V'_{m+1}(0, y) V'_{m+1}(1, y) + kappa_m R_m(y_0, y_w) ],   kappa_m = z_t (1 + z_t),
//! ```
//!
//! (the `R_m` term is multilinear, so its `eq`-sum is `R_m(z_0, z_w)`), masked as in §1. Its
//! summand has degree 5 in `y_t` and 3 elsewhere. At its end the prover sends the children
//! `A_{m+1}, B_{m+1}` and opens `C_m = R_m(y*_0, y*_w)`. Per layer the witness-dependent values
//! are `(A_m, B_m, C_m)` with
//! `A = V_m~(0, y*) + kappa (a + c y*_w)`, `B = V_m~(1, y*) + kappa (a + b + c y*_w)`,
//! `C = a + b x*_0 + c x*_w` (`x*` the next layer's point); the matrix of `(a, b, c)` has
//! determinant `kappa^2 (x*_w + y*_w)`, so `(A, B, C)` is uniform for every witness when
//! `kappa != 0` and `x*_w != y*_w` (Lean, `Dsig.Crypto.BitzZkGkr`; all layers together in
//! `Dsig.Crypto.BitzZkGkrCompose.gkr_zk_composition`). Every sumcheck is then
//! simulated by §1 from `(claim, final)`, both functions of the uniform triples and public
//! values. Distance per layer: `3 / 2^320` plus §1's.
//!
//! # 3. Leaf reductions and blinding cells
//!
//! The leaf claims become claims on the data table and the mask table at the final point of a
//! zero-knowledge sumcheck. Such a value `T~(r)` is a linear functional of the table, revealed in
//! the clear; it is hidden by **blinding cells**: each table gets one extra top variable `b`, the
//! `b = 1` half filled with uniform bits that no relation reads, and every summand carries the
//! factor `1 + b`. Summing `b` under that weight keeps exactly the `b = 0` slice, whatever the
//! blinding half holds (Lean `Dsig.Crypto.BitzZkLeaf.weighted_coordinate_keeps_zero_slice`), so
//! `<u, bits>`, the column sums and the products are unchanged. The sumcheck's final point then
//! has a uniform `b*`, and `T'~(r, b*) = (1 + b*) T~(r) + b* B~(r)` is uniform whenever the
//! `GF(2)`-span of `{eq(r', y)}_y` is the whole field. `dsig_binfield::zk_bitpcs` checks that
//! span at the actual point (`blinding_spans`): the prover refuses and the verifier rejects a
//! point where it fails. So the span bound (Lemma S, §7) costs completeness, never hiding.
//!
//! `zk_bitpcs` opens one claim per commitment, and a second exposure of one blinding half would
//! not be hidden by it (§7). So both GKR leaf claims are reduced in **one** zero-knowledge
//! sumcheck that ends in one data-table claim and one mask-table claim (`bitz_bridge::zk_leaf`):
//!
//! * as in the plain bridge, a leaf is `1 + bit (w + 1)`, the hat claim splits on its `c`
//!   coordinate into a data half `S_D = sum_i h(i) D_rho(i)` (`j` folded by the prover against
//!   `eq(rho_j, .)`) and a mask half, and the correction claim is a mask-table sum. With `alpha`
//!   drawn after both GKRs the sumcheck proves `(lambda_a + 1) + alpha (lambda_c + 1)`;
//! * its variables are the mask table's `(t, k, j)` (padded to `max(mvars, 16)`), then `b`. The data half's `i`
//!   sits on the low variables (`i_lo8 = t`). Every variable a term does not read carries weight
//!   `1 + x`: this covers `b`, the padding, and the data half's unread high variables;
//! * the GKR masks enter as `kappa eq(rho_01, x_01) R(x_0, x_1) prod_(j >= 2) (1 + x_j)`, so
//!   `R_a` and `R_c` are opened at the final point `(r_0, r_1)`. Prover and verifier refuse
//!   `r_1 = rho_1` for either GKR (`BitzZkGkr.tooth_equal_coordinates_leak`), and `r_b` in
//!   `{0, 1}`. Both GKR leaf claims are bound to the transcript before `alpha`;
//! * the summand is four products of two multilinear tables, degree 2 in every variable, over
//!   `2^(n + 1)` points with `n = max(mvars, 16)` (17 to 18 rounds at log_n 13 to 18);
//! * it ends in `D'~(r_lo, rho_j, r_pad, r_b)`, `M'~(r, r_b)`, `R_a(r_0, r_1)` and
//!   `R_c(r_0, r_1)`, which the proof carries and the verifier checks against the final value.
//!
//! # 4. Hiding commitments to bit tables
//!
//! `BinPcs` opens a claim `m~(z) = v` by sending the 64 lane values `s_u = m~(u, z_hi)`
//! (ring switching \[DP24, §3\]), a sumcheck on the packed table `P`, and BaseFold \[ZCF24, DP24 §4\]
//! symbols. The zero-knowledge variant (opt-in; the default mode keeps its bytes):
//!
//! * **Packed oracle: zero-knowledge BaseFold** \[Dia25, Cons. 4.1\] as specialised in
//!   \[Binius64, §7.2\]: the packed polynomial gets `kappa = queries * 2^fold_0` (every stage-0
//!   symbol the distinct queries can open) uniform high
//!   coefficients in the novel basis (a free shift by `2^l` positions), the code lives on an
//!   affine subspace disjoint from `span(beta_0, ..., beta_(l-1))` (so the high part's evaluations
//!   are a nonsingular scaled Vandermonde of the pads \[Dia25, Lemma 4.4\]), a uniform `K`-valued
//!   mask polynomial `omega` of the same length is committed in the same Merkle leaves (its symbol
//!   salts each leaf), the prover sends `s' = <omega, T>`, the verifier draws `gamma`, and the
//!   ring-switching sumcheck and BaseFold both run on `(1 + gamma) P + gamma omega`, uniform for
//!   `gamma != 0`. The linear query is the ring-switching target directly, so there is no
//!   separate ring sumcheck and no `p_eval` in the clear. Simulator: \[Dia25, Thm. 4.3\].
//! * **Ring switching.** Zero-knowledge ring switching is open in the literature \[Dia25, §5\]; the
//!   lane vector `s` must be revealed in full to form the tensor-algebra target. It is hidden by
//!   the blinding cells of §3: at a claim point whose top coordinate `b*` is uniform,
//!   `s_u = (1 + b*) D_u + b* B~(u, z')`, and the lanes `B~(u, z')` are independent and uniform
//!   when `{eq(z', y)}_y` spans `K` over `GF(2)`. That needs at least 9 variables between the 6
//!   lane variables and `b`. `dsig_binfield::zk_bitpcs` implements this (with Lean
//!   `Dsig.Crypto.ZkBitPcs.lanes_blinding_bijection`), with the packed polynomial lifted to `K`
//!   for `dsig_binfield::zk_pcs` (five times the `GF(2^64)` code). It needs 18 table variables:
//!   the span condition alone needs 16, and the other two make room for the pads of its own
//!   `zk_pcs` oracle.
//! * **Symbols outside the subfield.** The `K`-valued oracle does not force the packed symbols
//!   into `GF(2^64)`. The ring switch's rows are 64-bit words, so its query forces every row of the
//!   committed symbols into `GF(2^64)` except for at most 319 of the `2^320` values of `alpha`, and
//!   then certifies the table of limb 0, which is binary by construction
//!   (`Dsig.Crypto.RingSwitchSubfield.binext_ring_switch_sound`; teeth in `bitz_bridge::zk`).
//!
//! # 5. Mask commitments
//!
//! All `K`-valued masks (§1's `g_k` coefficients, §2's `(a_m, b_m, c_m)`) live in one
//! `K`-valued oracle committed with the zero-knowledge BaseFold of §4 before the first challenge
//! that depends on them; every mask value the protocol reveals (`e_k`, `C_m`) is a linear query
//! on that oracle, discharged in the single batched opening. The simulator of \[Dia25\] reveals only
//! the query targets, which §1–§2 already simulate.
//!
//! # 6. Composition and cost
//!
//! Real view of the built bridge (`bitz_bridge::zk`) = masked round (Lean
//! `bitz_masked_round_abort_distance`, distance `(5 2^l2 + 5) 2^-80`) + per GKR layer the triples
//! and §1 transcripts + the leaf sumcheck's transcript and four values + both tables' lanes + the
//! one hiding opening of the shared oracle (simulated from its three query values). The
//! per-component simulators are listed in the status table; everything after the masked round is
//! composed by `Dsig.Crypto.BitzZkBridge.bridge_zk_composition` (see the module header for its
//! hypotheses), and `Dsig.Crypto.BitzZkHvzk.bridge_hvzk` composes the masked round with it (the
//! whole view's distance is the round's, in the model and under the hypotheses above). The
//! costs of the built bridge are measured in §7's tables below, against the plain bridge and the
//! WHIR route.
//!
//! Measured (laptop, 2 threads, `bitz_gkr::tests::zk_gkr_cost_at_bridge_shapes`, log_n = 13
//! shapes): hat products (batch 6, product 11) plain 15.4 KB / 22 ms prove / 0.1 ms verify,
//! zero-knowledge 22.0 KB plus a 442 KB mask opening (539 mask slots in a `2^12` oracle, 390
//! distinct queries at rate 1/4) / 80 ms / 8.3 ms; correction products (batch 3, product 14)
//! plain 17.1 KB / 22 ms / 0.1 ms, zero-knowledge 24.6 KB + 435 KB / 60 ms / 8.7 ms (one run,
//! shared machine). The mask opening dominates;
//! it is one opening shared by every masked component of a proof.
//!
//! # 7. The span condition
//!
//! **Lemma S.** Let `r_1, ..., r_v` be independent and uniform in `K = GF(2^320)` and
//! `V_v = span_GF(2) { eq(r, y) : y in {0,1}^v } = span_GF(2) { prod_{j in S} r_j : S ⊆ [v] }`.
//! Then `Pr[V_v != K]` is below `2^-127` for `v = 10`.
//!
//! Proof sketch, with `V = V_(k-1)` of size `2^d` and `V_k = V + r_k V`:
//! * For `r != 0`, `|V + rV| = |V|^2 / |V ∩ rV|` (additive subgroups), and
//!   `sum_(r != 0) (|V ∩ rV| - 1) = (|V| - 1)^2`, because every pair of nonzero `v, v'` names one
//!   `r = v' / v`; `r_k = 0` has probability `2^-320`. So the dimension doubles except with
//!   probability `<= 2^(2d - 320)`, and after 7 steps `d = 128` except with probability about
//!   `2^-192`. At step 8, `dim V_8 < 192` needs `dim(V ∩ rV) >= 65`, which by Markov on the
//!   same sum has probability `<= (2^128)^2 / (2^320 (2^65 - 1))`, about `2^-129`.
//! * `V + rV != K` iff some nonzero `a` lies in `V^⊥ ∩ r^-1 V^⊥` under the trace form, so
//!   `r = a' / a` with `a, a'` in `V^⊥` (size `2^(320 - d)`): probability `<= 2^(320 - 2d)`, which
//!   is `2^-64` for `d >= 192`. Step 9 fails with probability `<= 2^-64`, and step 10, given any
//!   history in which step 9 failed (still `d >= 192`), fails with probability `<= 2^-64`, so
//!   both fail with probability `<= 2^-128`. `V_10 = K` once `V_9 = K`.
//! * Total: about `2^-129 + 2^-128 + 2^-192 < 2^-127`.
//!
//! It is not mechanised (it needs finite additive subgroups of `GF(2^320)`, the product formula
//! and a nondegenerate trace form). It is not needed for hiding either, because `zk_bitpcs`
//! checks the span at the actual point and refuses otherwise: Lemma S bounds only the
//! probability of that refusal. Lemma S is about one evaluation map, so it covers one exposure
//! of a blinding half. The 64 lanes of one claim are covered, since their blinding rows are
//! disjoint, and so is the claim value, which is a function of the lanes. Two claims on one
//! blinding half are not covered: two lane vectors `(1 + b_i) D + b_i phi(B)` with the same
//! `phi(B)` reveal `D`. Hence the single batched leaf sumcheck of §3.
//!
//! Alternatives considered:
//! * **A fixed public blinding point** `zeta` (rank checked once): the leaf sumcheck runs on
//!   `F(x, b) = (1 + b) D~(x) + b B~(x_lo, zeta)`, which is fixed by the commitment and has the
//!   same weighted cube sum, and its final claim is one ring-switch claim with lane weight
//!   `eq(r_lo, .)` and a two-part high weight. That is sound and hides exactly; it is not used
//!   because `zk_bitpcs`'s check at the random point already removes the dependence on Lemma S.
//! * **One-time pads from the mask oracle** \[Binius64, §7.1\]: send `s_u + k_u` with `k_u` in the
//!   `K`-valued mask oracle. The column check `sum_u eq(z_lo, u) s_u = v` is then a `K`-linear
//!   query on the keys, but the row-form target `sum_k alpha^k row_k(s)` extracts the bits of
//!   each lane, which is only `GF(2)`-linear and is not a `K`-linear query on `K`-valued key slots.
//!   Binius64 proves that step with an outer zero-knowledge R1CS proof (IronSpartan).
//! * **Bits as `K` elements** in `dsig_binfield::zk_pcs`, with a booleanity zerocheck and
//!   `K`-valued blinding cells: hiding is deterministic and there is no ring switching, but the
//!   oracle costs 40 bytes per bit before the rate, five times the `Fp61` route below.
//!
//! **The zero-knowledge route that exists** for an `Ext5` claim on a bit vector is the `Fp61` WHIR
//! ring switch ([`crate::prove_ring_switch`]). It is HVZK by construction, but the composition is
//! not mechanised. Lean has fixed-coin simulator bijections for its Libra-masked sumcheck and
//! coupled bridge (`Dsig.Crypto.HalfDimRingSwitch`), each relative to a shared final value. WHIR's
//! hiding is not stated in Lean. Below, "HVZK design" means exactly that. Against the
//! (non-zero-knowledge) bridge, measured by `examples/bench_bitz_vs_whir_seam` (laptop, 2 threads;
//! prove is one run, verify the median of five):
//!
//! | log_n | route | committed codewords | prove | verify | proof |
//! |---|---|---|---|---|---|
//! | 13 | `Fp61` WHIR ring switch (HVZK design) | 2560 KiB | 201 ms | 9.9 ms | 506 KiB |
//! | 13 | BitZ bridge (not HVZK) | 12 KiB | 52 ms | 3.1 ms | 61 KiB |
//! | 14 | `Fp61` WHIR ring switch (HVZK design) | 3072 KiB | 221 ms | 9.2 ms | 516 KiB |
//! | 14 | BitZ bridge (not HVZK) | 24 KiB | 63 ms | 3.3 ms | 76 KiB |
//! | 16 | `Fp61` WHIR ring switch (HVZK design) | 4096 KiB | 374 ms | 13.1 ms | 849 KiB |
//! | 16 | BitZ bridge (not HVZK) | 64 KiB | 140 ms | 4.7 ms | 149 KiB |
//! | 18 | `Fp61` WHIR ring switch (HVZK design) | 12288 KiB | 2372 ms | 16.6 ms | 993 KiB |
//! | 18 | BitZ bridge (not HVZK) | 192 KiB | 1233 ms | 15.1 ms | 271 KiB |
//! | 20 | `Fp61` WHIR ring switch (HVZK design) | 40960 KiB | 3245 ms | 18.0 ms | 1132 KiB |
//! | 20 | BitZ bridge (not HVZK) | 640 KiB | 2060 ms | 17.0 ms | 454 KiB |
//!
//! **The composed zero-knowledge bridge, measured** (`bitz_bridge::zk::commit_and_open_zk`, one
//! shared hiding opening). `examples/bench_bitz_zk_components` and `examples/bench_bitz_vs_whir_seam`
//! at commit 1f56679, on a 16-thread build box with `-C target-cpu=native`; prove is one run, verify
//! the median of five. Committed codewords are two `zk_pcs` codewords of `2^(vars + 1 + 2)` symbols.
//! The WHIR proof at 13 is 502 KiB here and 506 KiB in the earlier table, which has no recorded
//! commit; the comparisons below use this table only.
//!
//! | log_n | route | committed codewords | prove | verify | proof |
//! |---|---|---|---|---|---|
//! | 13 | zero-knowledge BitZ bridge | 5120 KiB | 407 ms | 14.6 ms | 543 KiB |
//! | 13 | `Fp61` WHIR ring switch (HVZK design) | 2560 KiB | 629 ms | 17.6 ms | 502 KiB |
//! | 13 | BitZ bridge (not HVZK) | 12 KiB | 121 ms | 6.9 ms | 61 KiB |
//! | 16 | zero-knowledge BitZ bridge | 5120 KiB | 772 ms | 13.9 ms | 562 KiB |
//! | 16 | `Fp61` WHIR ring switch (HVZK design) | 4096 KiB | 3327 ms | 18.9 ms | 849 KiB |
//! | 18 | zero-knowledge BitZ bridge | 10240 KiB | 1750 ms | 17.0 ms | 644 KiB |
//! | 18 | `Fp61` WHIR ring switch (HVZK design) | 12288 KiB | 3992 ms | 20.8 ms | 993 KiB |
//! | 20 | zero-knowledge BitZ bridge | 40960 KiB | 3659 ms | 49.5 ms | 834 KiB |
//! | 20 | `Fp61` WHIR ring switch (HVZK design) | 40960 KiB | 10795 ms | 24.0 ms | 1132 KiB |
//! | 22 | zero-knowledge BitZ bridge | 163840 KiB | 9302 ms | 79.4 ms | 1065 KiB |
//! | 22 | `Fp61` WHIR ring switch (HVZK design) | 147456 KiB | 15583 ms | 30.9 ms | 1296 KiB |
//! | 22 | BitZ bridge (not HVZK) | 2304 KiB | 5136 ms | 30.7 ms | 716 KiB |
//!
//! Against the WHIR route (the zero-knowledge bridge has `bridge_hvzk` in the sense of the module
//! header; the WHIR route has no zero-knowledge theorem for the whole protocol):
//! * **Proof size.** 8% larger at 13, then 34%, 35%, 26% and 18% smaller at 16 to 22; the KiB gap
//!   is 287, 349, 298 and 231 at 16 to 22. The one opening is 86 to 90% of the proof.
//! * **Prover time.** 1.5x to 4.3x faster at every measured size.
//! * **Verifier time.** Slightly faster up to 18, about 2x and 2.6x slower at 20 and 22. The one
//!   opening still evaluates three dense weight tables over the whole oracle; keeping the ring
//!   queries' eq structure would remove most of that.
//! * **Committed codewords.** About the same: 2x larger at 13, 1.25x at 16, 0.83x at 18, equal at
//!   20, 1.1x at 22.
//!
//! An earlier version of this section estimated these from components. It reported codewords a
//! quarter of the real size, and three separate openings (one per bit table and one for the mask
//! bank) that would make the proof larger than WHIR's at every size (about 1.4 MiB at 13 to 18).
//!
//! # Status
//!
//! | component | implementation | simulator theorem |
//! |---|---|---|
//! | masked integer round | [`crate::bitz_bridge::masked_round`] | `bitz_masked_round_abort_distance` |
//! | char-2 sumcheck mask | `dsig_binfield::zk_sumcheck` | `char2_masked_sumcheck_simulator_bijection`; closed forms against the cube: `maskPoly_cube_sum`, `maskPoly_round` |
//! | GKR layer masks | [`crate::bitz_gkr::prove_zk`] | `BitzZkGkrCompose.gkr_zk_composition` (all layers, from `BitzZkGkr.layer_mask_bijection` and the sumcheck bijection); the union bound over the per-layer bad events is prose, and the last mask needs the leaf reduction to open `R_d` at a point whose coordinate 1 differs from the leaf point's |
//! | leaf reduction with blinding cells | `bitz_bridge::zk_leaf` (called by `bitz_bridge::zk`) | `BitzZkLeaf.weighted_coordinate_keeps_zero_slice` (one weighted coordinate keeps its zero slice; the Rust test `blinding_and_padding_contents_are_free` is its instantiation at the leaf summand); `BitzZkLeaf.leaf_zk_simulator` (lanes and transcript, at fixed coins, assuming the honest prover `hcons`, with the two `R` values held fixed) |
//! | zero-knowledge BaseFold for `K`-valued oracles (mask oracle) | `dsig_binfield::zk_pcs` | `Dsig.Crypto.ZkBaseFold.basefold_simulator_bijection`, given \[Dia25, Lemma 4.4\] |
//! | hiding bit-table opening (lane blinding, packed oracle lifted to `K`) | `dsig_binfield::zk_bitpcs` | `Dsig.Crypto.ZkBitPcs.zk_bitpcs_simulator` |
//! | composed zero-knowledge bridge (one shared hiding opening) | `bitz_bridge::zk::commit_and_open_zk` / `verify_opening_zk` | after the integer round: `Dsig.Crypto.BitzZkBridge.bridge_zk_composition` and `mapRand_involutive` (fixed coins, ideal commitments, named hypotheses including \[Dia25, Lemma 4.4\] and the honest-prover couplings); `Dsig.Crypto.BitzZkHvzk.bridge_hvzk` composes the integer round with it (statistical HVZK in the sense of the module header: interactive, ideal commitments, no Fiat-Shamir, fixed good coins, \[Dia25, Lemma 4.4\] and the couplings assumed, the simulator's post-round state an argument). Rust, at fixed coins: `bitz_bridge::zk::tests::the_view_is_simulated_under_the_mask_maps` runs the same maps (every part of the view but the root and the opening's internals is equal, and the opening's queries agree on two messages), and the bucket test `zk_views_have_the_same_bucket_statistics` |
//!
//! # References
//!
//! * \[XZZPS19\] Xie, Zhang, Zhang, Papamanthou, Song. Libra: Succinct zero-knowledge proofs with
//!   optimal prover computation. CRYPTO 2019.
//! * \[CFS17\] Chiesa, Forbes, Spooner. A zero knowledge sumcheck and its applications. arXiv
//!   1704.02086.
//! * \[DP24\] Diamond, Posen. Polylogarithmic proofs for multilinears over binary towers. ePrint
//!   2024/504.
//! * \[Dia25\] Diamond. Zero-knowledge polynomial commitment in binary fields. ePrint 2025/1015.
//! * \[ZCF24\] Zeilberger, Chen, Fisch. BaseFold. CRYPTO 2024.
//! * \[Binius64\] Irreducible. Binius64 blueprint, §6.3 (zero-knowledge sumcheck machinery) and
//!   §7.2 (batched zero-knowledge BaseFold).
//! * \[Gru24\] Gruen. Some improvements for the PIOP for ZeroCheck. ePrint 2024/108.
//! * \[BitZ\] ePrint 2026/2141.
