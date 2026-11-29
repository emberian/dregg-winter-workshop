//! Design for an honest-verifier zero-knowledge BitZ bridge over `BinExt = GF(2^320)`.
//!
//! [`crate::bitz_bridge`] masks its published integers `(hat, R)` and nothing else. This module
//! records the construction that closes every remaining channel, component by component, with
//! the simulator of each and the theorem (Lean or paper) that justifies it. Components that are
//! implemented say where; the ones that are not are listed under *Status*. The bridge is not
//! HVZK until every row of the status table is closed.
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
//! `b = 1` half filled with uniform bits that no relation reads (every leaf weight carries the
//! factor `(1 + b)`, so `<u, bits>`, the column sums and the products are unchanged — the
//! relation is the same polynomial identity restricted to `b = 0`), and the sumcheck sums over
//! `b` too, so its final point has a uniform `b*` and
//! `T'~(r, b*) = (1 + b*) T~(r) + b* B~(r)` is uniform once `B~(r)` is. `B` holds bits, so
//! `B~(r)` is uniform exactly when the `2^v` values `eq(r, y)` span `K` over `GF(2)`: that is
//! Lemma S of §7, which is not proved, so this section is a design and not a result.
//!
//! The split of the hat-product leaf claim into `(data_half, blind_half)` is replaced by one
//! zero-knowledge sumcheck over the whole leaf space `(i, c, k, j, b)` whose final value needs
//! `T'~(i*, j*, b*)` and `M'~(i*_lo, k*, j*, b*)`; the correction leaves get their own
//! zero-knowledge sumcheck over `(t, k, j, c, b)` ending in a second mask-table claim.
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
//!   lane vector `s` must be revealed in full to form the tensor-algebra target. We hide it with
//!   the blinding cells of §3: at a claim point whose top coordinate `b*` is uniform,
//!   `s_u = (1 + b*) D_u + b* B~(u, z')` and the lanes `B~(u, z')` are independent and uniform as
//!   soon as `{eq(z', y)}_y` spans `K` over `GF(2)`. That span equals the span of the monomials
//!   `prod_{j in S} z'_j`, so it grows as `V_k = V_(k-1) + z'_k V_(k-1)`. For a subspace `V` of
//!   dimension `d` and uniform `r`, `V + rV != K` forces `r = c'/c` for nonzero `c, c'` in the
//!   annihilator of `V`, which has dimension `320 - d` (probability `<= 2^(320 - 2d)`, useful once `d > 160`), and the expected size of `V cap rV` is
//!   `<= 1 + 2^(2d - 320)` (count the pairs `(v, rv)`), so dimension doubles with overwhelming
//!   probability while `d <= 96`. §7 writes the bound out as Lemma S; it is not mechanised. The
//!   data table needs at least 10 variables above the 6 lane variables (log_n >= 16 after zero
//!   padding, with the padding variables summed by the leaf sumcheck).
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
//! Real view = masked round (Lean `bitz_masked_round_abort_distance`, distance
//! `(5 2^l2 + 5) 2^-80`) + per GKR layer the uniform triples and §1 transcripts + leaf
//! sumcheck transcripts with uniform final table values + the two hiding openings (simulated from
//! their targets). Expected total distance: `(5 2^l2 + 5) 2^-80 + O(log_n^2) 2^-320 +` the span
//! bound of §4. Expected cost against the non-zero-knowledge bridge: a GKR round still sends 3
//! evaluations except the last round of each layer (5), plus the mask sum and openings; the data
//! and mask tables double (blinding half), their codewords double again (pads), and each gets a
//! `K`-valued mask codeword (five `GF(2^64)` limbs per symbol against one for packed bits), so the
//! commitment work of a bit table grows by roughly an order of magnitude (an estimate for parts
//! that do not exist yet); proof size grows by the mask openings.
//!
//! Measured (laptop, 2 threads, `bitz_gkr::tests::zk_gkr_cost_at_bridge_shapes`, log_n = 13
//! shapes): hat products (batch 6, product 11) plain 15.4 KB / 22 ms prove / 0.1 ms verify,
//! zero-knowledge 22.0 KB plus a 442 KB mask opening (539 mask slots in a `2^12` oracle, 390
//! distinct queries at rate 1/4) / 80 ms / 8.3 ms; correction products (batch 3, product 14)
//! plain 17.1 KB / 22 ms / 0.1 ms, zero-knowledge 24.6 KB + 435 KB / 60 ms / 8.7 ms (one run,
//! shared machine). The mask opening dominates;
//! it is one opening shared by every masked component of a proof.
//!
//! # 7. What blocks the bit tables
//!
//! Both §3 (hiding a bit table's evaluation at the leaf point) and §4 (hiding the 64 ring-switch
//! lanes) reduce to one statement about uniform points:
//!
//! **Lemma S.** Let `r_1, ..., r_v` be independent and uniform in `K = GF(2^320)` and
//! `V_v = span_GF(2) { eq(r, y) : y in {0,1}^v } = span_GF(2) { prod_{j in S} r_j : S ⊆ [v] }`.
//! Then `Pr[V_v != K] <= 2^-127` for `v = 10`.
//!
//! Proof sketch, with `V = V_(k-1)` of size `2^d` and `V_k = V + r_k V`:
//! * `|V + rV| = |V|^2 / |V ∩ rV|` (additive subgroups), and `sum_(r != 0) (|V ∩ rV| - 1) =
//!   (|V| - 1)^2`, because every pair of nonzero `v, v'` names one `r = v' / v`. So the
//!   dimension doubles except with probability `<= 2^(2d - 320)`, and after 7 steps
//!   `d = 128` except with probability about `2^-192`. At step 8, Markov on the same sum gives
//!   `dim V_8 >= 192` except with probability `<= 2^-128`.
//! * `V + rV != K` iff some nonzero `a` lies in `V^⊥ ∩ r^-1 V^⊥` under the trace form, so
//!   `r = a' / a` with `a, a'` in `V^⊥` (size `2^(320 - d)`): probability `<= 2^(320 - 2d)`,
//!   which is `2^-64` for `d >= 192`. Steps 9 and 10 each fail independently with probability
//!   `<= 2^-64`, and `V_10 = K` as soon as `V_9 = K`.
//!
//! Mechanising this needs finite additive subgroups of `GF(2^320)` with their cardinalities, the
//! product formula, and a nondegenerate trace form. This project has no finite-field or
//! linear-algebra library (no Mathlib), and building one is outside this lane. **Neither §3 nor
//! §4 is built, and the bridge cannot be made HVZK here on top of a binary bit-table commitment.**
//!
//! Alternatives considered:
//! * **A fixed public blinding point.** If the blinding half were evaluated at a public point
//!   `zeta` whose `eq(zeta, .)` is checked once to span `K`, the lanes would be exactly uniform
//!   with no probability. But the leaf check needs the data half's own value: an evaluation at
//!   `zeta` is not tied to the random point by any challenge, so the prover chooses the blinding
//!   half to shift the opened value at will. That is unsound.
//! * **One-time pads from the mask oracle** \[Binius64, §7.1\]: send `s_u + k_u` with `k_u` in the
//!   `K`-valued mask oracle. The two ring-switch checks are `K`-linear in the lanes' column form
//!   (`sum_u eq(z_lo, u) s_u = v`) and in their row form (`sum_k alpha^k row_k(s)`) respectively,
//!   and the two forms are related by a `GF(2)`-linear transpose. Neither check is then a
//!   `K`-linear query on the keys: Binius64 discharges the transpose with an outer
//!   zero-knowledge R1CS proof (IronSpartan), which does not exist here.
//! * **Bits as `K` elements** in `dsig_binfield::zk_pcs`, with a booleanity zerocheck and
//!   `K`-valued blinding cells: deterministic hiding (a uniform `K` cell under a nonzero `eq`
//!   weight), so no Lemma S, and no ring switching. But it costs 40 bytes of oracle per bit
//!   before the rate, five times the `Fp61` route below, which is already HVZK.
//!
//! **The HVZK route that exists** for an `Ext5` claim on a bit vector is the `Fp61` WHIR ring
//! switch ([`crate::prove_ring_switch`], Libra-masked, with its own Lean simulator in
//! `Dsig.Crypto.HalfDimRingSwitch`). Against the (non-zero-knowledge) bridge, measured by
//! `examples/bench_bitz_vs_whir_seam` (laptop, 2 threads, one run):
//!
//! | log_n | route | committed codewords | prove | verify | proof |
//! |---|---|---|---|---|---|
//! | 13 | `Fp61` WHIR ring switch (HVZK) | 2560 KiB | 201 ms | 9.9 ms | 506 KiB |
//! | 13 | BitZ bridge (not HVZK) | 12 KiB | 52 ms | 3.1 ms | 61 KiB |
//! | 14 | `Fp61` WHIR ring switch (HVZK) | 3072 KiB | 221 ms | 9.2 ms | 516 KiB |
//! | 14 | BitZ bridge (not HVZK) | 24 KiB | 63 ms | 3.3 ms | 76 KiB |
//! | 16 | `Fp61` WHIR ring switch (HVZK) | 4096 KiB | 374 ms | 13.1 ms | 849 KiB |
//! | 16 | BitZ bridge (not HVZK) | 64 KiB | 140 ms | 4.7 ms | 149 KiB |
//!
//! A zero-knowledge bridge would add at least the `K`-valued mask opening (about 440 KB at the
//! log_n = 13 GKR shapes, §6) and the hiding bit-table openings. Its proof would then be about
//! as large as the WHIR route's. What it would keep is the commitment cost, which is two orders
//! of magnitude smaller.
//!
//! # Status
//!
//! | component | implementation | simulator theorem |
//! |---|---|---|
//! | masked integer round | [`crate::bitz_bridge::masked_round`] | `bitz_masked_round_abort_distance` |
//! | char-2 sumcheck mask | `dsig_binfield::zk_sumcheck` | `char2_masked_sumcheck_simulator_bijection`; closed forms against the cube: `maskPoly_cube_sum`, `maskPoly_round` |
//! | GKR layer masks | [`crate::bitz_gkr::prove_zk`] | `BitzZkGkrCompose.gkr_zk_composition` (all layers, from `BitzZkGkr.layer_mask_bijection` and the sumcheck bijection); the union bound over the per-layer bad events is prose, and the last mask needs the leaf reduction to open `R_d` away from `y*_0` |
//! | leaf reductions with blinding cells | not built | needs Lemma S (§7), not proved |
//! | zero-knowledge BaseFold for `K`-valued oracles (mask oracle) | `dsig_binfield::zk_pcs` | \[Dia25, Thm. 4.3\] (paper, not mechanised) |
//! | zero-knowledge BaseFold for the packed bit tables | not built | \[Dia25, Thm. 4.3\] (paper) |
//! | ring-switch lane blinding | not built | needs Lemma S (§7), not proved |
//! | composed zero-knowledge bridge | not built (blocked by the two rows above) | none |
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
