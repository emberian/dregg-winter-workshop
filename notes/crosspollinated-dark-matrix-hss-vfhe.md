# Traced-Axis Matrix-HSS (`TM-HSS`) and the Projected-State `Dark-GDN` Epoch

This is the one design note for `TM-HSS` and the `Dark-GDN` epoch: the ring, the encrypted contraction, the
3-custodian rounding and lift, the reverse-time adjoint epoch check, and the public epoch proof that would make
the whole thing verifiable by anyone. The audit of `2026/485` and the rounding falsifiers it rests on are in
[`high-speed-hss-ahmac-and-hybrid-fhe.md`](./high-speed-hss-ahmac-and-hybrid-fhe.md); the substrate algebra
(`B61Ext5`, inert `Φ_81`, the char-2 erratum, Symphony's seams) is in
[`algebraic-substrates-and-vfhe-folding.md`](./algebraic-substrates-and-vfhe-folding.md); the silicon datapath is
in [`routing-first-asic-fpga-architecture.md`](./routing-first-asic-fpga-architecture.md)
([`spikes/systolic_tile_wire_model.py`](../spikes/systolic_tile_wire_model.py),
[`spikes/tpu_matrix_fhe_roofline.py`](../spikes/tpu_matrix_fhe_roofline.py)).

Executable model and falsifier suite: [`spikes/traced_matrix_hss_projected_epoch.py`](../spikes/traced_matrix_hss_projected_epoch.py)
(`python3 spikes/traced_matrix_hss_projected_epoch.py`). Tags follow the README: `[Measured]` needs a file under
`validation/results/`, `[Modeled]` is a spike or cost model, `[Mechanized]` names a Lean theorem, `[Simulated]`
is a check the spike executes, and *reported* is a run whose output was not archived.

## Target

1. **The epoch running as three processes, archived.** The `validation/` cluster already runs the full
   `16 x 128 x 128` `Dark-GDN` step as three Landlock-confined `custodian_worker` processes: both encrypted
   `C_{127}^{(7)}` contractions, carry-extracted rounding, the Riesel-slice share lift, the Beaver dual-share
   update and the `T`-step adjoint sumcheck (`validation/src/custody.rs`, `validation/src/epoch.rs`,
   `validation/src/bin/run_scaling_suite.rs`, `gdn`). Its figures (`95.084 ms/step` p50 `pubk` at 16 threads,
   `119.080 ms/step` `shk` at 22) are *reported*: no result file yet. The target is
   `validation/results/validation_headline_<box>.json` from `HFHSS_CASES=headline python3 validation/measure.py`;
   see [`scaling-and-custody-validation.md`](./scaling-and-custody-validation.md).
2. **A public Symphony/WHIR epoch proof built from Lean-authored constraints.** Today the epoch is checked by
   the custodians' own adjoint sumcheck. The target is a prover that folds the `T` step-vector claims and the
   exact range lookups into one epoch-end opening (§3), whose constraint system is generated from the Lean
   statements of §2 rather than restated by hand, and whose relation is the machine-checked one. Nothing of
   this prover is built: the Ajtai stream, the fold and the `WhirPcs61 + D1b` opening exist as spike models and
   as constants in `benches/src/bin/bench_hfhss.rs` (`SYMPHONY_STREAM_AJTAI_MS`, `WHIR_LOGUP_EPOCH64_AMORT_MS`).
3. **Comparisons are to our own runs.** The reference points are the earlier single-server `dark_gdn_continual`
   prototype (threshold BFV with per-step state proofs, `66,504.11 ms/step` on an Apple M2 Max, ours but *reported*:
   not in this repository, never re-run, another machine), the in-process Bench 3 rows
   ([`benchmarks-and-rtl-synthesis.md`](./benchmarks-and-rtl-synthesis.md) §3) and the three-process rows. Model
   rows are compared with the model, never presented as a measured speedup.

## Status

| Piece | Built | Checked by |
|---|---|---|
| `C_{127}^{(7)}` `TM-HSS` contraction, `N_sec = 4,608`, `q = 2^27 · p61` | `validation/src/custody.rs` (`connector`, `contract`), `validation/src/matrix.rs`; three-process run *reported* | `[Mechanized]` `traceMul_eq_matmul_transpose`, `traced_axis_hss_commutes`, `first_axis_hss_counterexample` (`lean/Hfhss/TracedMatrixHss.lean`) |
| Reversed-column `M1` alternative | `validation/` `matrix m1` case; spike Suite 2 | `[Mechanized]` `reversed_col_dual_readout`, `reversed_col_rank1_update` |
| Carry-extracted rounding (`2026/1058`, `Po2`) | `dkop27_round_to_p61` (`benches/src/lib.rs`); per-worker `extract` in `validation/src/custody.rs` | `[Mechanized]` `damgard_divisible_modulus_carry_rounding`, `readout_exact`, `readout_d128`, `readout_d256` |
| Riesel-61 7-bit top-slice share lift | `lift_round1_vec`, `lift_round2_vec`, `lift_finish_vec` (`validation/src/custody.rs`) | `[Mechanized]` `lift_exact`, `lift_carry_exact`, controls `rejects_lift_high_edge`, `rejects_lift_low_edge` (`lean/Hfhss/ValidationLiftAndRounding.lean`) |
| Dealerless epoch correlations | `validation/src/silent.rs` over `dark_pcg_custody::silent_pcg` | unit tests in `validation/src/silent.rs` |
| Reverse-time adjoint epoch check | `adjoint_sumcheck` (`validation/src/epoch.rs`), run by the three workers (`ADJOINT`) | `[Mechanized]` `adjoint_projected_gdn_identity`, `adjoint_rank1_probe_matvec_step` (`lean/Hfhss/CarryRoundingAndFolding.lean`), `adjoint_epoch_soundness_random_vec`, `adjoint_epoch_soundness_vandermonde` (`lean/Hfhss/DeepSoundness.lean`) |
| Streaming Ajtai commitment, Symphony fold, `WhirPcs61 + D1b` LogUp | not built | `[Modeled]` only; the `Hole B` forgery it must close is `[Mechanized]` `symphony_approx_slack_forgery` |
| Systolic `Riesel-61` tile | RTL in `rtl/` | `[Modeled]` cost; see the routing-first note |

## Summary

Each earlier track attacked one bottleneck of 3-custodian verifiable encrypted continual learning (`Dark-GDN`
on `Qwen3.5-0.8B`, `16` heads $\times 128 \times 128 = 262,144$ fast weights):
- **Epoch-folded `Symphony` $\times$ `HoistedB61`** ([`algebraic-substrates-and-vfhe-folding.md`](./algebraic-substrates-and-vfhe-folding.md)) removes the `96` per-step LDE/Merkle $R_{\mathrm{PD}}$ openings of the earlier single-server prototype. `[Modeled]` at `1,117 ms/step` ($T=64$) and `989 ms/step` ($T=256$), `9.97` / `2.49 KiB/step`. The model leaves a `~1 s/step` floor because threshold BFV still decrypts `32` full-ring ($N=8192$, 3-limb) ciphertexts (`786,432` scalars/step), encrypts `240` RLWE masks (`520 ms/step` modeled) and Ajtai-commits `52.4M` 5-bit nibbles/step (`280 ms/step` modeled).
- **Matrix-HSS + `2026/1058` rounding** (§1.3–1.5 here; the falsifiers in [`high-speed-hss-ahmac-and-hybrid-fhe.md`](./high-speed-hss-ahmac-and-hybrid-fhe.md)) removes the $N=8192$ full-ring crossings and brings $\log_2 q$ to `88–89` bits with no rounding-cliff leakage, while still using 1D $N=8192/16384$ NTTs (`M1`) or NTT-domain module GEMMs (`M2`), and leaves public ZK over $T$ intermediate $128 \times 128$ matrices open.

This note joins them, with **Jaehyung Kim's tensor-encoded alternating HSS** (`2026/1569`) and **Li–Xing–Yao–Yuan's silent Ring-LPN PCGs over Galois rings** (`2025/1223`), into one construction:

1. **Traced-axis bivariate matrix-HSS (`TM-HSS`, §1):** Over $R'_q = \mathcal{O}_{W,q}[X, Y]/(X^n+1, Y^{n_Y}+1)$ where $\mathcal{O}_W$ is an **odd-conductor subring** ($\gcd(2 n_Y, \mathrm{cond}(\mathcal{O}_W)) = 1$: the index-7 Gaussian-period subring $C_{127}^{(7)}$ of degree $18$ at $n_Y = 256$, $N_{\mathrm{sec}} = 4,608$, or $\Phi_{51}(W)$ of degree $32$ at $n_Y = 128$, $N_{\mathrm{sec}} = 4,096$, which avoids the power-of-two $W^\kappa+1$ subring-splitting trap `Falsifier T3`) and Gentry–Lee's normalized trace contraction $(u \circledast v)(X, Y) = \frac{1}{n_Y}\operatorname{Tr}_Z(u(X, Z) v(Y^{-1}, Z^{-1}))$ (**plain integer matrix multiplication $U \widehat{V}^\top$, `0` NTTs**), placing the RLWE secret on the *first* axis $s(X)$ fails ($((s(X)u)\circledast v) \neq u\circledast(s(X)v)$, `Falsifier T0`). Placing it on the **second (traced) axis** $s(Y, W)$ gives an exact commutation and secret-restoration law (`Theorem 1.1`):
   $$\bigl(s(Y)\cdot u(X,Y)\bigr)\circledast v(X,Y) = u(X,Y)\circledast\bigl(s(Y^{-1})\cdot v(X,Y)\bigr), \qquad u(X,Y)\circledast\bigl(s(X^{-1})\cdot v(X,Y)\bigr) = s(Y)\cdot(u\circledast v)(X,Y).$$
   Chained matrix multiplication takes **`4` pure $\mathbb{Z}_q$ GEMMs (`2` MatVecs at vector crossings)** with **standard uniform ternary secrets**, **no `560 MiB` `Switch_big` relinearization keys**, and a **0-op pointer-swap transpose** $\tau: X \leftrightarrow Y$, restored either by **1 PRG-seeded 2D RLWE key-switch sample** (`Path A`, under explicit `Cross-Axis KDM-RLWE`) or **0 key-switches** via a Kim `2026/1569`-style alternating two-axis contraction $\circledast_X$ (`Path B`). With `2026/1058` `Po2` carry-extracted rounding, a **Riesel-61 7-bit top-slice 3-party lift** $[m]_{p_{61}} \to [m]_q$, and `2025/1223` silent PCGs (`0.85 KiB/step` seed, `0.64 ms` offline, `[Modeled]`), the semi-honest 3-custodian online crossing drops from `786,432` scalars/step to `4,096` roundings + `2,048` residual lifts (`84.0 KiB/step` wire `[Modeled]`, with gates $\alpha_t, \beta_t, k_t, q_t$ public/committed).
2. **Projected-state `Dark-GDN` adjoint epoch verifier (§2):** Instead of committing $T$ intermediate $128 \times 128$ matrices $S_1, \dots, S_T$ (`1.05M` scalars/head), custodians commit **only** $(S_0, S_T)$ and the step vectors $\{(\alpha_t, \beta_t, k_t, v_t, p_t, u_t, q_t, y_t)\}_{t=1}^T$ (`128×` fewer state scalars). Over `B61Ext5` ($|E| \approx 2^{304.94}$), a forward $O(T d)$ projected scan checks $S_T$, and a **rank-1 reverse-time adjoint vector scan** (`Theorem 2.1`, $a_{t-1} = \lambda_{t-1} q_{t-1} + \mu_t k_t + \alpha_t a_t$) checks $p_t = S_{t-1}^\top k_t$ and $y_t = S_t^\top q_t$ for **every** $t$ in $O(d^2 + T d)$ operations (`< 2^{-297}` soundness error; `Falsifiers P1–P4` rejected, including adaptive re-propagation). Per-step elementwise matrix rounding injects a full-rank remainder $R_t$ (`Falsifier P5`), and the readout dot product wraps at chunk length $C = 8$ on single-limb `p61` (`Falsifier P6`); exact deferred-denominator sub-chunking (`C = 6` on 2-word `q = 2^{64} p61`, `C = 16` on 2-limb CRT, full-epoch WY) closes both.
3. **Public epoch proof (§3):** streaming Ajtai commitment of the step vectors, a Symphony fold of all $T$ claims, and one `WhirPcs61 + D1b` epoch opening. This is the unbuilt part, and the model prices it (§3) so the build has numbers to beat.

---

## 1. Traced-Axis Bivariate Matrix-HSS (`TM-HSS`), Its Alternatives `M1` and `M2`, and Kim `2026/1569`

### 1.1 Why First-Axis Secrets Fail and Traced-Axis Secrets Commute (`Falsifier T0` & `Theorem 1.1`)

Let $R'_q = \mathcal{O}_{W,q}[X, Y] / (X^n + 1, Y^{n_Y} + 1)$, where $\mathcal{O}_{W,q} = \mathbb{Z}_q$ when $n_Y \ge 4096$, or $\mathcal{O}_{W}$ is an **odd-conductor cyclotomic/Gaussian-period subring** ($\gcd(2 n_Y, \mathrm{cond}(\mathcal{O}_W)) = 1$)—specifically $\mathcal{O}_M = C_{127}^{(7)} = \mathbb{Z}[\zeta_{127}]^{H_7}$ ($\deg_W = 18$, prime conductor $127$) with $n_Y = 256$ ($N_{\mathrm{sec}} = 18 \cdot 256 = \mathbf{4,608}$), $C_{127}^{(3)}$ ($\deg_W = 42$, $n_Y = 128$, $N_{\mathrm{sec}} = \mathbf{5,376}$), or $\mathbb{Z}[W]/(\Phi_{51}(W))$ ($\deg_W = \varphi(51) = 32$, odd conductor $51$, $n_Y = 128$, $N_{\mathrm{sec}} = \mathbf{4,096}$). *(Cryptanalytic trap caught in `Falsifier T3`: never choose power-of-two $W^\kappa + 1$ alongside $Y^n + 1$, because $\gcd(2\kappa, 2n) = 2\kappa \neq 1$ induces norm-preserving public ring projections $W \mapsto Y^{(n/\kappa)(2r+1)}$ splitting $R_{\mathrm{sec}}$ into $\kappa$ degree-$n$ RLWE instances! Coprime odd conductors ensure $\mathbb{Z}[\zeta_{2n_Y}] \otimes_{\mathbb{Z}} \mathcal{O}_W$ is the full ring of integers of a single irreducible number field.)* Following Gentry–Lee (`2025/1935` §§3.2, 3.4), lift $u, v \in R'_q$ into $R''_q = \mathcal{O}_{W,q}[X, Y, Z]/(X^n+1, Y^{n_Y}+1, Z^{n_Y}+1)$ and define normalized trace contraction:
$$(u \circledast v)(X, Y) \;:=\; \frac{1}{n}\operatorname{Tr}_Z\bigl(u(X, Z) \cdot v(Y^{-1}, Z^{-1})\bigr) \;=\; \operatorname{coeff}_{Z^0}\!\bigl(u(X, Z) \cdot v(Y^{-1}, Z^{-1})\bigr).$$

**Two immediate structural properties (`Suite 1` of [`traced_matrix_hss_projected_epoch.py`](../spikes/traced_matrix_hss_projected_epoch.py)):**
1. **Division-Free over Arbitrary Composite $q$ & Pure `0`-NTT GEMM:** Because $\frac{1}{n}\operatorname{Tr}_Z$ on the power basis is identically the $Z^0$-coefficient extractor $\operatorname{coeff}_{Z^0}$, $u \circledast v$ is well-defined over $\mathbb{Z}$ and for **even-factor composite moduli** $q = 2^k \cdot p_{61}$ where $\gcd(n, q) \neq 1$. Moreover, for $0 \le k, \ell < n$, $Z^{k - \ell}$ contributes to $Z^0 \bmod (Z^n+1)$ iff $k = \ell$ (with sign $+1$). Encoding right-hand matrix $B \in \mathbb{Z}^{n \times n}$ via row-conjugation $\tilde{v}_B(X, Y) = \sum_{j,k=0}^{n-1} B_{j,k} X^{-j} Y^k$ (`0` muls; row $0$ fixed, rows $1..n-1$ reversed and negated) yields:
   $$(u_A \circledast \tilde{v}_B)(X, Y) \;=\; \sum_{i, j=0}^{n-1} \left(\sum_{k=0}^{n-1} A_{i,k} B_{j,k}\right) X^i Y^j \;=\; u_{A B^\top}(X, Y)$$
   — a **single plain $n \times n$ integer matrix multiplication over $\mathbb{Z}_q$ with zero NTTs** (`[Mechanized]` over $\mathbb{Z}$: `traceMul_eq_matmul_transpose`).
2. **Why Gentry–Lee's First-Axis Secret Placement Fails in HSS (`Falsifier T0`, `[Simulated]`):** In `2025/1935`, the secret key lives on the first variable $s(X)$ (or $s(X, W)$). Substituting $(X \mapsto Y^{-1}, Y \mapsto Z^{-1})$ in the right operand sends $s(X) \mapsto s(Y^{-1})$, so:
   $$\bigl(s(X) \cdot u(X,Y)\bigr) \circledast v(X,Y) = s(X)(u \circledast v) \;\neq\; s(Y^{-1})(u \circledast v) = u(X,Y) \circledast \bigl(s(X) \cdot v(X,Y)\bigr).$$
   In `2025/1935`, this mismatch creates a degree-2 bivariate secret $s(X) s(Y^{-1})$ that forces **two `Switch_big` relinearizations** (`560 MiB` evaluation keys and 3D NTTs). In BKS-style HSS, it prevents $\langle s(X) u \rangle$ from cancelling the RLWE mask $a_0$ of an encrypted right operand altogether.

**Theorem 1.1 (Traced-Axis Secret Transfer & Closed-Loop Restoration, `[Simulated]`; `(T1a)` over $\mathbb{Z}$ with a negacyclic traced axis is `[Mechanized]` `traced_axis_hss_commutes`, and the first-axis failure is `first_axis_hss_counterexample`).** *Place the secret polynomial on the **second (traced) axis** $\sigma' = s(Y) \in R_{0,q}[Y]/(Y^n + 1)$. Then for all $u, v \in R'_q$:*
$$\begin{aligned}
\text{(T1a) Traced-Axis Transfer:} \qquad & \bigl(s(Y) \cdot u(X, Y)\bigr) \circledast v(X, Y) \;=\; u(X, Y) \circledast \bigl(s(Y^{-1}) \cdot v(X, Y)\bigr), \\
\text{(T1b) Left Untraced Pull-Out:} \qquad & \bigl(s(X^{-1}) \cdot u(X, Y)\bigr) \circledast v(X, Y) \;=\; s(X^{-1}) \cdot \bigl(u(X, Y) \circledast v(X, Y)\bigr), \\
\text{(T1c) Right-to-Traced Restoration:} \qquad & u(X, Y) \circledast \bigl(s(X^{-1}) \cdot v(X, Y)\bigr) \;=\; s(Y) \cdot \bigl(u(X, Y) \circledast v(X, Y)\bigr).
\end{aligned}$$

*Proof.* Under $u(X, Y) \mapsto u(X, Z)$ and $v(X, Y) \mapsto v(Y^{-1}, Z^{-1})$ inside commutative $R''_q$:
- In `(T1a)`, $(s(Y)u)(X, Z) = s(Z) u(X, Z)$, while $(s(Y^{-1}) v)(Y^{-1}, Z^{-1}) = s((Z^{-1})^{-1}) v(Y^{-1}, Z^{-1}) = s(Z) v(Y^{-1}, Z^{-1})$. Both sides take $\operatorname{coeff}_{Z^0}$ of the identical polynomial $s(Z) u(X, Z) v(Y^{-1}, Z^{-1}) \in R''_q$.
- In `(T1b)`, $s(X^{-1})$ has zero $Z$-degree and pulls outside $\operatorname{coeff}_{Z^0}$.
- In `(T1c)`, substituting $X \mapsto Y^{-1}$ into $s(X^{-1}) v(X, Y)$ maps $s(X^{-1}) \mapsto s((Y^{-1})^{-1}) = s(Y)$, which has zero $Z$-degree and pulls outside $\operatorname{coeff}_{Z^0}$ directly onto the **traced-axis secret $s(Y)$**! $\square$

### 1.2 Closed-Loop `TM-HSS` Multiplication & Two Exact Transpose Modes

Theorem 1.1 yields a self-restoring `Type-Y` memory invariant $\langle (1, s(Y)) \cdot u(X, Y) \rangle = (\langle u \rangle, \langle s(Y) u \rangle)$ over $R'_{p_{61}}$ with **uniform ternary secrets** $s \leftarrow \{-1, 0, 1\}^{N_{\mathrm{sec}}}$ (zero entropic zero-padding):

- **`TM-HSS.Encrypt(B)`:** Let $\tilde{v} = \tilde{v}_B(X, Y)$. Encrypt $\Delta \tilde{v}$ and $\Delta s(X^{-1}) \tilde{v}$ under RLWE secret $s(Y^{-1})$ as $\mathrm{ct}(B) = ((b_0, a_0), (b_1, a_1)) \in (R'_q)^{2 \times 2}$ satisfying $b_0 + s(Y^{-1}) a_0 \equiv \Delta \tilde{v} + e_0 \pmod q$ and $b_1 + s(Y^{-1}) a_1 \equiv \Delta s(X^{-1}) \tilde{v} + e_1 \pmod q$. *(At an MPC vector crossing $p_t = S_{t-1}^\top k_t$ where custodians only need additive shares $\langle p_t \rangle$ and $k_t$ occupies row `0` of $\tilde{v}$, $\mathrm{ct}_1$ is omitted and $(b_0, a_0)$ has single-row support—reducing evaluation from `4` $d \times d$ GEMMs to **`2` $d \times d$ MatVecs**!)*
- **`TM-HSS.Mult` (`4` $\mathbb{Z}_q$ GEMMs, `0` NTTs, `0` `Switch_big`):** Given custodian $c$'s share $(t_{c,0}, t_{c,1})$, each custodian locally computes $w_{c,m} = t_{c,0} \circledast b_m + t_{c,1} \circledast a_m \bmod q$ ($m \in \{0, 1\}$). By `(T1a)` and `(T1c)`, $\sum_c w_{c,0} \equiv \Delta(u \circledast \tilde{v}) + u \circledast e_0$ and $\sum_c w_{c,1} \equiv \Delta \cdot s(Y)(u \circledast \tilde{v}) + u \circledast e_1 \pmod q$. Running zero-oracle `2026/1058` 1-round `Po2` carry-extracted rounding ($r \in [0, \Delta/2), b \in \{0, 1\}$, `z_top = c_top XOR b`) produces $\mathbb{F}_{p_{61}}$ shares; to chain into a subsequent `TM-HSS.Mult` without 3-party mod-$p_{61}$ wrap (`Falsifier R_lift`), custodians execute a **zero-oracle Riesel-61 7-bit top-slice correlated lift** (`516 * (y_i >> 54)` over $2^{16} \cdot \Delta$, or zero-round centered lift in 2-of-2 BKS), verified bit-exact across a depth-3 3-custodian chain in `Suite 1` with zero trusted-party reconstruction.
- **Explicit Security Assumptions & Threat Model (`Cross-Axis KDM-RLWE`, Semi-Honest MPC + Public ZK, Gate Visibility):**
  1. **Cross-Axis KDM-RLWE (`Assumption KDM-2D`):** Both `TM-HSS.Encrypt`'s $\mathrm{ct}_1$ ($\Delta s(X^{-1}) \tilde{v}$ under $s(Y^{-1})$), `Path B`'s connector, and `Path A`'s 2D key-switch sample encrypt coefficient/axis-transposed linear images of $s$ under $s$. Because $s_j$ is not a single-axis ring multiple of $s(X)$, standard BKS anti-circulant reparameterization does not reduce unbounded reuse to plain RLWE: bounded-depth pipelines eliminate circularity unconditionally via a leveled key chain $s_\ell \to s_{\ell+1}$, whereas unbounded continual learning assumes `Cross-Axis KDM-RLWE` (analogous to circular security in FHE bootstrapping).
  2. **Semi-Honest Confidentiality + Public Epoch ZK Integrity:** The 3-custodian `Po2` rounding and Riesel-slice lift provide information-theoretic privacy against up to 2 semi-honest colluding custodians (`3-of-3` additive sharing), while the public `Symphony` + Rank-1 Adjoint SNARK proves execution integrity of committed boundary states and step vectors; upgrading the MPC crossings themselves to active dishonest-majority abort requires attaching SPDZ/aHMAC MAC shares to opened masks.
  3. **Public vs. Encrypted Recurrence Gates:** The `4,096`-rounding + `2,048`-lift scalar count applies when recurrence gates and keys $(\alpha_t, \beta_t, k_t, q_t)$ are public/committed to the verifier while fast-weight states $S_t$, values $v_t$, predictions $p_t$, residuals $u_t$, and readouts $y_t$ remain secret-shared; encrypting scalar gate $\alpha_t$ per head adds $16$ ciphertext-share scalar-matrix products (`16 d^2` MACs + boundary/sub-chunk rescale).

**Auditing Local Transpose $\tau: X \leftrightarrow Y$ (`Falsifier T2` + `Path A` vs. `Path B`):**
Applying the `0`-op local matrix transpose $\tau(u)(X, Y) = u(Y, X)$ to both share components maps:
$$\tau\bigl(\langle u(X, Y) \rangle,\; \langle s(Y) u(X, Y) \rangle\bigr) \;=\; \bigl(\langle u(Y, X) \rangle,\; \langle s(X) \cdot u(Y, X) \rangle\bigr) \quad (\text{`Type-X` share!}).$$
Feeding this `Type-X` share naively into $\circledast$ fails identically (`Falsifier T2`, `[Simulated]`) because the secret moved from $s(Y)$ to $s(X)$. Inspired by **Kim `2026/1569`** (§§3.1–3.3, contrasting addition-closed paired encodings against a single-encoding alternating fast path), we construct and verify **both** exact transpose modes:
- **Path A — Addition-Closed PRG-Seeded 2D Key-Switch (`KS_{X -> Y}`, + `Falsifier T2b`):** Because $\langle u^\top \rangle$ is *already* noiseless in `t_{c,0}`, only the second share component $\langle s(X) u^\top \rangle$ needs conversion! *(Cryptanalytic trap caught in `Falsifier T2b`: choosing a **1D** mask $a_{\mathrm{ks}}(X) \in R_{X,q}$ leaves $Y^1 \dots Y^{n-1}$ unmasked because $s(X) a_{\mathrm{ks}}(X)$ has zero $Y$-degree, leaking $s[1 \dots n-1]$ directly via $\lfloor b_{\mathrm{ks}, 0, j}/\Delta \rceil$!)* Sampling a **full-2D PRG-seeded mask** $a_{\mathrm{ks}}(X, Y) \leftarrow R'_q$ (`32 B` seed) with $b_{\mathrm{ks}}(X,Y) + s(X) a_{\mathrm{ks}}(X,Y) \equiv \Delta s(Y) + e_{\mathrm{ks}}(X,Y) \pmod q$ makes every $Y^j$ column an independent standard RLWE encryption under $s(X)$ at the **identical `~180–360 KiB` key size** (`>1,500×` smaller than `Switch_big`), restoring `Type-Y` $\langle s(Y) u^\top \rangle$ via commutative multiplication in $R'_q$ (`[Simulated]`).
- **Path B — Kim `2026/1569` Alternating Two-Axis Fast Path (`0` Key-Switches, `0` NTTs):** Define the complementary first-axis trace $(w \circledast_X v)(X, Y) := \operatorname{coeff}_{Z^0}(w(Z, X) v(Z^{-1}, Y^{-1}))$ (plain GEMM $W^\top \widehat{V}_Y$). Exactly mirroring `(T1a)` and `(T1c)`, $((s(X) w) \circledast_X v) = w \circledast_X (s(X^{-1}) v)$ and $w \circledast_X (s(Y^{-1}) v) = \mathbf{s(Y)(w \circledast_X v)}$. Thus a transposed `Type-X` share $(\langle A^\top \rangle, \langle s(X) A^\top \rangle)$ contracts directly against a connector ciphertext under $s(X^{-1})$ and **lands back in `Type-Y` $(\langle A B \rangle, \langle s(Y)(A B) \rangle)$ with zero key-switching keys and zero NTTs** (`[Simulated]`).


### 1.3 Univariate Alternatives: the Share-Side Projection Fallacy (`Falsifier M0`)

This section and the next two were moved here from [`high-speed-hss-ahmac-and-hybrid-fhe.md`](./high-speed-hss-ahmac-and-hybrid-fhe.md), so that the matrix-HSS design lives in one note. The identities are checked in [`spikes/matrix_hss_rounding_proto.py`](../spikes/matrix_hss_rounding_proto.py) (`[Simulated]`). The CPU timings below come from an earlier run that was not archived and that the spike does not print, so they are *reported*. Both sides of each ratio are our own implementations, and re-running them into `validation/results/` is part of the `matrix` sweep target.

In `2026/485`, multiplying two $T$-slot vectors produces $T^2$ cross-terms, of which $T^2 - T$ are discarded via $\log_2 T$ trace automorphisms. For dense linear algebra ($y = W x$ or $C = A B$), **those $d^2$ cross-terms are the desired matrix product**. A tempting shortcut is to multiply polynomial-encoded $W(X)$ and $\tilde{x}(X)$ in 1D $R = \mathbb{Z}[X]/(X^n+1)$ via a single `HSS.Mult` to obtain $\langle \mathbf{s}(X) \cdot z(X) \rangle = (\langle z(X) \rangle, \langle s(X) z(X) \rangle)$, and then locally extract the $d$ target coefficients $(W x)_i$ from both components to chain into a second matrix multiplication.

**Why Naive Chaining Fails (`[Simulated]` in `Falsifier M0`):**
While the *first* component $\langle z(X) \rangle$ has no $s(X)$ factor—so **terminal output reconstruction or MPC-crossing reads extract $(W x)_i$ in zero automorphisms**—the *second* component holds shares of the negacyclic convolution:
$$\mathrm{coeff}_m\bigl(s(X) \cdot z(X)\bigr) = \sum_{u + v \equiv m \pmod n} (\pm 1) \cdot s_u \cdot z_v.$$
Whenever $s(X)$ has degree $> 0$, non-zero off-diagonal "garbage" coefficients $z_v$ ($v \not\equiv 0 \pmod d$) convolve with $s_u$ ($u \neq 0$) and pollute $\mathrm{coeff}_m(s \cdot z)$ at every index $m$. Thus $\Pi_{\text{local}}(\langle s \cdot z \rangle) \neq \langle s \cdot \Pi_{\text{local}}(z) \rangle$.

Below we construct **two exact algebraic solutions** (`M1` and `M2`) that preserve all $d^2$ cross-terms without falling into this trap.

### 1.4 Construction `M1`: 1D Reversed-Column Matrix-HSS & Zero-Automorphism `Dark-GDN` State Engine

Let $d^2 + d \le n$ (or $2 d^2 \le n$ when transpose reads are also required; e.g., $d = 64, n = 8192$ or $16384$; or $d = 128$ `Gated DeltaNet` head state in 2 blocks at $n = 16384$). Define the **reversed-column matrix polynomial** over $R = \mathbb{Z}[X]/(X^n + 1)$:
$$\widehat{E}_W(X) := \sum_{i=0}^{d-1} \sum_{j=0}^{d-1} W_{i,j} X^{(i + 1)d - j} \qquad (\text{supported on degrees } \{1, 2, \dots, d^2\}).$$

Three exact polynomial identities hold simultaneously on this single representation (`Suite 2` of [`matrix_hss_rounding_proto.py`](../spikes/matrix_hss_rounding_proto.py); `[Mechanized]` over $\mathbb{Z}$ as `reversed_col_forward_readout`, `reversed_col_transpose_readout`, `reversed_col_dual_readout` and `reversed_col_rank1_update` in `lean/Hfhss/TracedMatrixHss.lean`, whose transpose encoding places $(W^\top q)_j$ at exponent $d^2 + d - j$):

1. **Forward Matrix-Vector Product ($y = W x$):** Pair $\widehat{E}_W(X)$ with standard `Type A` $E_{\mathbf{x}}^A(X) = \sum_{j'=0}^{d-1} x_{j'} X^{j'}$ (**zero `ConvAB` key-switch needed!**):
   $$\widehat{E}_W(X) \cdot E_{\mathbf{x}}^A(X) = \sum_{i=0}^{d-1} \sum_{j, j'=0}^{d-1} W_{i,j} x_{j'} X^{(i+1)d + (j' - j)}.$$
   Since $-(d-1) \le j' - j \le d-1$, the exponent is a multiple of $d$ iff $j' = j$, placing $(W x)_i = \sum_{j=0}^{d-1} W_{i,j} x_j$ **exact and uncollided** at $X^{(i+1)d}$:
   - **At an MPC Crossing / Terminal Read:** Custodians run **1 `HSS.Mult`** (`0.42 ms` CPU at $n=8192$) and read off $\langle z \rangle_b[(i+1)d]$ directly—**`0` automorphisms, `0` ring-switches, `0` entropic secret constraints, and `0` full-ring `E2S` wire**.
   - **Chained Non-Terminal Multi-Layer MatVec ($W_2 (W_1 x)$):** Custodians run **1 `HSS.Mult`** (instead of $w = d$ `HSS.Mult`s in `2026/485`!), apply `ClearCoeff_d` ($\log_2 d$ key-switches) to isolate $X^d E_{W_1 x}^C(X)$, multiply both shares locally by the ring unit $X^{-d} = -X^{n-d} \in R$ (**`0` key-switches!**), and apply `ConvCA` (`1` key-switch) to land in $\langle \mathbf{s} \cdot E_{W_1 x}^A \rangle$. At $d = 64, n = 16384$, this cuts $64 \times 64$ chained MatVec runtime from **`68.07 ms` (`2026/485` $w=64$ SIMD) to `5.16 ms` (`13.19×` faster)** while shrinking the encrypted matrix from **`64` ciphertexts to `1` ciphertext (`64×` smaller)**!

2. **Zero-Transpose-Key Dual Read ($y^\top = W^\top q$ on the Identical State Share!):** Encode $q \in \mathbb{Z}^d$ as $Q_{\text{row}}(X) := \sum_{i'=0}^{d-1} q_{i'} X^{(d - 1 - i')d}$ ($2 d^2 \le n$). In $\widehat{E}_W(X) \cdot Q_{\text{row}}(X)$, the exponent is $(d + i - i')d - j$. Setting $(d + i - i')d - j = d^2 - j^*$ ($0 \le j^* < d$) forces $(i - i')d = j - j^* \in [-(d-1), d-1]$, hence $i = i'$ and $j = j^*$:
   $$\mathrm{coeff}_{d^2 - j}\!\left(\widehat{E}_W(X) \cdot Q_{\text{row}}(X)\right) = \sum_{i=0}^{d-1} W_{i,j} q_i = (W^\top q)_j \qquad \forall j \in [0, d).$$
   Both $W x$ and $W^\top q$ are read from the **unchanged** share $\langle \mathbf{s} \cdot \widehat{E}_W \rangle$ with **zero transpose automorphisms**.

3. **Collision-Free Rank-1 Outer Product ($k u^\top$) & In-Place `Gated DeltaNet` Recurrence:** Encode $\beta_t k_t \in \mathbb{Z}^d$ as $P_{\beta k}(X) = \sum_{i=0}^{d-1} (\beta_t k_{t,i}) X^{i d + 1}$ and $u_t \in \mathbb{Z}^d$ as $P_u(X) = \sum_{j=0}^{d-1} u_{t,j} X^{d - 1 - j}$. Their polynomial product over $R$ is **identically** the reversed-column matrix encoding of $\beta_t k_t u_t^\top$:
   $$P_{\beta k}(X) \cdot P_u(X) = \sum_{i=0}^{d-1} \sum_{j=0}^{d-1} (\beta_t k_{t,i} u_{t,j}) X^{(i d + 1) + (d - 1 - j)} = \widehat{E}_{\beta_t k_t u_t^\top}(X).$$
   **Every single cross-term is a valid matrix entry—there are zero garbage coefficients, zero `ClearCoeff` automorphisms, and zero `ConvCA` ring-switches!** Consequently, the full `Gated DeltaNet` state transition $S_t = \alpha_t S_{t-1} + \beta_t k_t u_t^\top$ executes in-place over authenticated memory shares $\langle \mathbf{s} \cdot \widehat{E}_{S_t} \rangle$ in **2 `HSS.Mult` calls** (`decay` + `outer`) without ever running `E2S` or `S2E` on the $d \times d$ state matrix (verified bit-exact across 5 stateful turns including $\alpha_t = 0$ reset in `Suite 2`).

### 1.5 Construction `M2`: Subring-Secret Free Projections & Hoisted Module-GEMM Matrix-`aHMAC`

To support **arbitrary non-terminal matrix-matrix multiplication** $C = A \cdot B$ ($A, B \in R_0^{d \times d}$) with **zero `O(log n)` trace automorphisms and zero entropic secret zero-padding**, we combine `BKS19`/`ILL25a` with Gentry–Lee's subring/indeterminate separation (`2025/1935` §§3.2, 3.4):

- **Subring-Secret Free Coset Projection (`M2a`):** Inside a single cyclotomic ring $R = \mathbb{Z}[W]/(W^n + 1)$ with $n = n_0 d$, sample the secret key from the exact subring $s \in R_0 := \mathbb{Z}[W^d]/(W^n + 1) \cong \mathbb{Z}[X]/(X^{n_0} + 1)$ (with **full ternary entropy** across all $n_0$ coordinates of $R_0$!). Any $a(W) s(W^d) + e(W) \in R_q$ decomposes into $d$ standard RLWE samples over $R_{0,q}$ (standard worst-case ideal-lattice security at dimension $n_0$). Crucially, writing $z(W) = \sum_{u=0}^{d-1} z_u(W^d) W^u$,
  $$s(W^d) \cdot z(W) = \sum_{u=0}^{d-1} \bigl(s(W^d) \cdot z_u(W^d)\bigr) W^u \pmod{W^n + 1},$$
  because reducing $W^n \mapsto -1$ preserves exponents modulo $d$ ($d \mid n$). Every mod-$d$ coset projection $\Pi_{u^*}$ (`ClearCoeff_d`) and $W$-shift commutes **identically** with $s(W^d)$ on local shares in **zero key-switches**!

- **Hoisted Module-GEMM Matrix-`aHMAC` (`M2b`):** Let $s(X) \in R_0 = \mathbb{Z}[X]/(X^{n_0} + 1)$ ($n_0 = 8192$) and represent batched $d \times d$ matrices as $\mathbf{A}, \mathbf{B} \in R_0^{d \times d}$ (equivalently polynomials in $R_0[Y, Z]/(Y^d+1, Z^d+1)$ where $s(X)$ has degree `0` in $Y, Z$). Given matrix tags $\mathbf{\Sigma}^{(A)} = s(X)\mathbf{A} + \mathbf{K}^{(A)}$ and $\mathbf{\Sigma}^{(B)} = s(X)\mathbf{B} + \mathbf{K}^{(B)}$, the non-commutative matrix lift of the `aHMAC` quadratic identity holds over $R_0^{d \times d}$:
  $$\mathbf{K}^{(A)} \mathbf{K}^{(B)} = \mathbf{\Sigma}^{(A)} \mathbf{\Sigma}^{(B)} - s(X)\bigl(\mathbf{\Sigma}^{(A)} \mathbf{B} + \mathbf{A} \mathbf{\Sigma}^{(B)}\bigr) + s(X)^2 (\mathbf{A} \mathbf{B}).$$
  Using a **single** scalar-ring `cPRLWE` key $(a, b, c) \in R_{0,q}^3$:
  - **Evaluator (`EvalTag`):** Transforms $\mathbf{A}, \mathbf{B}, \mathbf{\Sigma}^{(A)}, \mathbf{\Sigma}^{(B)}$ into NTT form ($4 d^2$ NTTs, **not** $O(d^3)$!), runs **3 parallel $\mathbb{Z}_q$ GEMMs** per NTT slot ($\mathbf{\Sigma}^{(A)}\mathbf{\Sigma}^{(B)}$, $\mathbf{\Sigma}^{(A)}\mathbf{B} + \mathbf{A}\mathbf{\Sigma}^{(B)}$, and $\mathbf{A}\mathbf{B}$), forms $\mathbf{D}_1 = a\mathbf{\Sigma}^{(A)}\mathbf{\Sigma}^{(B)} - b(\mathbf{\Sigma}^{(A)}\mathbf{B} + \mathbf{A}\mathbf{\Sigma}^{(B)}) + c(\mathbf{A}\mathbf{B})$, and performs **1 hoisted INTT + rounding per output entry $(i,j)$** ($d^2$ roundings instead of $d^3$).
  - **Authenticator (`EvalKey`):** Runs **1 parallel $\mathbb{Z}_q$ GEMM** ($\mathbf{K}^{(A)} \mathbf{K}^{(B)}$), scales by $a(X)$, and rounds $d^2$ entries.
  - **Contrast with Gentry–Lee FHE (`2025/1935`):** In `2025/1935` (§3.4–3.5), `ct × ct` matrix multiplication introduced $s(Y^{-1}, W^{-1})$ and $s(X,W)s(Y^{-1},W^{-1})$, forcing two heavy `Switch_big` relinearizations (`3.32 s` in their Table 2). Here, $s(X) \in R_0$ never touches $Y$ or $Z$, giving **`0` relinearization keys, `0` `O(log n)` trace automorphisms, and unbounded multiplicative depth** (verified at depth 2 on $\mathbf{A}\cdot\mathbf{B}\cdot\mathbf{C}$ in `Suite 2`).

---


### 1.6 Design Comparison Across Matrix-FHE and Matrix-HSS Constructions ($d = 128$, $\lambda \ge 128$)

The Gentry–Lee and Kim rows are the structure of the published constructions (their key sizes and operation counts, as design context); they are not runs of ours and carry no verdict. The `M1`, `M2` and `TM-HSS` rows are our constructions; their runtime comparison on one machine is the `matrix` sweep in [`scaling-and-custody-validation.md`](./scaling-and-custody-validation.md) §4.1 (*reported*).

| Scheme / Construction | Ring / Transform Substrate | Secret Distribution (`N_sec >= 4096`) | Eval / Relin Key Size | Chained $128 \times 128$ MatMul Ops | Transpose $U^\top$ Cost | `2026/1058` 3P-Po2 + `2025/1223` PCG Compatible? |
|---|---|---|---:|---|---|---|
| **Gentry–Lee FHE (`2025/1935`)** | $R'_Q$ (`244b` RNS), 3D $W/X/Y$ NTTs on `Switch_big` | Standard ternary ($N=32,256$) | **`560 MiB`** (`Switch_big` + `aut`) | `4` GEMMs + **`2` `Switch_big`** (`~3.3 s` CPU in their paper) | `1` `Switch_big` (`~1.6 s` in their paper) | Needs `E2S` noise flood (`244b`) or `2026/1058` |
| **Kim Tensor SIMD-HSS (`2026/1569`)** | $R_{512 \cdot 243}$ (`N=41,472`), `124,416`-pt mixed-radix FFT | **Standard ternary** (`0` zero-pad; fixes `2026/485`) | `~14.2 MiB` (`Aut` keys, `540b` $q$) | Vector-slot (`T=162`): `128` `Mult`s + `O(d log N)` `Aut`s | `O(log N)` authenticated `Aut`s | Yes (replaces `540b` local $q$ with `89b` `Po2`) |
| **1D Reversed-Column `M1`** (§1.4) | $\mathbb{Z}_q[X]/(X^{8192}+1)$ (`2` blocks @ $d=128$, 1D NTT) | Standard ternary at crossing; entropic for `ConvCA` | **`0 B`** (crossing/GDN); `~6 MiB` (chained) | Crossing/GDN: `1.62 ms`; Chained: `1` `Mult` + $\log_2 d$ `Aut`s | **`0` ops** (`Q_row` dual poly on unchanged share!) | **Yes** (`89b` $q$, `0` $N$-sized `E2S`) |
| **Subring Module-GEMM `M2`** (§1.5) | $R_{0,q}^{d \times d}$ ($n_0 = 4096$), $d^2$ hoisted 1D NTTs + GEMM | **Standard ternary** in $R_0$ (`0` zero-pad) | **`0 B`** (`HSS`) / **`0.13 MiB`** (`aHMAC pd`) | `4 d^2` NTTs + `3–4` slot GEMMs + `d^2` roundings | **`0` ops** (matrix index swap, $s(X) \in R_0$ scalar!) | **Yes** (batches $n_0 = 4096$ parallel instances) |
| **Traced-Axis Bivariate `TM-HSS` (This Work)** | $\mathcal{O}_{W,q}[X,Y]/(X^n+1, Y^{n_Y}+1)$, **`0` NTTs** | **Standard ternary** ($N_{\mathrm{sec}} = 4,608$ $C_{127}^{(7)}$ / $4,096$ $\Phi_{51}$, `0` zero-pad) | **`0 B`** (`Path B`) / **`0.35 MiB`** (`Path A` 1-sample `KS`) | **`4` pure $\mathbb{Z}_q$ GEMMs** (`2` MatVecs; `0.655 ms` GDN crossing `[Modeled]`) | **`0` ops $\tau$ + `0` KS (`Path B`)** or `1` RLWE sample (`Path A`) | **Native** ($\Delta \mid q$ works despite $2 \mid q$ since $\circledast = \operatorname{coeff}_{Z^0}$!) |

---

## 2. Projected-State `Dark-GDN` Adjoint Epoch Verifier (`128×` Fewer State Scalars)

Built as the custodians' sumcheck in `validation/src/epoch.rs` (`adjoint_sumcheck`, the `ADJOINT` round in `validation/src/custody.rs`); the three-process cluster rejects the adaptive `p_t` lie of `Falsifier P1` (*reported*, [`scaling-and-custody-validation.md`](./scaling-and-custody-validation.md) §1).

### 2.1 Reverse-Time Rank-1 Adjoint Identity (`Theorem 2.1`)

In `Qwen3.5-0.8B` `Dark-GDN`, each of the $H = 16$ heads evolves a $d \times d$ ($d = 128$) fast-weight matrix over $T \in \{64, 256\}$ steps:
$$p_t = S_{t-1}^\top k_t, \qquad u_t = v_t - p_t, \qquad S_t = \alpha_t S_{t-1} + \beta_t k_t u_t^\top, \qquad y_t = S_t^\top q_t \qquad (t = 1, \dots, T).$$
Materializing and proving $S_1, \dots, S_T$ inside ZK requires $T d^2 = 1,048,576$ state scalars per head (`16.78M` scalars across 16 heads at $T=64$). Instead, custodians commit **only** boundary matrices $(S_0, S_T) \in (\mathbb{F}_{p_{61}}^{d \times d})^2$ and per-step 1D vectors $\{(\alpha_t, \beta_t, k_t, v_t, p_t, u_t, q_t, y_t)\}_{t=1}^T$ (`O(T d)` scalars — **`128×` fewer state scalars** per step). After commitment, Fiat–Shamir squeezes $r, w \leftarrow E^d$ and $\lambda_1, \dots, \lambda_T, \mu_1, \dots, \mu_T \leftarrow E$ over $E = B61\text{Ext}5 = \mathbb{F}_{p_{61}}[X]/(X^5 - X - 5)$ ($|E| = p_{61}^5 \approx 2^{304.94}$):

**Theorem 2.1 ($O(d^2 + T d)$ Projected-State & Reverse-Time Adjoint Completeness and Soundness, `[Simulated]`; the adjoint identity is `[Mechanized]` `adjoint_projected_gdn_identity` and `adjoint_rank1_probe_matvec_step`, and epoch soundness for a random projection vector, error $\le 1/|E|$, is `adjoint_epoch_soundness_random_vec`, with the Vandermonde-challenge form `adjoint_epoch_soundness_vandermonde`).** *Let $S_0^{\mathrm{true}} := S_0$ and $S_t^{\mathrm{true}} := \alpha_t S_{t-1}^{\mathrm{true}} + \beta_t k_t u_t^\top$ for $1 \le t \le T$. Define:*
1. **Forward Terminal State Scan ($O(d^2 + T d)$):** $z_0 = S_0^\top r \in E^d$, $z_t = \alpha_t z_{t-1} + \beta_t \langle k_t, r \rangle u_t \in E^d$, checking $z_T \stackrel{?}{=} S_T^\top r$.
2. **Reverse-Time Rank-1 Adjoint Scan ($O(d^2 + T d)$):** Set $m_0 := \mu_1 k_1$, $m_t := \lambda_t q_t + \mu_{t+1} k_{t+1}$ ($1 \le t < T$), $m_T := \lambda_T q_T \in E^d$, propagate the **single $d$-vector** $a_T := m_T$, $a_{t-1} := m_{t-1} + \alpha_t a_t$ ($t = T, \dots, 1$), and check:
   $$\sum_{t=1}^T \bigl(\lambda_t \langle y_t, w \rangle + \mu_t \langle p_t, w \rangle\bigr) \;\stackrel{?}{=}\; a_0^\top (S_0 w) \;+\; \sum_{t=1}^T \beta_t \langle k_t, a_t \rangle \langle u_t, w \rangle.$$

*Then:*
- **Completeness:** *For honest transcripts, both equations hold identically over $E$ without materializing $S_1, \dots, S_{T-1}$.*
- **Inductive Extraction Soundness:** *Combined with 1D crossing checks on $u_t$, if any $p_{t^*} \neq (S_{t^*-1}^{\mathrm{true}})^\top k_{t^*}$, $y_{t^*} \neq (S_{t^*}^{\mathrm{true}})^\top q_{t^*}$, or $S_T \neq S_T^{\mathrm{true}}$—**even if an adaptive cheating prover re-propagates $u_{t^*}, S_{t^* \dots T}, y_{t^* \dots T}, S_T$ consistently from a false $p_{t^*}^*$ (`Falsifier P1`)**—verification rejects except with probability $\le 2/|E| \approx 2^{-303.94}$ (or $\le (2T+1)/|E| \approx 2^{-297.9}$ using powers of a single scalar $\gamma \leftarrow E$).*

*Proof.* Using $\langle (S^{\mathrm{true}})^\top x, w \rangle = x^\top S^{\mathrm{true}} w$ and substituting $m_{t-1} = a_{t-1} - \alpha_t a_t$:
$$\sum_{t=0}^T m_t^\top S_t^{\mathrm{true}} w = a_0^\top S_0 w + \sum_{t=1}^T a_t^\top\bigl(S_t^{\mathrm{true}} - \alpha_t S_{t-1}^{\mathrm{true}}\bigr) w = a_0^\top (S_0 w) + \sum_{t=1}^T \beta_t \langle k_t, a_t \rangle \langle u_t, w \rangle.$$
Because $M_t = m_t w^\top$ shares the right factor $w^\top$ across all $t$, every matrix adjoint $A_t = a_t w^\top$ has **rank 1**, collapsing $O(T d^2)$ matrix propagation to the $O(T d)$ vector scan $a_{t-1} = m_{t-1} + \alpha_t a_t$. If $(\Delta p, \Delta y) := (p_t - (S_{t-1}^{\mathrm{true}})^\top k_t,\; y_t - (S_t^{\mathrm{true}})^\top q_t) \neq (0, 0)$, the discrepancy $\langle \sum_t (\lambda_t \Delta y_t + \mu_t \Delta p_t), w \rangle$ vanishes with probability $\le 2/|E|$ by Schwartz–Zippel; once $p_t$ is pinned at step $t$, the 1D crossing equation uniquely pins $u_t$ and hence $S_t^{\mathrm{true}}$ by forward induction on $t = 1, \dots, T$. $\square$

### 2.2 Honest Exactness on Fixed-Point Rounding: Two Traps (`P5`, `P6`) & Exact Sub-Chunk / WY Law

> [!WARNING]
> **Two Constructive Soundness Traps Caught & Verified in `Suite 2` (`[Simulated]`):**
> 1. **Per-Step Matrix Rounding Destroys Rank-1 Compression (`Falsifier P5a/P5b`):** If fixed-point decay $\tilde{\alpha}_t / s_\alpha$ rounds all $d^2$ entries of $S_t$ at *every* step ($s_\alpha S_t = \tilde{\alpha}_t S_{t-1} + \tilde{\beta}_t k_t u_t^\top - R_t$), the elementwise remainder $R_t \in [-s_\alpha/2, s_\alpha/2)^{d \times d}$ generically has **full rank $d$** (`16/16` in `Suite 2`), adding $-\sum_t a_t^\top R_t w$ to the adjoint identity. Allowing the prover to send uncommitted projected vectors $\rho_t = R_t w \in E^d$ after $w$ is squeezed enables **100% forgery of arbitrary false readouts $y_T^*$** (`Falsifier P5b`), whereas committing and range-checking $R_t$ every step re-introduces $T d^2$ witnesses!
> 2. **Readout Dot-Product `Hole B` Wraparound at $C = 8$ on Single-Limb `p61` (`Falsifier P6`):** Deferring matrix division across $C$ steps via $S_t^{\mathrm{num}} = \tilde{\alpha}_t S_{t-1}^{\mathrm{num}} + (D_{t-1} \tilde{\beta}_t) k_t u_t^\top$ ($D_t = s_\alpha^t$, so **$R_t \equiv \mathbf{0}_{d \times d}$ inside the chunk** and rounding occurs **only on 1D crossing vectors** $p_t = \lfloor \tilde{p}_t / (D_{t-1} s_k) \rceil$, $y_t = \lfloor \tilde{y}_t / (D_t s_q) \rceil$) requires **no mod-$p_{61}$ wraparound on $\tilde{y}_C = (S_C^{\mathrm{num}})^\top q_C$**, not merely on $S_C^{\mathrm{num}}$! At $b_\alpha = 6$ ($s_\alpha = 64$) and $d = 128$, $C = 8$ keeps $\|S_8^{\mathrm{num}}\|_\infty \approx 2.8 \times 10^{17} < p_{61}/2 \approx 1.14 \times 10^{18}$ (`57.3 < 60.0` bits), **yet $|\tilde{y}_8|$ reaches $5.37 \times 10^{20} > p_{61}/2$ (`470×` overflow!), wrapping modulo $p_{61}$!**

**Joint No-Wrap & `TM-HSS` Noise-Budget Sub-Chunk Theorem (`Falsifier P7`, `[Simulated]` at $d = 128$; the `Δ/4` readout window and the `d = 128` / `d = 256` row budgets are `[Mechanized]` `readout_exact`, `readout_d128`, `readout_d256`):**
Simultaneously enforcing **both** the mod-$p_{61}^L$ readout no-wrap bound $C \cdot b_\alpha + b_S + b_q + \log_2 d < 60.98 L - 1$ **and** the `TM-HSS` rounding correctness bound $\|S_C^{\mathrm{num}} \circledast e\|_\infty < \Delta / 4$ ($q = \Delta \cdot p_{61}$) yields two reconciled regimes:
- **Compact `88–90`-Bit Regime (`Δ = 2^{27..29}`, `q = Δ · p61`, $N_{\mathrm{sec}} = 4,608$ $C_{127}^{(7)}$ or $4,096$ $\Phi_{51}$, `>135`-bit security):** The readout rounding adds `Δ/4` and is exact only for noise in `[-Δ/4, Δ/4)` (`ValidationLiftAndRounding.readout_exact`), so the budget is `Δ/4`, not `Δ/2`. `SubChunk-1` ($C = 1$, `\|S_1^{\mathrm{num}} \circledast e\|_\infty \le 734,208 < 2^{19.49}`) fits `Δ = 2^{27}`, the `Δ` that `validation/` runs. `SubChunk-2` ($C = 2$, `\|S_2^{\mathrm{num}}\|_\infty \le 603,168`, `\|S_2^{\mathrm{num}} \circledast e\|_\infty \le 77,205,504 \approx 2^{26.20}`) is past `Δ/4 = 2^{26}` at `Δ = 2^{28}` and needs `Δ = 2^{29}` (`q = 2^{29} p61`, 90 bits). For the bounded-integer recurrence that `validation/` executes, each state row needs `\|S_i\|_1 < 2^{25}` (`readout_d128`: `|S| < 2^{18}` at `d = 128`; `readout_d256`: `|S| < 2^{17}` at `d = 256`), and the benchmark controller checks every row with `readout_budget_ok`. *(Falsifier `P7`: `C = 6` grows `\|S_6^{\mathrm{num}} \circledast e\|_\infty \approx 2^{58.2}`, far past any compact `Δ`. An earlier version of this note checked `C = 2` against `Δ/2` and claimed it fit `Δ = 2^{28}`; that was wrong.)*
- **2-Word `(u64, u64)` `125`-Bit Regime (`Δ = 2^{64}`, `q = 2^{64} · p61`, $N_{\mathrm{sec}} = 5,376$ $C_{127}^{(3)}$ or $9,216$ $C_{127}^{(7)}$, `>135`-bit security, `SubChunk-6`):** $C_{\max} = \mathbf{6}$ satisfies **both** $\|S_6^{\mathrm{num}} \circledast e\|_\infty < 2^{59.8} < \Delta/4 = 2^{62}$ **and** $|\tilde{y}_6| < 2^{55.47} < p_{61}/2$ (`4.52` bits spare margin below $p_{61}/2$, **exact `0` intra-chunk matrix-rounding drift**, `< 1.5` LSBs vs. `float64`), checkpointing $S_{6m}$ once every 6 steps into **1 epoch WHIR** (`~10.26 ms/step` at $T=256$, `[Modeled]`).
- **$L = 2$ (`(p61, p_Sol61)` `122`-bit CRT, `SubChunk-16`) & Full-Epoch WY (`WY-64` / `WY-256`):** Division-free Neumann WY representation $(I + L)^{-1}(V - K S_0^\top)$ rescales $S_t$ **once per $T$-step epoch** with **zero intermediate $d \times d$ matrices** (`~6.19 ms/step` at $T=256$, `[Modeled]`; for the compiled benches that ran, see [`benchmarks-and-rtl-synthesis.md`](./benchmarks-and-rtl-synthesis.md) §3).

---

## 3. The Public Epoch Proof and Its Cost Model `[Modeled]`

```mermaid
flowchart LR
  subgraph Cust["Per-step online execution (t = 1..T) - built in validation/, reported"]
    C1["TM-HSS 0-NTT read\np_t = S_{t-1}^T k_t\nC_127^(7) N_sec = 4,608, q = 2^27 * p61"] --> C2["2026/1058 Po2 rounding + Riesel-slice lift\n4,096 roundings + 2,048 u_t lifts"]
    C2 --> C3["Beaver dual-share update\nS_t = alpha_t S_{t-1} + beta_t k_t u_t^T"]
  end

  subgraph StreamZK["Streaming adjoint + Symphony fold - target"]
    Z1["Ajtai commit 1D vectors + carries\n98,304 nibbles/step\n+ update mult_epoch[0..2^14)"] --> Z2["B61Ext5 forward z_t and backward a_t\nO(T d) rank-1 adjoint scan\nno intermediate 128x128 matrices"]
  end

  subgraph EpEnd["Once per T-step epoch - target"]
    E1["1 Symphony folded witness + boundary (S_0, S_T)\nWhirPcs61 + epoch D1b LogUp + FS-free CP-SNARK"]
  end

  C3 --> Z1
  Z2 --> EpEnd
```

The left box runs today in the three-process cluster, with the adjoint check done by the custodians'
sumcheck (`validation/src/epoch.rs`). The two right boxes are the prover to build. Its relation is already
stated in Lean: the adjoint identity (`adjoint_projected_gdn_identity`), its epoch soundness
(`adjoint_epoch_soundness_random_vec`), the exact readout and lift windows (`readout_exact`, `lift_exact`) and the
`Hole B` forgery an approximate range proof admits (`symphony_approx_slack_forgery`). The build target is a
constraint system generated from those statements, a prover over it, and a three-process run that reports prover
ms per epoch, proof bytes and verifier ms beside the rows in
[`scaling-and-custody-validation.md`](./scaling-and-custody-validation.md).

### Step cost model (`16 × 128 × 128`)

Every row except the first is the cost model in [`traced_matrix_hss_projected_epoch.py`](../spikes/traced_matrix_hss_projected_epoch.py)
(`price_end_to_end_dark_gdn`) and [`algebraic-substrates-and-vfhe-folding.md`](./algebraic-substrates-and-vfhe-folding.md),
calibrated to an Apple M2 Max (8 Rayon threads, `4.2e9` `FastPrime61` `fmul/s`). The first row is our earlier
single-server prototype, *reported* (not archived, never re-run). Nothing in the modeled rows ran; they are the
numbers the built prover is to be measured against. For what did run, see Bench 3 and the three-process rows.

| Architecture (semi-honest 3P confidentiality + public ZK integrity) | Epoch $T$ | Compute (`ms`) | Crossing + Lift (`ms`) | Stream ZK (`ms`) | Epoch-End ZK / $T$ (`ms`) | **Total (`ms/step`)** | Online 3P Wire / Step | Public Proof / Step |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Earlier single-server prototype (`dark_gdn_continual`), *reported*** | `1` | `631.7` | `58,591.1` | — | `7,281.4` | **`66,504.11`** | `~5,376 KiB` | `478.13 KiB` *(state)* |
| Eager full-succinct `HoistedB61 + WhirPcs61` `[Modeled]` | `1` | `631.7` | `58,591.1` | — | `47,401.3` | **`106,624.11`** | `~5,376 KiB` | `7,319.80 KiB` |
| Track 1: `Symphony × HoistedB61` `[Modeled]` | `64` | `140.0` | `520.0` | `280.0` | `176.0` | **`1,117.00`** | `~5,376 KiB` | `9.97 KiB` |
| Track 1: `Symphony × HoistedB61` `[Modeled]` | `256` | `140.0` | `520.0` | `280.0` | `49.0` | **`989.00`** | `~5,376 KiB` | `2.49 KiB` |
| A1: `TM-HSS` + per-step matrix round `[Modeled]` | `64` / `256` | `0.655` | `0.550` | `22.94` | `21.41` / `5.35` | **`45.55` / `29.49`** | **`84.0 KiB`** | `5.31` / `1.33 KiB` |
| A2: `TM-HSS` (`q=2^64·p61`, $C_{127}^{(3)}$) + `SubChunk-6` adjoint `[Modeled]` | **`64`** | `0.753` | `0.550` | `4.341` | `18.438` | **`24.08`** | **`84.0 KiB`** | **`4.97 KiB`** |
| A2: `TM-HSS` (`q=2^64·p61`, $C_{127}^{(3)}$) + `SubChunk-6` adjoint `[Modeled]` | **`256`** | `0.753` | `0.550` | `4.341` | `4.609` | **`10.25`** | **`84.0 KiB`** | **`1.24 KiB`** |
| A3: `TM-HSS` (`C_{127}^{(7)}`) + full-epoch `WY` adjoint `[Modeled]` | **`64`** | `0.655` | `0.550` | `0.605` | `17.500` | **`19.31`** | **`84.0 KiB`** | **`4.62 KiB`** |
| A3: `TM-HSS` (`C_{127}^{(7)}`) + full-epoch `WY` adjoint `[Modeled]` | **`256`** | `0.655` | `0.550` | `0.605` | `4.375` | **`6.19`** | **`84.0 KiB`** | **`1.16 KiB`** |
| A4: `TM-HSS` + `WY` adjoint on the `Riesel-61` systolic tile `[Modeled]` | **`64` / `256`** | `< 0.08` | `0.150` | `0.040` | `1.48` / `0.37` | **`1.71` / `0.60`** | **`84.0 KiB`** | **`4.62` / `1.16 KiB`** |

The modeled A3 total (`19.31 ms/step` at $T = 64$, public proof included) and the reported three-process step
(`95.084 ms/step` p50 at 16 threads, custodian sumcheck only) are far apart; the gap is the model's to explain (socket rounds, the Beaver update over `128 x 4,608` per head,
thread layout), and an archived run is what decides which terms the model is missing. The systolic row (A4)
uses the tile model of the routing-first note and stays `[Modeled]` until the tile runs.

### Why each piece is in the model

1. **`TM-HSS` + `2026/1058`** (modeled online execution `520 ms -> 0.955 ms`, Track 1 against A3): replaces `32` full-ring $N=8192$ 3-limb `E2S` decryptions and `240` RLWE mask encryptions with `0`-NTT 89-bit matrix-vector contractions plus a 1-round `Po2` carry extraction on `4,096` vector coordinates (`48.0 KiB` online wire, no depth-1 state refreshes, no rounding-cliff leakage over unbounded steps).
2. **`2025/1223` Ring-LPN silent PCG** (`0.85 KiB/step` offline seed): supplies the `4,096` correlated $(\mathbb{Z}_{2^{28}}, \mathbb{F}_{p_{61}})$ masks and comparison bits from sublinear seeds (`0.64 ms` offline expansion), with no OT/VOLE preprocessing traffic. The cluster's dealerless correlations (`validation/src/silent.rs`) are the built counterpart.
3. **Projected-state reverse-time adjoint** (modeled streaming ZK `22.94 ms -> 0.605 ms`, A1 against A3): cuts per-step Ajtai witness commitment from `52.4M` nibbles (Track 1) or `4.29M` (A1) to **`98,304` nibbles/step**, because intermediate $128 \times 128$ matrices leave the witness.
4. **Symphony commit-and-open folding + `B61Ext5` + epoch-wide `D1b` LogUp** (modeled amortized opening `4.38 ms/step` at $T = 256$, against the earlier prototype's reported `7.28 s/step` of per-step state proofs): folds all $T$ step-vector claims and the exact `D1b` remainder range lookups into **one** epoch-end `WhirPcs61` opening with no in-circuit Fiat–Shamir hashes and $>128$-bit `[CDHZ25]` QROM soundness.

---

## 4. Where Each Primitive Is Targeted

Moved here from [`high-speed-hss-ahmac-and-hybrid-fhe.md`](./high-speed-hss-ahmac-and-hybrid-fhe.md). Every row compares our own constructions and implementations. The CPU figures come from earlier runs that were not archived (*reported*); the wire, key and proof sizes are `[Modeled]`. The `W2` weld and the `W1` falsifier it answers stay in the high-speed note (§4).

### 4.1 Latency, Bandwidth and Trust by Stack

| Architecture / Primitive Stack | $64 \times 64$ MatVec Compute (CPU) | `Dark-GDN` ($d=128$) Crossing Wire / Turn | Nonlinearity / `51.2B` PLE Cost | Host Evaluation Key (`P3` Risk)? | Integrity Tier (`Host` / `2-of-3` / `3-of-3` Collusion) |
|---|---:|---:|---|---|---|
| **`2026/485` SIMD HSS + SIMD `aHMAC` + `1-Bit/Gate GC`** | `68.1 ms` (`w=64` SIMD, `64` cts) | `0.25–0.50 KB` (`1–2` bits/gate GC) | **CPU wall on GC:** `381 µs/gate` (`762 s` for $2\times 10^6$ gates; `0.76 s` on ASIC) | `evk` (`CC`, `CA`, `pd`) on Eval | `aHMAC`: **DV / `2-of-3` Public** (via `W2` weld); **not `3-of-3`** |
| **Novel `M1` Matrix-HSS + `2026/1058` 3P-Round + `2P-DPF`** | **`0.42 ms` (crossing) / `5.16 ms` (chained)** (`1` ct!) | **`~3–6 KB` (`d`-sized shares, `0` $N$-sized `E2S`!)** | **`2P-DPF` (`BGI16`):** `< 5 µs`/LUT; **`27.9 KB/tok`** on `51.2B` PLE | **None on Host** (Custodians hold shares) | SPDZ MAC + `W2`: **`2-of-3` Active** (`+ CoSNARK` for `3-of-3`) |
| **Novel `M2` Module-GEMM Matrix-`aHMAC` (Host Eval)** | **`~1.8 ms` (`EvalTag`) / `0.6 ms` (`EvalKey`)** (`0` `Switch_big`) | `d^2` tag elements at epoch boundary only | Pairs with `DPF` / crossing at nonlinearities | Public `pd = (a,b,c)` (`3` ring elems) | **`2-of-3` Public** via `W2` Epoch Weld (`0` online SNARK!) |
| **Pure `SPDZ MPC` (`3` Custodians, `p_61`)** | Fast local (`< 0.2 ms`), **bandwidth-bound** | `~0.4 MB` ($d=64$); **`2.45 GB/step`** at $d=4096$ (`305.9M` elems) | `1,610M` prep elems (rot-table) unless replaced by `DPF` | **None** (`P3` holds) | `2-of-3` (SPDZ MAC) / **`3-of-3`** (`43–47 MB` CoSNARK, `28–33 s`) |
| **`HoistedB61` Threshold-BFV + SPDZ + `Coset-NTT PCS`** | Host `ct×ct` + prove: `0.96 s` ($d=64$), **`53.9 s`** ($d=4096$) | `2.25 MiB` `E2S/S2E` + **`2.55–22.21 MiB` PCS proof** (`9.5×–19.9×` < SPDZ at $d=4096$) | Crossing SPDZ + `2P-DPF` (`27.9 KB/tok` PLE) | `relin` key on Host in Variant `(b)`; `C8` gates decryption | **`3-of-3` Full Public Integrity** (`129.5b` Ligero / `211.6b` UD, `62–295 ms` verify) |

### 4.2 Which Stack Each Workload Targets

1. **Small-to-Medium Stateful Recurrences (`Gated DeltaNet` $128 \times 128$ Heads, Low-Rank Adapters, Private Agent Memory):**
   **`M1` Reversed-Column Matrix-HSS + `2026/1058` Carry-Extracted Rounding + `2P-DPF`** (and its bivariate successor `TM-HSS`, §1) is the target stack when `2-of-3` custodian non-collusion suffices (or between 2 non-colluding custodian clusters): it eliminates `HoistedB61`'s `N = 8192` full-ciphertext `E2S/S2E` tax (`~1,000×` less crossing wire), updates $S_t = \alpha_t S_{t-1} + \beta_t k_t u_t^\top$ in-place with **zero automorphisms and zero relinearizations** (`< 1 ms` CPU), and shrinks the ciphertext modulus to **`85–89` bits** with **zero `IND-CPA-D` rounding-cliff leakage** over unbounded steps (`2026/1058` carry cancellation; the modulus a horizon would need without it is derived in the high-speed note §3.3).
2. **Large-Width Untrusted-Host Throughput ($d \ge 4096$ Dense / MoE Backbones):**
   - When **`3-of-3` unconditional public verifiability** is mandatory from step 1, **`HoistedB61` (`τ = 64` temporal+spatial hoisting + `Coset-NTT PCS`)** is the stack for it (`21.5–25.1 Gbit` committed, `22.2 MiB` proof, `9.5×` less wire than SPDZ).
   - When **`2-of-3` threshold custody** suffices for online execution (with epoch-level public settlement), **`M2` Module-GEMM Matrix-`aHMAC` + Threshold-Delayed Epoch Weld (`W2`)** lets the untrusted host execute arbitrary-depth matrix multiplications via native NTT-GEMMs (`0` `Switch_big` relinearization, `0` online range-proof commitments) and settle publicly at epoch boundaries via post-anchor ephemeral key opening.
3. **1-Bit/Gate SIMD Garbling (`2026/485` §6):**
   Best reserved for **ultra-low-bandwidth one-shot host-evaluated (`C21`) boolean policy/release predicates** (`128×–256×` smaller wire than Yao/BMR) once paired with GPU/ASIC NTT acceleration (`30 µs`–`381 ns`/gate), whereas `2P-DPF` (`BGI16`) is the target for online neural lookup tables (`SiLU`, `RMSNorm`, and `51.2B` hash N-gram PLE).

---

## 5. Limitations, Stated as Targets

- **Semi-honest crossings → active.** The MPC crossings here are semi-honest with public ZK integrity. Target:
  MAC'd crossings (SPDZ-style `Fp61` MACs on opened masks and sacrifice-checked Beaver triples), as the
  three-process Bonsai path already runs
  ([`bonsai27b-3proc-malicious.md`](./bonsai27b-3proc-malicious.md)), carried over to the `Dark-GDN` cluster.
- **`Cross-Axis KDM-RLWE` → plain RLWE for bounded depth.** Unbounded continual learning assumes
  `Assumption KDM-2D`. Target: the leveled key chain $s_\ell \to s_{\ell+1}$ per epoch, which removes the
  circularity for every bounded pipeline, with the per-epoch key-switch priced in the step model.
- **Public gates → encrypted gates.** The `4,096 + 2,048` crossing count assumes $(\alpha_t, \beta_t, k_t, q_t)$
  public or committed. The cluster's `shk` mode already secret-shares $k_t$; the target is encrypted $\alpha_t$
  per head (`16` scalar-matrix products, `16 d^2` MACs) in the same cluster.
- **Synthetic traces → a real model.** The cluster drives bounded synthetic traces checked by
  `readout_budget_ok`. Target: a real `Qwen3.5-0.8B` layer's $(k_t, v_t, q_t)$ stream through the same three
  processes.
- **Custodian sumcheck → public epoch proof.** Target 2 above.

---

## Primary References

- **[Kim `2026/1569`]** Jaehyung Kim, *Tensor Encodings for SIMD HSS*, IACR ePrint `2026/1569` (2026).
- **[Li–Xing–Yao–Yuan `2025/1223`]** Zhe Li, Chaoping Xing, Yizhou Yao, and Chen Yuan, *Efficient Pseudorandom Correlation Generators over $\mathbb{Z}/p^k\mathbb{Z}$*, IACR ePrint `2025/1223` (2025).
- **[Damgård–Kolby–Orlandi–Pawlak `2026/1058`]** Ivan Damgård, Sebastian Kolby, Claudio Orlandi, and Stanislas Pawlak, *Efficient MPC-Based Modulus Conversion for Threshold FHE Decryption*, IACR ePrint `2026/1058` (2026).
- **[Gentry–Lee `2025/1935`]** Craig Gentry and Yongwoo Lee, *Fully Homomorphic Encryption for Matrix Arithmetic*, IACR ePrint `2025/1935` (Oct 2025).
- **[Chen `2025/1905`]** Binyi Chen, *Symphony: Scalable SNARKs in the Random Oracle Model from Lattice-Based High-Arity Folding*, IACR ePrint `2025/1905` (rev. 2026).
- **[Kim–Li–Lin–Liu `2026/485`]** Jaehyung Kim, Hanjun Li, Huijia Lin, and Zeyu Liu, *SIMD HSS and aHMAC from Interval Encoding with Application to One-Bit-Per-Gate Garbling*, IACR ePrint `2026/485` (2026).
- **[Boyle–Kohl–Scholl `2019/129`]** Elette Boyle, Lisa Kohl, and Peter Scholl, *Homomorphic Secret Sharing from Lattices Without FHE*, Eurocrypt 2019 / IACR ePrint `2019/129`.

