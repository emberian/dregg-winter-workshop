# Cross-Pollinated Dark-Matrix-HSS & Projected-State Epoch `vFHE`: From `66.5 s/step` to Single-Digit Milliseconds

**Companion executable prototype, falsifier suite & pricing model:** [`spikes/traced_matrix_hss_projected_epoch.py`](../spikes/traced_matrix_hss_projected_epoch.py) (`python3 spikes/traced_matrix_hss_projected_epoch.py` — pure Python 3 stdlib, zero external dependencies, `exit 0` in `~1.5 s`).

**Cross-referenced foundation notes:**
- [`notes/algebraic-substrates-and-vfhe-folding.md`](./algebraic-substrates-and-vfhe-folding.md) (`Riesel p61`, `B61Ext5 = GF(p61)[X]/(X^5 - X - 5)`, `Symphony` `2025/1905` Commit-and-Open Ajtai folding, and Epoch-Wide Exact `D1b` LogUp; [`spikes/subring_and_epoch_vfhe_pricing.py`](../spikes/subring_and_epoch_vfhe_pricing.py))
- [`notes/high-speed-hss-ahmac-and-hybrid-fhe.md`](./high-speed-hss-ahmac-and-hybrid-fhe.md) (1D Reversed-Column `M1`, Subring Module-GEMM `M2`, 3-custodian rounding cliffs, and `2026/1058` carry-extracted rounding; [`spikes/matrix_hss_rounding_proto.py`](../spikes/matrix_hss_rounding_proto.py))
- [`notes/routing-first-asic-fpga-architecture.md`](./routing-first-asic-fpga-architecture.md) (Planar nearest-neighbor `Riesel-61` systolic array and fused East-border `EinSumcheck` folding; [`spikes/systolic_tile_wire_model.py`](../spikes/systolic_tile_wire_model.py), [`spikes/tpu_matrix_fhe_roofline.py`](../spikes/tpu_matrix_fhe_roofline.py))

---

## Executive Summary

Across the three independent tracks of this repository, each subsystem attacked a different bottleneck of 3-custodian verifiable encrypted continual learning (`Dark-GDN` on `Qwen3.5-0.8B`, `16` heads $\times 128 \times 128 = 262,144$ fast weights, measured baseline **`66,504.11 ms/step`**):
- **Epoch-Folded `Symphony` $\times$ `HoistedB61`** ([`algebraic-substrates-and-vfhe-folding.md`](./algebraic-substrates-and-vfhe-folding.md)) eliminated all `96` per-step LDE/Merkle $R_{\mathrm{PD}}$ openings, cutting latency by **`59.5×–67.2×`** down to **`1,117 ms/step`** ($T=64$) and **`989 ms/step`** ($T=256$) at `9.97` / `2.49 KiB/step`. Yet a `~1 s/step` floor remained because threshold BFV still decrypted `32` full-ring ($N=8192$, 3-limb) ciphertexts (`786,432` scalars/step), encrypted `240` RLWE masks (`520 ms/step`), and Ajtai-committed `52.4M` 5-bit nibbles/step (`280 ms/step`).
- **Matrix-HSS + `2026/1058` Rounding** ([`high-speed-hss-ahmac-and-hybrid-fhe.md`](./high-speed-hss-ahmac-and-hybrid-fhe.md)) eliminated $N=8192$ full-ring crossings and shrunk $\log_2 q$ to `88–89` bits with zero `IND-CPA-D` cliff leakage, while still relying on 1D $N=8192/16384$ NTTs (`M1`) or NTT-domain module GEMMs (`M2`), and leaving `3-of-3` public ZK over $T$ intermediate $128 \times 128$ matrices unaddressed.

This note fuses those discoveries—together with **Jaehyung Kim's tensor-encoded alternating HSS** (`2026/1569`) and **Li–Xing–Yao–Yuan's silent Ring-LPN PCGs over Galois rings** (`2025/1223`)—into an unpublished end-to-end construction verified in [`traced_matrix_hss_projected_epoch.py`](../spikes/traced_matrix_hss_projected_epoch.py):

1. **Traced-Axis Bivariate Matrix-HSS (`TM-HSS`, §1):** Over $R'_q = R_{0,q}[X, Y]/(X^n+1, Y^n+1)$ with Gentry–Lee's normalized trace contraction $(u \circledast v)(X, Y) = \frac{1}{n}\operatorname{Tr}_Z(u(X, Z) v(Y^{-1}, Z^{-1}))$ (**plain integer matrix multiplication $U \widehat{V}^\top$, `0` NTTs**), placing the RLWE secret on the *first* axis $s(X)$ fails ($((s(X)u)\circledast v) \neq u\circledast(s(X)v)$, `Falsifier T0`). Placing the secret on the **second (traced) axis** $s(Y)$ unlocks an exact bivariate commutation and secret-restoration law (`Theorem 1.1`):
   $$\bigl(s(Y)\cdot u(X,Y)\bigr)\circledast v(X,Y) = u(X,Y)\circledast\bigl(s(Y^{-1})\cdot v(X,Y)\bigr), \qquad u(X,Y)\circledast\bigl(s(X^{-1})\cdot v(X,Y)\bigr) = s(Y)\cdot(u\circledast v)(X,Y).$$
   Chained matrix multiplication executes in **`4` pure $\mathbb{Z}_q$ GEMMs (`2` MatVecs at vector crossings)** with **standard uniform ternary secrets** (`0` entropic forced-zero coordinates), **zero `560 MiB` `Switch_big` relinearization keys**, and **0-op pointer-swap transpose** $\tau: X \leftrightarrow Y$—restored either by **1 RLWE key-switch sample** (`Path A`, addition-closed) or **0 key-switches** via a Kim `2026/1569`-style alternating two-axis contraction $\circledast_X$ (`Path B`). Paired with `2026/1058` `Po2` carry-extracted rounding ($q = 2^{27\text{..}28} \cdot p_{61}$) and `2025/1223` silent PCGs (`0.85 KiB/step` seed, `0.64 ms` offline), 3-custodian (`t = 2` of `3`) online crossing traffic drops **`192×` in scalar count** (`4,096` vs. `786,432` scalars/step, `48.0 KiB/step` wire).
2. **Projected-State `Dark-GDN` Adjoint Epoch Verifier (`128×` State-Witness Compression, §2):** Instead of committing and proving $T$ intermediate $128 \times 128$ matrices $S_1, \dots, S_T$ (`1.05M` scalars/head), custodians commit **only** boundary matrices $(S_0, S_T)$ and 1D step vectors $\{(\alpha_t, \beta_t, k_t, v_t, p_t, u_t, q_t, y_t)\}_{t=1}^T$. Over `B61Ext5` ($|E| \approx 2^{304.94}$), a forward $O(T d)$ projected scan checks $S_T$, while a **rank-1 reverse-time adjoint vector scan** (`Theorem 2.1`, $a_{t-1} = \lambda_{t-1} q_{t-1} + \mu_t k_t + \alpha_t a_t$) checks $p_t = S_{t-1}^\top k_t$ and $y_t = S_t^\top q_t$ across **every step $t \in [1, T]$ simultaneously in $O(d^2 + T d)$ operations** with **zero intermediate $d \times d$ matrices** (`< 2^{-297}` soundness error; `100%` tamper rejection across `Falsifiers P1–P4`, including adaptive prover state re-propagation). We prove constructively that naive per-step elementwise matrix rounding injects a full-rank remainder matrix $R_t$ (`rank = d`, `Falsifier P5`) and discover a subtle readout dot-product wraparound at chunk length $C = 8$ on single-limb `p61` (`Falsifier P6`), resolving both via exact deferred-denominator sub-chunking (`C = 6` on 1-limb `p61`, `C = 16` on 2-limb, `C = 64` full-epoch WY).
3. **End-to-End Millisecond `Dark-GDN` Pricing (§3):** Combining `TM-HSS` + `2026/1058` + `2025/1223` + `Projected-Adjoint Symphony × B61Ext5` drives full `3-of-3` publicly verifiable `Qwen3.5-0.8B` `Dark-GDN` adaptation on Apple M2 Max from **`66,504 ms/step` (`106,624 ms/step` eager full-succinct) down to `19.06 ms/step` at $T=64$ (`3,489×` / `5,594×` speedup) and `5.94 ms/step` at $T=256$ (`11,205×` / `17,964×` speedup; `9.91 ms/step` on strict single-limb `p61` `SubChunk-6`)**, and down to **`0.60–1.71 ms/step`** on the planar `Riesel-61` systolic tile (`110,639×` over baseline) at **`1.16–4.62 KiB/step` public proof**.

---

## 1. Traced-Axis Bivariate Matrix-HSS (`TM-HSS`) vs. `M1`, `M2`, & Kim `2026/1569`

### 1.1 Why First-Axis Secrets Fail and Traced-Axis Secrets Commute (`Falsifier T0` & `Theorem 1.1`)

Let $R'_q = R_{0,q}[X, Y] / (X^n + 1, Y^n + 1)$, where $R_{0,q} = \mathbb{Z}_q$ when $n \ge 4096$ or $R_{0,q} = \mathbb{Z}_q[W]/(W^\kappa + 1)$ with $\kappa = \max(1, 4096/n)$ so the RLWE secret ring always has post-quantum lattice dimension $N_{\mathrm{sec}} = n \cdot \kappa \ge 4096$ (`>135`-bit security at $\log_2 q \approx 88\text{–}89$ bits). Following Gentry–Lee (`2025/1935` §§3.2, 3.4), lift $u, v \in R'_q$ into $R''_q = R_{0,q}[X, Y, Z]/(X^n+1, Y^n+1, Z^n+1)$ and define normalized trace contraction:
$$(u \circledast v)(X, Y) \;:=\; \frac{1}{n}\operatorname{Tr}_Z\bigl(u(X, Z) \cdot v(Y^{-1}, Z^{-1})\bigr) \;=\; \operatorname{coeff}_{Z^0}\!\bigl(u(X, Z) \cdot v(Y^{-1}, Z^{-1})\bigr).$$

**Two immediate structural properties (`Suite 1` of [`traced_matrix_hss_projected_epoch.py`](../spikes/traced_matrix_hss_projected_epoch.py)):**
1. **Division-Free over Arbitrary Composite $q$ & Pure `0`-NTT GEMM:** Because $\frac{1}{n}\operatorname{Tr}_Z$ on the power basis is identically the $Z^0$-coefficient extractor $\operatorname{coeff}_{Z^0}$, $u \circledast v$ is well-defined over $\mathbb{Z}$ and for **even-factor composite moduli** $q = 2^k \cdot p_{61}$ where $\gcd(n, q) \neq 1$. Moreover, for $0 \le k, \ell < n$, $Z^{k - \ell}$ contributes to $Z^0 \bmod (Z^n+1)$ iff $k = \ell$ (with sign $+1$). Encoding right-hand matrix $B \in \mathbb{Z}^{n \times n}$ via row-conjugation $\tilde{v}_B(X, Y) = \sum_{j,k=0}^{n-1} B_{j,k} X^{-j} Y^k$ (`0` muls; row $0$ fixed, rows $1..n-1$ reversed and negated) yields:
   $$(u_A \circledast \tilde{v}_B)(X, Y) \;=\; \sum_{i, j=0}^{n-1} \left(\sum_{k=0}^{n-1} A_{i,k} B_{j,k}\right) X^i Y^j \;=\; u_{A B^\top}(X, Y)$$
   — a **single plain $n \times n$ integer matrix multiplication over $\mathbb{Z}_q$ with zero NTTs**.
2. **Why Gentry–Lee's First-Axis Secret Placement Fails in HSS (`Falsifier T0`, `[EXECUTED]`):** In `2025/1935`, the secret key lives on the first variable $s(X)$ (or $s(X, W)$). Substituting $(X \mapsto Y^{-1}, Y \mapsto Z^{-1})$ in the right operand sends $s(X) \mapsto s(Y^{-1})$, so:
   $$\bigl(s(X) \cdot u(X,Y)\bigr) \circledast v(X,Y) = s(X)(u \circledast v) \;\neq\; s(Y^{-1})(u \circledast v) = u(X,Y) \circledast \bigl(s(X) \cdot v(X,Y)\bigr).$$
   In `2025/1935`, this mismatch creates a degree-2 bivariate secret $s(X) s(Y^{-1})$ that forces **two `Switch_big` relinearizations** (`560 MiB` evaluation keys and 3D NTTs). In BKS-style HSS, it prevents $\langle s(X) u \rangle$ from cancelling the RLWE mask $a_0$ of an encrypted right operand altogether.

**Theorem 1.1 (Traced-Axis Secret Transfer & Closed-Loop Restoration, `[EXECUTED]`).** *Place the secret polynomial on the **second (traced) axis** $\sigma' = s(Y) \in R_{0,q}[Y]/(Y^n + 1)$. Then for all $u, v \in R'_q$:*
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
- **`TM-HSS.Mult` (`4` $\mathbb{Z}_q$ GEMMs, `0` NTTs, `0` `Switch_big`):** Given custodian $c$'s share $(t_{c,0}, t_{c,1})$, each custodian locally computes $w_{c,m} = t_{c,0} \circledast b_m + t_{c,1} \circledast a_m \bmod q$ ($m \in \{0, 1\}$). By `(T1a)` and `(T1c)`, $\sum_c w_{c,0} \equiv \Delta(u \circledast \tilde{v}) + u \circledast e_0$ and $\sum_c w_{c,1} \equiv \Delta \cdot s(Y)(u \circledast \tilde{v}) + u \circledast e_1 \pmod q$. Running `2026/1058` 1-round `Po2` carry-extracted rounding outputs `Type-Y` shares of $U B^\top$ directly (`depth = 3` chain verified bit-exact across 3 custodians in `Suite 1`).

**Auditing Local Transpose $\tau: X \leftrightarrow Y$ (`Falsifier T2` + `Path A` vs. `Path B`):**
Applying the `0`-op local matrix transpose $\tau(u)(X, Y) = u(Y, X)$ to both share components maps:
$$\tau\bigl(\langle u(X, Y) \rangle,\; \langle s(Y) u(X, Y) \rangle\bigr) \;=\; \bigl(\langle u(Y, X) \rangle,\; \langle s(X) \cdot u(Y, X) \rangle\bigr) \quad (\text{`Type-X` share!}).$$
Feeding this `Type-X` share naively into $\circledast$ fails identically (`Falsifier T2`, `[EXECUTED]`) because the secret moved from $s(Y)$ to $s(X)$. Inspired by **Kim `2026/1569`** (§§3.1–3.3, contrasting addition-closed paired encodings against a single-encoding alternating fast path), we construct and verify **both** exact transpose modes:
- **Path A — Addition-Closed PRG-Seeded 2D Key-Switch (`KS_{X -> Y}`, + `Falsifier T2b`):** Because $\langle u^\top \rangle$ is *already* noiseless in `t_{c,0}`, only the second share component $\langle s(X) u^\top \rangle$ needs conversion! *(Cryptanalytic trap caught in `Falsifier T2b`: choosing a **1D** mask $a_{\mathrm{ks}}(X) \in R_{X,q}$ leaves $Y^1 \dots Y^{n-1}$ unmasked because $s(X) a_{\mathrm{ks}}(X)$ has zero $Y$-degree, leaking $s[1 \dots n-1]$ directly via $\lfloor b_{\mathrm{ks}, 0, j}/\Delta \rceil$!)* Sampling a **full-2D PRG-seeded mask** $a_{\mathrm{ks}}(X, Y) \leftarrow R'_q$ (`32 B` seed) with $b_{\mathrm{ks}}(X,Y) + s(X) a_{\mathrm{ks}}(X,Y) \equiv \Delta s(Y) + e_{\mathrm{ks}}(X,Y) \pmod q$ makes every $Y^j$ column an independent standard RLWE encryption under $s(X)$ at the **identical `~180–360 KiB` key size** (`>1,500×` smaller than `Switch_big`), restoring `Type-Y` $\langle s(Y) u^\top \rangle$ via commutative multiplication in $R'_q$ (`[EXECUTED]`).
- **Path B — Kim `2026/1569` Alternating Two-Axis Fast Path (`0` Key-Switches, `0` NTTs):** Define the complementary first-axis trace $(w \circledast_X v)(X, Y) := \operatorname{coeff}_{Z^0}(w(Z, X) v(Z^{-1}, Y^{-1}))$ (plain GEMM $W^\top \widehat{V}_Y$). Exactly mirroring `(T1a)` and `(T1c)`, $((s(X) w) \circledast_X v) = w \circledast_X (s(X^{-1}) v)$ and $w \circledast_X (s(Y^{-1}) v) = \mathbf{s(Y)(w \circledast_X v)}$. Thus a transposed `Type-X` share $(\langle A^\top \rangle, \langle s(X) A^\top \rangle)$ contracts directly against a connector ciphertext under $s(X^{-1})$ and **lands back in `Type-Y` $(\langle A B \rangle, \langle s(Y)(A B) \rangle)$ with zero key-switching keys and zero NTTs** (`[EXECUTED]`).

### 1.3 Head-to-Head Comparison Across Matrix-FHE & Matrix-HSS Families ($d = 128$, $\lambda \ge 128$)

| Scheme / Construction | Ring / Transform Substrate | Secret Distribution (`N_sec >= 4096`) | Eval / Relin Key Size | Chained $128 \times 128$ MatMul Ops | Transpose $U^\top$ Cost | `2026/1058` 3P-Po2 + `2025/1223` PCG Compatible? |
|---|---|---|---:|---|---|---|
| **Gentry–Lee FHE (`2025/1935`)** | $R'_Q$ (`244b` RNS), 3D $W/X/Y$ NTTs on `Switch_big` | Standard ternary ($N=32,256$) | **`560 MiB`** (`Switch_big` + `aut`) | `4` GEMMs + **`2` `Switch_big`** (`~3.3 s` CPU) | `1` `Switch_big` (`~1.6 s`) | Needs `E2S` noise flood (`244b`) or `2026/1058` |
| **Kim Tensor SIMD-HSS (`2026/1569`)** | $R_{512 \cdot 243}$ (`N=41,472`), `124,416`-pt mixed-radix FFT | **Standard ternary** (`0` zero-pad; fixes `2026/485`) | `~14.2 MiB` (`Aut` keys, `540b` $q$) | Vector-slot (`T=162`): `128` `Mult`s + `O(d log N)` `Aut`s | `O(log N)` authenticated `Aut`s | Yes (replaces `540b` local $q$ with `89b` `Po2`) |
| **1D Reversed-Column `M1`** ([`high-speed-hss`](./high-speed-hss-ahmac-and-hybrid-fhe.md)) | $\mathbb{Z}_q[X]/(X^{8192}+1)$ (`2` blocks @ $d=128$, 1D NTT) | Standard ternary at crossing; entropic for `ConvCA` | **`0 B`** (crossing/GDN); `~6 MiB` (chained) | Crossing/GDN: `1.62 ms`; Chained: `1` `Mult` + $\log_2 d$ `Aut`s | **`0` ops** (`Q_row` dual poly on unchanged share!) | **Yes** (`89b` $q$, `0` $N$-sized `E2S`) |
| **Subring Module-GEMM `M2`** ([`high-speed-hss`](./high-speed-hss-ahmac-and-hybrid-fhe.md)) | $R_{0,q}^{d \times d}$ ($n_0 = 4096$), $d^2$ hoisted 1D NTTs + GEMM | **Standard ternary** in $R_0$ (`0` zero-pad) | **`0 B`** (`HSS`) / **`0.13 MiB`** (`aHMAC pd`) | `4 d^2` NTTs + `3–4` slot GEMMs + `d^2` roundings | **`0` ops** (matrix index swap, $s(X) \in R_0$ scalar!) | **Yes** (batches $n_0 = 4096$ parallel instances) |
| **Traced-Axis Bivariate `TM-HSS` (This Work)** | $R_{0,q}[X,Y]/(X^n+1, Y^n+1)$, **`0` NTTs** | **Standard ternary** ($N_{\mathrm{sec}} = n\kappa \ge 4096$, `0` zero-pad) | **`0 B`** (`Path B`) / **`0.35 MiB`** (`Path A` 1-sample `KS`) | **`4` pure $\mathbb{Z}_q$ GEMMs** (`2` MatVecs = **`0.655 ms`** on GDN crossing!) | **`0` ops $\tau$ + `0` KS (`Path B`)** or `1` RLWE sample (`Path A`) | **Native** ($\Delta \mid q$ works despite $2 \mid q$ since $\circledast = \operatorname{coeff}_{Z^0}$!) |

---

## 2. Projected-State `Dark-GDN` Adjoint Epoch Verifier (`128×` Witness Compression) $\times$ `Symphony`

### 2.1 Reverse-Time Rank-1 Adjoint Identity (`Theorem 2.1`)

In `Qwen3.5-0.8B` `Dark-GDN`, each of the $H = 16$ heads evolves a $d \times d$ ($d = 128$) fast-weight matrix over $T \in \{64, 256\}$ steps:
$$p_t = S_{t-1}^\top k_t, \qquad u_t = v_t - p_t, \qquad S_t = \alpha_t S_{t-1} + \beta_t k_t u_t^\top, \qquad y_t = S_t^\top q_t \qquad (t = 1, \dots, T).$$
Materializing and proving $S_1, \dots, S_T$ inside ZK requires $T d^2 = 1,048,576$ state scalars per head (`16.78M` scalars across 16 heads at $T=64$). Instead, custodians commit **only** boundary matrices $(S_0, S_T) \in (\mathbb{F}_{p_{61}}^{d \times d})^2$ and per-step 1D vectors $\{(\alpha_t, \beta_t, k_t, v_t, p_t, u_t, q_t, y_t)\}_{t=1}^T$ (`O(T d)` scalars — **`128×` compression** per step matrix). After commitment, Fiat–Shamir squeezes $r, w \leftarrow E^d$ and $\lambda_1, \dots, \lambda_T, \mu_1, \dots, \mu_T \leftarrow E$ over $E = B61\text{Ext}5 = \mathbb{F}_{p_{61}}[X]/(X^5 - X - 5)$ ($|E| = p_{61}^5 \approx 2^{304.94}$):

**Theorem 2.1 ($O(d^2 + T d)$ Projected-State & Reverse-Time Adjoint Completeness and Soundness, `[EXECUTED]`).** *Let $S_0^{\mathrm{true}} := S_0$ and $S_t^{\mathrm{true}} := \alpha_t S_{t-1}^{\mathrm{true}} + \beta_t k_t u_t^\top$ for $1 \le t \le T$. Define:*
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
> **Two Constructive Soundness Traps Caught & Verified in `Suite 2` (`[EXECUTED]`):**
> 1. **Per-Step Matrix Rounding Destroys Rank-1 Compression (`Falsifier P5a/P5b`):** If fixed-point decay $\tilde{\alpha}_t / s_\alpha$ rounds all $d^2$ entries of $S_t$ at *every* step ($s_\alpha S_t = \tilde{\alpha}_t S_{t-1} + \tilde{\beta}_t k_t u_t^\top - R_t$), the elementwise remainder $R_t \in [-s_\alpha/2, s_\alpha/2)^{d \times d}$ generically has **full rank $d$** (`16/16` in `Suite 2`), adding $-\sum_t a_t^\top R_t w$ to the adjoint identity. Allowing the prover to send uncommitted projected vectors $\rho_t = R_t w \in E^d$ after $w$ is squeezed enables **100% forgery of arbitrary false readouts $y_T^*$** (`Falsifier P5b`), whereas committing and range-checking $R_t$ every step re-introduces $T d^2$ witnesses!
> 2. **Readout Dot-Product `Hole B` Wraparound at $C = 8$ on Single-Limb `p61` (`Falsifier P6`):** Deferring matrix division across $C$ steps via $S_t^{\mathrm{num}} = \tilde{\alpha}_t S_{t-1}^{\mathrm{num}} + (D_{t-1} \tilde{\beta}_t) k_t u_t^\top$ ($D_t = s_\alpha^t$, so **$R_t \equiv \mathbf{0}_{d \times d}$ inside the chunk** and rounding occurs **only on 1D crossing vectors** $p_t = \lfloor \tilde{p}_t / (D_{t-1} s_k) \rceil$, $y_t = \lfloor \tilde{y}_t / (D_t s_q) \rceil$) requires **no mod-$p_{61}$ wraparound on $\tilde{y}_C = (S_C^{\mathrm{num}})^\top q_C$**, not merely on $S_C^{\mathrm{num}}$! At $b_\alpha = 6$ ($s_\alpha = 64$) and $d = 128$, $C = 8$ keeps $\|S_8^{\mathrm{num}}\|_\infty \approx 2.8 \times 10^{17} < p_{61}/2 \approx 1.14 \times 10^{18}$ (`57.3 < 60.0` bits), **yet $|\tilde{y}_8|$ reaches $5.37 \times 10^{20} > p_{61}/2$ (`470×` overflow!), wrapping modulo $p_{61}$!**

**Exact No-Wrap Sub-Chunk Theorem (`[EXECUTED]` at $d = 128$):**
Enforcing $C \cdot b_\alpha + b_S + b_q + \log_2 d < 60.98 L - 1$ over an $L$-limb 61-bit CRT basis ($b_\alpha = 6$) yields:
- **$L = 1$ (Single-Limb `p61`, `SubChunk-6`):** $C_{\max} = \mathbf{6}$ (`55.47` bits worst-case $|\tilde{y}_6|$ at $d=128$, **`4.52` bits** worst-case spare margin below $p_{61}/2$, **exact `0` intra-chunk matrix-rounding drift** vs. real-decay recurrence on quantized crossings, `< 1.5` LSBs vs. unquantized `float64`), checkpointing $S_{6m}$ once every 6 steps and folding all checkpoints via `Symphony` into **1 epoch WHIR** (`9.91 ms/step` at $T=256$).
- **$L = 2$ (`(p61, p_Sol61)` `122`-bit CRT, `SubChunk-16`):** $C_{\max} = \mathbf{16}$ (`16×` fewer matrix checkpoints).
- **Full-Epoch WY (`WY-64` / `WY-256`):** Using `7`-limb Garner CRT (`427` bits) or `dark_gdn_continual`'s division-free Neumann WY representation $(I + L)^{-1}(V - K S_0^\top)$ where $S_t$ rescales **once per $T$-step epoch**, **zero intermediate $d \times d$ matrices** appear across all $T$ steps (`5.94 ms/step` at $T=256$).

---

## 3. End-to-End 3-Custodian `Dark-GDN` Architecture & Millisecond Pricing

```mermaid
flowchart LR
  subgraph Cust["Per-Step Online Execution (t = 1..T, 0.96 ms/step on M2 Max)"]
    C1["TM-HSS 0-NTT Read\np_t = S_{t-1}^T k_t (0.655 ms)\n2 MatVecs/head, q = 2^28 * p61"] --> C2["2026/1058 1-Round Po2 Crossing\n4,096 scalars (48.0 KiB wire, 0.30 ms)\n+ 2025/1223 Silent PCG (0.85 KiB seed)"]
    C2 --> C3["In-Place Rank-1 Share Update\nS_t = alpha_t S_{t-1} + beta_t k_t u_t^T\n(0 depth-1 refresh, 0 Switch_big)"]
  end

  subgraph StreamZK["Streaming Adjoint + Symphony Fold (0.605 ms/step)"]
    Z1["Ajtai Commit 1D Vectors + Carries\n98,304 nibbles/step (533x < HoistedB61)\n+ Update mult_epoch[0..2^14)"] --> Z2["B61Ext5 Forward z_t & Backward a_t\nO(T d) Rank-1 Adjoint Scan (0.08 ms)\nZero Intermediate 128x128 Matrices"]
  end

  subgraph EpEnd["Once Per T-Step Epoch (~1.12 s / T)"]
    E1["1 Symphony Folded Witness + Boundary (S_0, S_T)\nWhirPcs61 + Epoch D1b LogUp + FS-Free CP-SNARK\n(4.62 KiB/step @ T=64 | 1.16 KiB/step @ T=256)"]
  end

  C3 --> Z1
  Z2 --> EpEnd
```

### Complete `Qwen3.5-0.8B` (`16 × 128 × 128`) Continual-Learning Step Scorecard

All CPU rows use the **identical calibrated Apple M2 Max (8 Rayon threads, `4.2e9` `FastPrime61` `fmul/s`)** cost model from [`algebraic-substrates-and-vfhe-folding.md`](./algebraic-substrates-and-vfhe-folding.md) and [`traced_matrix_hss_projected_epoch.py`](../spikes/traced_matrix_hss_projected_epoch.py):

| Architecture (`3-of-3` Confidentiality, Public ZK Integrity) | Epoch $T$ | Compute (`ms`) | Crossing (`ms`) | Stream ZK (`ms`) | Epoch-End ZK / $T$ (`ms`) | **Total Wall-Clock (`ms/step`)** | **Speedup vs. `66.5 s` (`vs. 106.6 s`)** | Online 3P Wire / Step | Public Proof / Step |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Measured Baseline (`dark_gdn_continual.rs`)** | `1` | `631.7` | `58,591.1` | — | `7,281.4` | **`66,504.11`** | `1.0×` (`—`) | `~5,376 KiB` | `478.13 KiB` *(state)* |
| **Eager Full-Succinct `HoistedB61 + WhirPcs61`** | `1` | `631.7` | `58,591.1` | — | `47,401.3` | **`106,624.11`** | `0.62×` (`1.0×`) | `~5,376 KiB` | `7,319.80 KiB` |
| **Track 1: `Symphony × HoistedB61` (16-Head Rayon)** | `64` | `140.0` | `520.0` | `280.0` | `176.0` | **`1,117.00`** | `59.5×` (`95.4×`) | `~5,376 KiB` | `9.97 KiB` |
| **Track 1: `Symphony × HoistedB61` (16-Head Rayon)** | `256` | `140.0` | `520.0` | `280.0` | `49.0` | **`989.00`** | `67.2×` (`107.8×`) | `~5,376 KiB` | `2.49 KiB` |
| **Synth. A1: `TM-HSS` + Per-Step Matrix Round (No Adjoint)** | `64` / `256` | `0.655` | `0.300` | `22.94` | `21.41` / `5.35` | **`45.30` / `29.24`** | `1,468×` / `2,274×` | **`48.0 KiB`** | `5.31` / `1.33 KiB` |
| **Synth. A2: `TM-HSS` + Single-Limb `p61` `SubChunk-6` Adjoint** | **`64`** | `0.655` | `0.300` | `4.341` | `18.438` | **`23.73`** | **`2,802×` (`4,493×`)** | **`48.0 KiB`** | **`4.97 KiB`** |
| **Synth. A2: `TM-HSS` + Single-Limb `p61` `SubChunk-6` Adjoint** | **`256`** | `0.655` | `0.300` | `4.341` | `4.609` | **`9.91`** | **`6,714×` (`10,765×`)** | **`48.0 KiB`** | **`1.24 KiB`** |
| **Synth. A3: `TM-HSS` + Full-Epoch `WY` Adjoint (`M2 Max`)** | **`64`** | `0.655` | `0.300` | `0.605` | `17.500` | **`19.06`** | **`3,489×` (`5,594×`)** | **`48.0 KiB`** | **`4.62 KiB`** |
| **Synth. A3: `TM-HSS` + Full-Epoch `WY` Adjoint (`M2 Max`)** | **`256`** | `0.655` | `0.300` | `0.605` | `4.375` | **`5.94`** | **`11,205×` (`17,964×`)** | **`48.0 KiB`** | **`1.16 KiB`** |
| **Synth. A4: `TM-HSS` + `WY` Adjoint on `Riesel-61` Systolic / GPU** | **`64` / `256`** | `< 0.04` | `0.150` | `0.040` | `1.48` / `0.37` | **`1.71` / `0.60`** | **`38,792×` / `110,639×`** | **`48.0 KiB`** | **`4.62` / `1.16 KiB`** |

### Why All Four Pieces Are Simultaneously Necessary

1. **`TM-HSS` + `2026/1058` (`520 ms -> 0.955 ms` online execution):** Replaces `32` full-ring $N=8192$ 3-limb `E2S` decryptions and `240` RLWE mask encryptions with `0`-NTT 89-bit matrix-vector contractions plus a 1-round `Po2` carry extraction on just `4,096` vector coordinates (`48.0 KiB` online wire, `0` depth-1 state refreshes, `0` `IND-CPA-D` cliff leakage over unbounded steps).
2. **`2025/1223` Ring-LPN Silent PCG (`0.85 KiB/step` offline seed):** Supplies the `4,096` correlated $(\mathbb{Z}_{2^{28}}, \mathbb{F}_{p_{61}})$ masks and comparison bits silently from sublinear seeds (`0.64 ms` offline expansion), avoiding multi-gigabyte OT/VOLE preprocessing traffic.
3. **Projected-State Reverse-Time Adjoint (`22.94 ms -> 0.605 ms` streaming ZK):** Collapses per-step Ajtai witness commitment from `52.4M` nibbles (`Track 1`) or `4.29M` nibbles (`Synth. A1`) down to **`98,304` nibbles/step (`533×` reduction)**—eliminating intermediate $128 \times 128$ matrices from the ZK witness altogether.
4. **`Symphony` Commit-and-Open Folding + `B61Ext5` + `Epoch-Wide D1b LogUp` (`7.28 s -> 4.38 ms` amortized opening):** Folds all $T$ step vector claims and exact `D1b` remainder range lookups into **one** epoch-end `WhirPcs61` opening with zero in-circuit Fiat–Shamir hashes and $>128$-bit `[CDHZ25]` QROM soundness.

---

## Primary References

- **[Kim `2026/1569`]** Jaehyung Kim, *Tensor Encodings for SIMD HSS*, IACR ePrint `2026/1569` (2026).
- **[Li–Xing–Yao–Yuan `2025/1223`]** Zhe Li, Chaoping Xing, Yizhou Yao, and Chen Yuan, *Efficient Pseudorandom Correlation Generators over $\mathbb{Z}/p^k\mathbb{Z}$*, IACR ePrint `2025/1223` (2025).
- **[Damgård–Kolby–Orlandi–Pawlak `2026/1058`]** Ivan Damgård, Sebastian Kolby, Claudio Orlandi, and Stanislas Pawlak, *Efficient MPC-Based Modulus Conversion for Threshold FHE Decryption*, IACR ePrint `2026/1058` (2026).
- **[Gentry–Lee `2025/1935`]** Craig Gentry and Yongwoo Lee, *Fully Homomorphic Encryption for Matrix Arithmetic*, IACR ePrint `2025/1935` (Oct 2025).
- **[Chen `2025/1905`]** Binyi Chen, *Symphony: Scalable SNARKs in the Random Oracle Model from Lattice-Based High-Arity Folding*, IACR ePrint `2025/1905` (rev. 2026).
- **[Kim–Li–Lin–Liu `2026/485`]** Jaehyung Kim, Hanjun Li, Huijia Lin, and Zeyu Liu, *SIMD HSS and aHMAC from Interval Encoding with Application to One-Bit-Per-Gate Garbling*, IACR ePrint `2026/485` (2026).
- **[Boyle–Kohl–Scholl `2019/129`]** Elette Boyle, Lisa Kohl, and Peter Scholl, *Homomorphic Secret Sharing from Lattices Without FHE*, Eurocrypt 2019 / IACR ePrint `2019/129`.
