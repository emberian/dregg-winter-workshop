# High-Speed HSS: the `2026/485` Audit, 3-Custodian Rounding Falsifiers and Carry-Extracted Rounding

**Companion falsifier suite:** [`spikes/matrix_hss_rounding_proto.py`](../spikes/matrix_hss_rounding_proto.py) (`python3 spikes/matrix_hss_rounding_proto.py`, four algebraic and adversarial suites).

This note holds three things: the primary-source audit of `2026/485` (with `2026/1854`), the falsifiers that rule
out local rounding for three custodians, and the carry-extracted rounding (`2026/1058`, `Construction R3`) that
replaces it. The matrix-HSS design that uses them (`M1`, `M2`, `TM-HSS`, the `Dark-GDN` epoch and which stack each
workload targets) is in one place,
[`crosspollinated-dark-matrix-hss-vfhe.md`](./crosspollinated-dark-matrix-hss-vfhe.md). Tags follow the README;
`[Simulated]` is a check the spike executes.

**Target.** Carry-extracted rounding is built and runs inside the three-process `Dark-GDN` cluster at
`q = 2^27 · p61` (`dkop27_round_to_p61` in `benches/src/lib.rs`; the per-worker `extract` in
`validation/src/custody.rs`), and its exactness window is `[Mechanized]` (`damgard_divisible_modulus_carry_rounding`,
`readout_exact`). The target is the archived run of that cluster
(`validation/results/validation_headline_<box>.json`, see
[`scaling-and-custody-validation.md`](./scaling-and-custody-validation.md)) recording, per epoch, every rounding
checked bit-exact against the clear recurrence, so the "no cliff over unbounded steps" claim is backed by a step
count that ran rather than by the horizon derivation of §3.3. The rounding is semi-honest there; the active
version (MAC'd opened masks) is the next target, as in the three-process Bonsai path.

---

## Summary

Direct lattice constructions of **Homomorphic Secret Sharing (HSS)** (`BKS19`, ePrint `2019/129`) and **algebraic Homomorphic MACs (`aHMAC`)** (`ILL25a`/`ILL25b`, ePrint `2024/2073`; Kim–Li–Lin–Liu `2026/485`) evaluate bounded-integer computations over secret-shared polynomial ring elements without modulo-$q$ noise growth or FHE bootstrapping. `2026/485` introduced **interval coefficient encoding**, packing $T = \Theta(\sqrt{n})$ integer slots into $R = \mathbb{Z}[X]/(X^n + 1)$ with $\widetilde{O}(\sqrt{n})$ amortized speedups via homomorphic trace (`ClearCoeff`) and share-side ring-switching (`ConvCA`).

The results, each checked in [`matrix_hss_rounding_proto.py`](../spikes/matrix_hss_rounding_proto.py):

1. **Primary-source audit of `2026/485` and four corrections (§1):** the mechanics of depth-independent RLWE-HSS and non-RMS `aHMAC`; which assumptions (circularity, power-RLWE, entropic zero-padded secrets) are structural and which removable; and four errata or gaps: (i) an `OKDM` sign inversion in Construction 8 Eq. (5) (`[Mechanized]` `okdm_2026_485_sign_erratum`), (ii) a $2^S$ vs. $S$ trace divisor in Algorithm 3 (resolved over additive shares by the exact integer floor identity $\lfloor(u_0 + S w)/S\rfloor - \lfloor u_0/S\rfloor = w$), (iii) a cross-term typo in §5.7 `SIMDMultTag`, and (iv) an $R_p \to R_q$ pre-rounding entropy deficit when $2\log_2 p < \log_2 q$ (`168 < 266` bits), closed at zero communication by a shared pre-rounding mask $\mathrm{PRF}_q(K, \text{id}) \in R_q$.
2. **Matrix-HSS (§2, a pointer):** naive local extraction on authenticated shares $\langle s(X) \cdot z(X) \rangle$ fails for non-constant $s(X)$ (`Falsifier M0`); the constructions that keep all $d^2$ cross-terms (`M1`, `M2`) and their bivariate successor `TM-HSS` are in the design note.
3. **3-custodian (`t = 2` of `3`) rounding cliff, `IND-CPA-D` key recovery and the `2026/1058` fix (§3):**
   - **Irwin–Hall constant failure (`Falsifier R1`):** non-interactive $k$-party local deterministic rounding over uniform mod-$q$ shares fails with exact asymptotic probability $1 - \mathrm{Vol}_{k-1}$ per coefficient even as $\Delta = q/p \to \infty$: **`0`** for $k=2$, **`1/4`** for $k=3$, **`1/3`** for $k=4$. Pairwise zero-sum PRF masks protect honest majority $(t=1, k=3)$ only, never dishonest majority $(t=2, k=3)$.
   - **Distributed-rounding `IND-CPA-D` attacks (`Falsifier R2`):** a corrupted custodian $P_0$ knows its exact remainder $r_{0,j} = t_{0,j} \bmod_{\pm} \Delta$, so boundary-zone events leak exact linear half-spaces $e_j(s) \gtrless \tau$ on static evaluation-key noise **even on steps with no rounding error** (`[Mechanized]` `zero_error_halfspace_leakage`). Unauthenticated active share-shifting recovers a 16-dimensional ternary secret in `88` queries (`[Simulated]`).
   - **What local rounding would need, and the fix (`Construction R3`):** keeping passive cliff leakage below $2^{-80}$ over a horizon of $N_{\text{tot}}$ roundings forces $\log_2 q$ to grow with $\log_2 N_{\text{tot}}$ (`183` bits for 1-hop and `297` for multi-hop crossings at $N_{\text{tot}} \approx 2^{44.69}$, `[Modeled]`), and local dithering only makes it worse. `2026/1058` MPC modulus conversion with $q = \Delta \cdot t$ ($\Delta \mid q$ annihilates the 3-party wrap $c_{\text{wrap}} q \equiv 0 \pmod \Delta$) works for a **3-custodian dishonest majority** at **`85–89`-bit** $q$ with **no** cliff leakage at any horizon.
4. **`aHMAC` epoch weld (§4):** proving the `aHMAC` equation in a public SNARK is forgeable under key-holder/host collusion (`Falsifier W1`); a threshold-delayed ephemeral key (`Construction W2`) gives public post-anchor audit against a malicious host plus up to `2-of-3` colluding custodians.

---

## 1. Deep Audit of `2026/485` (SIMD HSS & SIMD `aHMAC`) and `2026/1854` (NTRU-HSS)

### 1.1 Depth-Independent RLWE-HSS Without Bootstrapping (`BKS19` + `2026/485` §§4–5)

Let $R = \mathbb{Z}[X]/(X^n + 1)$ for $n$ a power of two, and let $q = p \cdot \Delta$ with $p, \Delta \in \mathbb{Z}_{>0}$. Let $\mathbf{s} = (1, s) \in R^2$ with short secret $s \leftarrow D_{\text{sk}}$ ($\|s\|_\infty \le B_{\text{sk}}$). Direct RLWE-HSS (`BKS19` §3–4) separates **input ciphertexts** (which live in $R_q^{2 \times 2}$ and carry RLWE noise) from **intermediate memory shares** (which live in $R_p^2$ and are **exact, noiseless subtractive shares over $R$**):

- **Memory Share Invariant:** Every intermediate wire $y \in R$ ($\|y\|_\infty \le B$) is held by $P_0, P_1$ as $\mathbf{t}_0, \mathbf{t}_1 \in R_p^2$ (centered coefficients in $(-p/2, p/2]$) satisfying exact ring equality without mod-$p$ wraparound:
  $$\mathbf{t}_1 - \mathbf{t}_0 = \mathbf{s} \cdot y = (y,\ s \cdot y) \quad \text{over } R = \mathbb{Z}[X]/(X^n + 1).$$
- **KDM / Circular Input Ciphertext (`OKDM`):** Given $\mathrm{pk} = (a, b = s a + e) \in R_q^2$, an input $x \in R$ ($\|x\|_\infty \le B$) is encrypted as $\mathrm{ct}_{s,x} \in R_q^{2 \times 2}$ satisfying:
  $$\mathrm{ct}_{s,x} \cdot \mathbf{s}^\top \equiv \Delta \cdot \begin{pmatrix} x \\ s \cdot x \end{pmatrix} + \mathbf{e}_x \pmod{q}, \qquad \|\mathbf{e}_x\|_\infty \le B_{\text{ct}}.$$
- **Why Parameters Are Independent of Circuit Depth:** To multiply a memory share $\langle \mathbf{s} \cdot y \rangle$ by an input ciphertext $\mathrm{ct}_{s,x}$ (an RMS multiplication), each party locally evaluates $\mathbf{u}_b = \mathrm{ct}_{s,x} \cdot \mathbf{t}_b \bmod q$. Because $\mathbf{t}_1 - \mathbf{t}_0 = (y, sy)$ holds *over $R$ without noise*,
  $$\mathbf{u}_1 - \mathbf{u}_0 \equiv \Delta \cdot \begin{pmatrix} x y \\ s x y \end{pmatrix} + \mathbf{e}_x \cdot y \pmod{q}.$$
  Crucially, the error term $\mathbf{e}_x \cdot y$ depends **only on the current wire magnitude $\|y\|_\infty \le B$ and fresh input noise $\|\mathbf{e}_x\|_\infty$**, never on the multiplicative depth $D$! Each party immediately annihilates $\mathbf{e}_x \cdot y$ at *every* gate via local deterministic rounding + pseudorandom re-sharing:
  $$\mathbf{t}'_b = \left\lfloor \frac{\mathbf{u}_b + \mathbf{r}_{q,\text{id}} \bmod q}{\Delta} \right\rceil + \mathbf{r}_{p,\text{id}} \bmod p.$$
  By `BKS19` Lemmas 1–2:
  1. **Distributed Rounding (`mod q -> mod p`):** Writing $u_{0,j} + r_{q,j} = \Delta z_{0,j} + \rho_j$ with uniform $\rho_j \in [-\Delta/2, \Delta/2)$, rounding succeeds on all $n$ coordinates iff $\rho_j - (\mathbf{e}_x y)_j \in [-\Delta/2, \Delta/2)$, failing with probability $\le n(\|\mathbf{e}_x y\|_\infty + 1)/\Delta$.
  2. **Modulus Lifting (`mod p -> exact R`):** Because $\mathbf{r}_{p,\text{id}} \in R_p^2$ re-randomizes $\mathbf{t}'_0$ uniformly in $(-p/2, p/2]^{2n}$, no coefficient wraps modulo $p$ as long as $\mathbf{t}'_0 + (xy, sxy) \in (-p/2, p/2]^{2n}$, failing with probability $\le n(\|s x y\|_\infty + 1)/p$.

### 1.2 How `aHMAC` Evaluates Arbitrary Bounded-Integer Circuits Locally (`ILL25a` + `2026/485` §§5.4–5.6)

Plain RLWE-HSS is restricted to RMS programs because neither party knows $x$ or $y$ in the clear, preventing local multiplication of two memory shares $\langle s x \rangle \cdot \langle s y \rangle$. In `aHMAC`, roles are asymmetric: the **Evaluator** ($P_1$) holds cleartext wire values $x, y \in R$ alongside tags $\sigma_x = s x + k_x, \sigma_y = s y + k_y$ over $R$, while the **Authenticator** ($P_0$) holds secret $s$ and keys $k_x, k_y \in R$ *without* knowing $x$ or $y$. Expanding $( \sigma_x - s x )( \sigma_y - s y ) = k_x k_y$ over $R$ yields the exact quadratic identity:
$$k_x \cdot k_y = \sigma_x \sigma_y - s(\sigma_x y + \sigma_y x) + s^2 (x y).$$
Publishing the Circular-Power-RLWE (`cPRLWE`) evaluation tuple $\mathrm{pd} = (a,\ b = s a + e_1,\ c = s^2 a + e_2 + \Delta s) \in R_q^3$ allows non-interactive gate evaluation of **arbitrary arithmetic circuits** (unbounded fan-in/depth, non-RMS):
- **Evaluator (`EvalTag`):** Computes $d_1 = a \sigma_x \sigma_y - b(\sigma_x y + \sigma_y x) + c(x y) \bmod q$.
- **Authenticator (`EvalKey`):** Computes $d_0 = a k_x k_y \bmod q$ (using zero knowledge of $x, y$).

Their difference modulo $q$ isolates $\Delta s (x y)$ up to bounded RLWE noise:
$$d_1 - d_0 \equiv \Delta \cdot s(x y) - e_1(\sigma_x y + \sigma_y x) + e_2(x y) \pmod{q}.$$
Since $\|\sigma_x\|_\infty, \|\sigma_y\|_\infty \le p/2 + \|s x\|_\infty$, the noise satisfies $\|e_{\text{mult}}\|_\infty = O(n \cdot p \cdot B \cdot B_{\text{err}})$. Setting $\Delta \gg n \cdot p \cdot B \cdot B_{\text{err}} \cdot 2^\kappa$ (costing $\log_2 p$ extra bits in $q$ compared to HSS) lets both parties locally round $\lfloor (d_b + r_q)/\Delta \rceil + r_p \bmod p$ to obtain $\sigma_z = s(xy) + k_z$ over $R$.

### 1.3 Interval Coefficient Encoding & Share-Side Ring-Switching (`2026/485` §4)

Because HSS/aHMAC shares must remain coefficient-bounded in $R$ (ruling out $\mathbb{Z}_p$ NTT slot splitting, whose lifted integer coefficients explode as $p^D$ with depth $D$), `2026/485` packs $T \le \sqrt{n/2}$ bounded integers $\mathbf{x} \in [B]^T$ directly into polynomial coefficients with stride $S \ge T$ ($S$ a power of two, $S T \le n/2$):
$$E_{\mathbf{x}}^A(X) = \sum_{i=0}^{T-1} x_i X^i, \qquad E_{\mathbf{y}}^B(X) = \sum_{j=0}^{T-1} y_j X^{(S-1)j}, \qquad E_{\mathbf{z}}^C(X) = \sum_{i=0}^{T-1} z_i X^{S i}.$$
In the product $E_{\mathbf{x}}^A(X) \cdot E_{\mathbf{y}}^B(X) = \sum_{i,j} x_i y_j X^{i + (S-1)j}$, the exponent $i + (S-1)j \equiv i - j \pmod S$ is divisible by $S$ **if and only if $i = j$**, placing the Hadamard product $x_i y_i$ at $X^{S i}$ (`Type C`). Iterative SIMD evaluation then runs two share-side conversions:
1. **`ClearCoeff_S` ($\log_2 S$ key-switches):** Applies the cyclotomic trace $\mathrm{Tr}_{R / \mathbb{Z}[X^S]/(X^n+1)}$ via $\log_2 S$ automorphisms $\varphi_\ell: X \mapsto X^{n/2^\ell + 1}$, zeroing all degrees $k \not\equiv 0 \pmod S$.
2. **`ConvCA` (`Type C -> Type A` via Share-Side Ring-Switching, `1` key-switch):** Because $X^S \mapsto X$ is *not* an automorphism of $R = \mathbb{Z}[X]/(X^n+1)$ ($S$ is even), the parties switch keys on $\langle \mathbf{s} \cdot E_{\mathbf{z}}^C \rangle_R$ from $s$ to $s' = (\tilde{\psi}(s))_R$, where $\tilde{\psi}: X \mapsto X^S$ *is* an automorphism of the odd-order cyclic ring $R' = \mathbb{Z}[X]/(X^{n'} - 1)$ ($n' = n + 1$, $\gcd(S, n') = 1$). When $\deg(s') + \deg(E_{\mathbf{z}}^C) < n$ and $\deg(s) + \deg(E_{\mathbf{z}}^A) < n'$, the share equality $\langle s' E_{\mathbf{z}}^C \rangle_1 - \langle s' E_{\mathbf{z}}^C \rangle_0 = s' E_{\mathbf{z}}^C$ holds *in $\mathbb{Z}[X]$ with zero wraparound*, allowing both parties to view their shares in $R'$, apply $\tilde{\psi}^{-1}: X \mapsto X^{S^{-1} \bmod n'}$ locally, and reduce back to $R$.

### 1.4 Four Primary-Source Errata & Fixes Checked in `matrix_hss_rounding_proto.py`

> [!IMPORTANT]
> Line-by-line algebraic verification (`Suite 1` of [`matrix_hss_rounding_proto.py`](../spikes/matrix_hss_rounding_proto.py)) uncovered four concrete issues in `2026/485` that an implementation must fix:
> 1. **`OKDM` Sign Inversion (`2026/485` Construction 8, Eq. 5, p.29; `[Mechanized]` `okdm_2026_485_sign_erratum`):** Defining $\mathrm{ct}_{s,x} = \begin{pmatrix} -c_1' & c_1 \\ c_2' & -c_2 \end{pmatrix}$ with $c_1' = r_1 b + e_1' + x\Delta$ and $c_2 = r_2 a + e_2 + x\Delta$ evaluates $\mathrm{ct}_{s,x} \cdot (1, s)^\top$ to $-\Delta(x, sx)^\top + \text{err}$ (negating every input!), contradicting p.30's proof. Using `BKS19` Fig. 4 signs $\begin{pmatrix} b r_1 + e_1' + \Delta x & -a r_1 + e_1 \\ b r_2 + e_2' & -a r_2 + e_2 + \Delta x \end{pmatrix}$ restores $+\Delta(x, sx)^\top$.
> 2. **Trace Scaling Factor $2^S$ vs. $S$ (`2026/485` Algorithm 3, p.21):** Summing $u \leftarrow u + \mathrm{Aut}_{\varphi_i}(u)$ across $\log_2 S$ loop iterations multiplies surviving coefficients by $2^{\log_2 S} = S$, **not** $2^S$ (at $S=64$, $2^{64} \neq 64$). Moreover, dividing unaligned shares $u_1 - u_0 = S \cdot w$ over $\mathbb{Z}$ without introducing rounding error is achieved *exactly* via Python/integer floor division $\lfloor u_b / S \rfloor$, since $\lfloor (u_0 + S w)/S \rfloor - \lfloor u_0 / S \rfloor = w$ holds **identically for all $u_0, w \in \mathbb{Z}$**.
> 3. **`SIMDMultTag` Cross-Term Typo (`2026/485` §5.7, p.40):** Prose writes $b \cdot (x \langle x \rangle_1 + y \langle y \rangle_1)$ instead of $b \cdot (x \langle y \rangle_1 + y \langle x \rangle_1)$ (cf. `2024/2073` Construction 10, p.67).
> 4. **Pre-Rounding $R_p \to R_q$ Entropy Deficit (`2026/485` Construction 1, p.19):** `2026/485` only adds $\mathrm{PRF}(K, \text{id}) \in R_p$ *after* rounding $\lfloor (\mathrm{evk} \cdot \langle \mathbf{s} v \rangle_b)/\Delta \rceil$. In `aHMAC` ($\log_2 p = 84$, $\log_2 q = 266$), the input share pair in $R_p^2$ carries only $168 n < 266 n$ bits of entropy—insufficient to make $\mathrm{evk} \cdot \langle \mathbf{s} v \rangle_0 \bmod q$ statistically uniform over $R_q$! Adding a shared pseudorandom $\mathbf{r}_q \leftarrow \mathrm{PRF}_q(K, \text{id} \parallel 0) \in R_q$ **before** dividing by $\Delta$ costs `0` wire bytes and `1` ring addition while making `BKS19` Lemma 1 hold unconditionally.

### 1.5 Assumptions Taxonomy & NTRU Ciphertext Compression (`2026/1854`)

| Assumption / Overhead | Where Used in `2026/485` | Removable? | Exact Mechanism & Cost |
|---|---|---|---|
| **Circular Security (`cRLWE`)** | Constant-size `CC.evk`, `CA.evk`, `aHMAC.pd` | **Yes** (bounded depth $D$) | Level-indexed secrets $s^{(0)}, \dots, s^{(D)}$ (`2024/2073` Constr. 11); `evk` scales as $O(D)$. |
| **Power-RLWE (`(a, sa+e_1, s^2 a + e_2)`)** | `aHMAC` & 1-bit/gate GC | **Yes** | Split wire secret $(s_L^{(j)}, s_R^{(j)})$ with $c = s_L s_R a + e_2 + \Delta s^{(j+1)}$ (`e_2` smudges $s_L e_{1,R}$, `2024/2073` Lemma 15); $\sim 2\times$ tag/compute cost under plain `RLWE`. |
| **Entropic Zero-Padded Secret (`D_sk`)** | `ConvCA` wrap-freedom ($R \leftrightarrow R'$) | **Yes** (for Matrix-HSS/aHMAC) | Zeroes $T^2$ of $n$ coords ($25\%$ at $n=2^{14}, T=64$). **Eliminated** by the subring-secret / module-GEMM construction `M2` ([design note](./crosspollinated-dark-matrix-hss-vfhe.md) §1.5). |
| **4-Element RLWE `OKDM` Ciphertexts** | Input encryption $\mathrm{ct}_{s,x} \in R_q^{2 \times 2}$ | **Compressible $2\times\text{–}4\times$** | Dedicated NTRU DKG + HSS-MtA (`2026/1854` §§3–4, Table 2): $h = f^{-1} g \in R_q$ encrypts in **1 ring element** $c = p(hs+e)+m \in R_q$ (`6–95 KB`) with linear $f \cdot c$ decryption! |

---

## 2. Matrix-HSS Constructions (moved)

`Falsifier M0`: in 1D $R = \mathbb{Z}[X]/(X^n+1)$, a single `HSS.Mult` of encoded $W(X)$ and $\tilde{x}(X)$ gives $\langle \mathbf{s}(X) \cdot z(X) \rangle$; the first component reads $(Wx)_i$ off in zero automorphisms, but the second holds the negacyclic convolution of $s$ with every off-diagonal coefficient of $z$, so $\Pi_{\text{local}}(\langle s \cdot z \rangle) \neq \langle s \cdot \Pi_{\text{local}}(z) \rangle$ whenever $\deg s > 0$ (`[Simulated]`, Suite 2). The two constructions that keep the $d^2$ cross-terms as the matrix product, the reversed-column `M1` (`[Mechanized]` `reversed_col_dual_readout`, `reversed_col_rank1_update`) and the subring-secret module-GEMM `M2`, are in [`crosspollinated-dark-matrix-hss-vfhe.md`](./crosspollinated-dark-matrix-hss-vfhe.md) §1.3–1.5, beside the traced-axis `TM-HSS` that the three-process cluster runs.

---

## 3. 3-Custodian Dishonest-Majority (`t = 2` of `3`) Rounding & Adaptive Cliff Security

### 3.1 Why Naive 3-Party Local Rounding Fails at Rate `1/4` Even as $\Delta \to \infty$ (`Falsifier R1`, `[Simulated]`)

In 3-custodian dark custody, confidentiality must hold against **any $t = 2$ colluding custodians** (`3-of-3` threshold). Consequently, any 2 shares $(t_0, t_1) \in \mathbb{Z}_q^2$ of $t_0 + t_1 + t_2 \equiv \Delta m + e \pmod q$ ($q = \Delta p$) must be marginally uniform and independent over $\mathbb{Z}_q$. Writing $t_i = \Delta z_i + r_i$ with $r_i \in [-\Delta/2, \Delta/2)$, both $u_0 = r_0/\Delta$ and $u_1 = r_1/\Delta$ are **independent** $\mathrm{Unif}[-1/2, 1/2)$ variables, while $r_2 = (e - r_0 - r_1) \bmod_{\pm} \Delta$. Even in the noiseless limit $e/\Delta \to 0$:
$$z_0 + z_1 + z_2 \equiv m \pmod p \iff r_0 + r_1 + r_2 = 0 \iff |u_0 + u_1| \le \frac{1}{2}.$$
Over $[-1/2, 1/2)^2$, the two corner triangles $u_0 + u_1 > 1/2$ and $u_0 + u_1 < -1/2$ each have area $\frac{1}{2}(\frac{1}{2})(\frac{1}{2}) = \frac{1}{8}$, proving an **exact asymptotic per-coefficient failure rate of $1/4 = 25.0\%$** for $k = 3$ parties (and $1 - \int_{-1/2}^{1/2}(\frac{3}{4}-s^2)\,ds = \mathbf{1/3 \approx 33.3\%}$ for $k = 4$ parties; measured in `Suite 3` as `0.2557`, `0.2593`, `0.2467` at $\log_2 \Delta \in \{16, 32, 64\}$, and `0.3297` for $k=4$). Across an $n = 8192$ ring, $(3/4)^{8192} \approx 2^{-3400}$: **non-interactive 3-party local deterministic rounding fails with probability $1 - 2^{-3400}$**. Moreover, pairwise zero-sum PRF masks ($\pm R_{01} \pm R_{02} \pm R_{12}$) fail dishonest-majority security because any 2 colluding custodians hold **all three** pairwise keys $(K_{01}, K_{02}, K_{12})$.

### 3.2 Distributed-Rounding `IND-CPA-D` Key Recovery (`Falsifier R2`)

The one-coordinate half-space law below is `[Mechanized]` as `zero_error_halfspace_leakage` (`lean/Hfhss/CryptanalysisFalsifiers.lean`): with both remainders in range, zero-error agreement of the joint rounding holds iff $2(r_0 + r_1) < \Delta$, an exact linear bound on the other party's remainder. The step and query counts are `[Simulated]`.

Even in 2-party HSS/aHMAC (or 2-cluster replicated evaluation), setting statistical correctness to a conventional $\kappa = 40$ (`2026/485` §7.1; `2026/1854` §6) creates a **continual-learning secret-leakage channel** when downstream outputs are observed over many steps:

1. **Insider Remainder Knowledge (Zero-Error Half-Space Leakage):** Unlike an external FHE observer, a corrupted custodian $P_0$ **holds $t_0$ and knows its exact fractional remainder $r_{0,j} = t_{0,j} \bmod_{\pm} \Delta \in [-\Delta/2, \Delta/2)$ on every single gate**. In `KeySwitch(evk, <s*v>)` and `aHMAC.Mult`, the evaluation keys (`CC.evk`, `CA.evk`, `aHMAC.pd`) contain **static RLWE errors $e_{\text{evk}}$ fixed at `Setup`**. Whenever $r_{0,j}$ lands within $B_e$ of $-\Delta/2$ (say $r_{0,j} = -\Delta/2 + \tau$ for $|\tau| \le B_e$, occurring at rate $2 B_e / \Delta$):
   - A downstream $+1$ rounding discrepancy reveals $e_j(s) > \tau$.
   - **Crucially, even when ZERO rounding error occurs**, the *absence* of a discrepancy reveals the exact linear half-space inequality $e_j(s) \le \tau$! In `Suite 3` (`Falsifier R2b`), passive $P_0$ recovers the exact static noise scalar in `661` steps while observing only `9` actual rounding errors—the other `652` steps narrow the feasible polytope via error-free boundary-zone passes!
2. **Active Share-Shift Binary Search (`88` Queries for Full Key Recovery):** If $P_0$ is actively malicious and outputs open without prior MAC/ZK verification, $P_0$ chooses $t_{0,j} = -\Delta/2 - \text{mid}$ to binary-search $e_j(s) \in [-B_e, B_e]$ in $\lceil \log_2(2 B_e + 1)\rceil \le 6$ queries per coordinate (`88` total queries to recover the full 16-dimensional ternary secret $s$ in `Falsifier R2a`).

### 3.3 The Modulus Local Rounding Would Need, Why Dithering Fails, and the `2026/1058` Fix

The derivation is a parameter bound, not a run. As a worked size, take a $M = 10^6$-step horizon on a 36-layer `Gated DeltaNet` stack ($3,456$ ring roundings/step at $n = 8192 \implies N_{\text{tot}} = 10^6 \times 3456 \times 8192 \approx 2^{44.69}$ scalar roundings). No run of that length exists; the table states what each regime would require for it. Conditioned on $r_{0,j}$ never entering the $\pm \|e\|_\infty$ boundary strip across all $N_{\text{tot}}$ operations, rounded shares are **100% deterministic and independent of $e(s)$**; hence whole-run passive TVD is bounded by $N_{\text{tot}} (\|e\|_\infty + 1)/\Delta$.

- **Why Independent Local Dithering Cannot Shrink $q$:** Any unshared local dither $\eta_b$ adds to the secret noise $e \mapsto e + \eta_0 - \eta_1$, strictly increasing $\|e\|_\infty$ and *raising* boundary-crossing probability, while shared PRF dither $\eta_1 = \eta_0$ is already absorbed into uniform $r_0 \in [-\Delta/2, \Delta/2)$ (matching the universal $\Omega(|e|/\Delta)$ non-interactive rounding lower bound of `[DKK18]`).
- **Exact Fix for 3-Custodian Dishonest Majority (`Damgård–Kolby–Orlandi–Pawlak 2026/1058`, `Construction R3`):** Choose $q = \Delta \cdot t$ (`t = p_0 = 2^{61} - 376831`). Because $\Delta \mid q$, when 3 custodians locally reduce their mod-$q$ shares $x_i \bmod \Delta$, the unknown 3-party wrap multiple $c_{\text{wrap}} q = c_{\text{wrap}} \Delta t$ **vanishes identically modulo $\Delta$**, yielding an exact 3-party sharing $[e + \text{bias}]_\Delta$! Running `2026/1058` `Po2-Modulus-Conversion` ($\Delta = 2^{28}$, **1 round**, `1` masked opening + `1` preprocessed bit) or `Prime-Modulus-Conversion` ($\beta = 2$, **2 rounds**, degree-3 Lagrange carry polynomial $P_2(\theta) \in \mathbb{F}_t[\theta]$, `3` scalar openings) extracts the exact carry, supports **3-of-3 dishonest majority**, and has **no rounding-cliff leakage at $\log_2 q = 85\text{–}89$ bits** (`[Mechanized]` `damgard_divisible_modulus_carry_rounding` and `damgard_carry_quotient_eq`: the carry is at most 2 and the rounding is exact mod `t`; the deployed `q = 2^27 · p61` readout window is `readout_exact`). The horizon only enters the local-rounding rows:

| Rounding Regime (worked size $N_{\text{tot}} = 2^{44.69}$, `[Modeled]`) | Custodians (`t < k`) | Online Rounds / Crossing | Required $\log_2 \Delta$ | Required $\log_2 q$ | Whole-Run Cliff Leakage (`TVD`) |
|---|---|---|---|---|---|
| **Naive 64-Bit Local Rounding** ($\log_2 p = 32, \log_2 \Delta = 32$) | `1-of-2` only | `0` | `32` | `64` | **`~1.0` (fails every ~151 steps; key recovery)** |
| **1-Hop Crossing Local HSS** ($t = 2^{32}$, $\|e\|_\infty \le 2^{26}$) | `1-of-2` only | `0` | `151` | **`183` (`3×61b` RNS)** | **`< 2^{-80}`** (passive) |
| **Multi-Hop Unbounded-Depth Local HSS** ($\|s y\|_\infty \le 2^{21}$) | `1-of-2` only | `0` | `151` ($\log_2 p = 146$) | **`297` (`5×60b` RNS)** | **`< 2^{-80}`** (passive) |
| **Threshold BFV Noise Flooding** (earlier single-server prototype, $E = 2^{111}$) | **`2-of-3`** | `1` | `122` (for $1$-step $2^{-41}$) | **`203–244` (`3–4×61b`)** | Needs $+20\text{–}40$ bits for $10^6$-step $< 2^{-80}$ |
| **`2026/1058` MPC Carry-Extracted Rounding (`Construction R3`)** | **`2-of-3`** | **`1` (`Po2`) / `2` (`Prime`)** | **`24–28`** ($\|e\| < \Delta/4$) | **`85–89` (`2` limbs, $N=4096$)** | **`0` (exact carry cancellation, any horizon)** |

---

## 4. The `aHMAC` Epoch Weld

### 4.1 Auditing the `DV-NIZK -> Public NIZK` Epoch Weld (`Falsifier W1` vs. `Construction W2`)

Can an untrusted host run `SIMD/Matrix aHMAC` online at near-zero overhead and emit a lightweight epoch SNARK proving the `aHMAC` verification equation publicly? Our audit separates a **fatal naive trap** from a **sound threshold-delayed construction**:

> [!WARNING]
> **Refutation of Naive `DV -> Public` SNARK Weld (`Falsifier W1`, `[Simulated]`):**
> Suppose a designated verifier holds `sk = (s, key_2)` committed in `com_sk` and proves in ZK:
> $$\mathcal{R}_{\text{naive}}: \exists (s, \text{key}_2) \text{ opening } \mathrm{com}_{\text{sk}} \text{ s.t. } \sigma_z = s \cdot z^* + \mathrm{EvalKey}((s, \text{key}_2), C, \text{id}).$$
> 1. **Collusion Forgery:** `aHMAC` possesses *key-holder forgeability*: if the key-holder colludes with the host, they compute $k_C = \mathrm{EvalKey}(\text{sk}, C, \text{id})$ and set $\sigma_{z^*}^{\text{forge}} := s \cdot z^* + k_C$ for **any false output $z^* \neq C(x)$**, satisfying $\mathcal{R}_{\text{naive}}$ with probability `1`!
> 2. **`EvalKey` Circuit Trap:** Even for an honest key-holder, proving $k_C = \mathrm{EvalKey}(\text{sk}, C, \text{id})$ inside a SNARK requires proving $|C|$ ring multiplications and integer roundings $\lfloor a k_1 k_2 / \Delta \rceil$—re-introducing the exact $O(|C|)$ BEHZ/rounding proof bill that `aHMAC` was meant to avoid!

**Sound `Threshold-Delayed Ephemeral aHMAC` Epoch Weld (`Construction W2`, `[Simulated]`):**
Both obstacles disappear under our 3-custodian model whenever **at least 1 of 3 custodians is honest during the epoch** (`t = 2` of `3`) and `aHMAC` authenticates **masked wire values** $\bar{x} = x \oplus r$ (as in `2026/485` §6 `SIMD2PC`, where $r$ is hidden under an independent HSS/FHE key $s_{\text{HSS}}$):
1. **Epoch Setup:** The 3 custodians threshold-sample an ephemeral epoch key $s^{(e)} = s_0 + s_1 + s_2$, $[ (s^{(e)})^2 ]_i$ (via pairwise ring-OLE), and per-custodian PRF seeds $\text{key}_{2,i}^{(e)}$, publishing $\mathrm{evk}^{(e)}$ and per-custodian hash commitments $\mathrm{com}_i^{(e)} = H(s_i^{(e)}, \text{key}_{2,i}^{(e)})$. No subset of $\le 2$ custodians + host knows $s^{(e)}$.
2. **Zero-SNARK Online Execution & Ledger Anchor:** Throughout epoch $e$, the host evaluates `EvalTag` locally (`3` NTT-GEMMs/layer in Matrix-`aHMAC`, `0` custodian interaction, `0` range/rescale commitments) and posts a binding digest $d^{(e)} = H(\bar{z}^{(e)}, \sigma_z^{(e)})$ to the public ledger.
3. **Post-Anchor Ephemeral Key Reveal:** Once $d^{(e)}$ is finalized on-ledger, the 3 custodians **open** $(s_i^{(e)}, \text{key}_{2,i}^{(e)})$ against $\mathrm{com}_i^{(e)}$ (rotating to fresh $\text{sk}^{(e+1)}$ for epoch $e+1$). Opening $\text{sk}^{(e)}$ leaks **zero** information about $x$ (since $\bar{x} = x \oplus r$ was already public to the host!), while allowing **any public verifier** to check $\sigma_z^{(e)} \stackrel{?}{=} s^{(e)} \bar{z}^{(e)} + \mathrm{EvalKey}(\text{sk}^{(e)}, C, \text{id})$ deterministically in cleartext (`1` GEMM/layer, or succinct STARK over cleartext `EvalKey`)!
- **Exact Trust Boundary:** Unforgeable against **Malicious Host + up to 2-of-3 Colluding Custodians**. Against **full 3-of-3 Custodian + Host Collusion prior to ledger anchor**, *no* secret-key MAC can remain sound; full-collusion public integrity requires execution SNARKs (`HoistedB61 + Coset-NTT PCS` or `EinSumcheck`).

The latency, bandwidth and trust comparison of the stacks these pieces compose into (`2026/485` SIMD HSS, `M1`,
`M2`, pure SPDZ, `HoistedB61`) and which workload each targets is in the design note,
[`crosspollinated-dark-matrix-hss-vfhe.md`](./crosspollinated-dark-matrix-hss-vfhe.md) §4.
