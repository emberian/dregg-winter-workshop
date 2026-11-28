# High-Speed Homomorphic Secret Sharing, SIMD/Matrix `aHMAC`, 3-Custodian Distributed Rounding, and Hybrid Encrypted State Custody

**Companion executable prototype & falsifier suite:** [`spikes/matrix_hss_rounding_proto.py`](../spikes/matrix_hss_rounding_proto.py) (`python3 spikes/matrix_hss_rounding_proto.py` — zero external dependencies, `exit 0` across all 4 algebraic and adversarial test suites).

---

## Executive Summary

Direct lattice constructions of **Homomorphic Secret Sharing (HSS)** (`BKS19`, ePrint `2019/129`) and **algebraic Homomorphic MACs (`aHMAC`)** (`ILL25a`/`ILL25b`, ePrint `2024/2073`; Kim–Li–Lin–Liu `2026/485`) evaluate bounded-integer computations over secret-shared polynomial ring elements without modulo-$q$ noise growth or FHE bootstrapping. Recently, `2026/485` introduced **interval coefficient encoding**, packing $T = \Theta(\sqrt{n})$ integer slots into $R = \mathbb{Z}[X]/(X^n + 1)$ and achieving $\widetilde{O}(\sqrt{n})$ amortized speedups via homomorphic trace (`ClearCoeff`) and share-side ring-switching (`ConvCA`).

This note audits `2026/485`, `2026/1854` (dedicated NTRU DKG and HSS-based MtA), `2025/1935` (Gentry–Lee multivariate-trace matrix FHE), and `2026/1058` (Damgård–Kolby–Orlandi–Pawlak MPC modulus conversion), and establishes four concrete results verified in [`matrix_hss_rounding_proto.py`](../spikes/matrix_hss_rounding_proto.py):

1. **Primary-Source Audit of `2026/485` & Four Exact Corrections (§1):** We extract the exact mechanics of depth-independent RLWE-HSS and non-RMS `aHMAC`, classify which assumptions (circularity, power-RLWE, entropic zero-padded secrets) are structural vs. removable, and catch four primary-source errata/gaps in `2026/485`: (i) an `OKDM` sign inversion in Construction 8 Eq. (5), (ii) a $2^S$ vs. $S$ trace divisor in Algorithm 3 (resolved over additive shares via the exact integer floor identity $\lfloor(u_0 + S w)/S\rfloor - \lfloor u_0/S\rfloor = w$), (iii) a cross-term typo in §5.7 `SIMDMultTag`, and (iv) an $R_p \to R_q$ pre-rounding entropy deficit when $2\log_2 p < \log_2 q$ (`168 < 266` bits), closed at zero communication cost by adding a shared pre-rounding mask $\mathrm{PRF}_q(K, \text{id}) \in R_q$.
2. **Matrix-HSS, Zero-Automorphism `Gated DeltaNet` State Updates, & Module-GEMM Matrix-`aHMAC` (§2):**
   - **Refutation (`Falsifier M0`):** Naive local extraction of target coefficients on authenticated shares $\langle \mathbf{s}(X) \cdot z(X) \rangle$ **fails identically** for non-constant $s(X)$ because polynomial multiplication convolves $s(X)$ with off-diagonal cross-terms.
   - **Construction `M1` (1D Reversed-Column Matrix-HSS):** Whereas `2026/485` discards $T^2 - T$ cross-terms to isolate a Hadamard product, encoding $W \in \mathbb{Z}^{d \times d}$ in reversed-column order $\widehat{E}_W(X) = \sum_{i,j} W_{i,j} X^{(i+1)d - j}$ turns those $d^2$ cross-terms *into* the dense matrix product. A $64 \times 64$ matrix-vector product compresses from $64$ ciphertexts and $64$ `HSS.Mult` calls in `2026/485` to **1 ciphertext and 1 `HSS.Mult`**, yielding a **`13.2×` CPU speedup** for chained multi-layer evaluation (`5.16 ms` vs. `68.1 ms`) and a **`162.1×` speedup** (`0.42 ms`, **zero** automorphisms) at MPC crossings while reusing the **exact same** state encoding for both $W x$ and $W^\top q$. Furthermore, rank-1 outer products satisfy $P_k(X) \cdot P_u(X) = \widehat{E}_{k u^\top}(X)$ with **zero garbage terms, zero trace automorphisms, and zero ring-switching**, enabling stateful `Gated DeltaNet` recurrence $S_t = \alpha_t S_{t-1} + \beta_t k_t u_t^\top$ entirely inside memory shares with **zero $d^2$-sized `E2S/S2E` crossings**.
   - **Construction `M2` (Subring-Secret HSS & Hoisted Module-GEMM Matrix-`aHMAC`):** Restricting the secret key to the cyclotomic subring $R_0 = \mathbb{Z}[W^d]/(W^n + 1) \subset R = \mathbb{Z}[W]/(W^n + 1)$ makes multiplication by $s(W^d)$ commute with every mod-$d$ coset projection and $W^u$ re-indexing (**zero key-switches, zero entropic zero-padding, standard worst-case RLWE in dimension $n_0 = n/d$**). Lifting Gentry–Lee's trace $\mathrm{Tr}_Z$ (`2025/1935`) into Module-`aHMAC` eliminates Gentry–Lee's expensive `Switch_big` relinearization keys (`0` relinearizations vs. `3.32 s` in `2025/1935`) and reduces $d \times d$ authenticated matrix multiplication to `3` (`EvalTag`) / `1` (`EvalKey`) NTT-domain $\mathbb{Z}_q$ GEMMs plus $O(d^2)$ hoisted roundings.
3. **3-Custodian (`t = 2` of `3`) Rounding Cliff, `IND-CPA-D` Key Recovery, & `2026/1058` Exact Fix (§3):**
   - **Irwin–Hall Constant-Failure Theorem (`Falsifier R1`):** Non-interactive $k$-party local deterministic rounding over uniform mod-$q$ shares fails with exact asymptotic probability $1 - \mathrm{Vol}_{k-1}$ per coefficient even as $\Delta = q/p \to \infty$: **`0`** for $k=2$, **`1/4 = 25.0%`** for $k=3$, and **`1/3 = 33.3%`** for $k=4$ (`100%` ring failure at $n = 8192$). Pairwise zero-sum PRF masks only protect honest majority $(t=1, k=3)$, never dishonest majority $(t=2, k=3)$.
   - **Distributed-Rounding `IND-CPA-D` Attacks (`Falsifier R2`):** Because a corrupted custodian $P_0$ holds its own share $t_0$ and knows its exact remainder $r_{0,j} = t_{0,j} \bmod_{\pm} \Delta$, boundary-zone events leak exact linear half-space constraints $e_j(s) \gtrless \tau$ on static evaluation-key noise (`evk`, `aHMAC.pd`) **even on steps where zero rounding errors occur**. Unauthenticated active share-shifting recovers a 16-dimensional ternary secret in `88` queries (`< 6` queries/coord).
   - **$10^6$-Step Continual-Learning Pricing & `2026/1058` Carry Extraction (`Construction R3`):** Achieving $< 2^{-80}$ passive cliff TVD across $10^6$ `Gated DeltaNet` steps ($N_{\text{tot}} \approx 2^{44.69}$ scalar roundings) requires $\log_2 q = \mathbf{183\text{ bits}}$ (`1`-hop crossing HSS) or $\mathbf{297\text{ bits}}$ (multi-hop HSS); local independent dithering strictly worsens $\|e\|_\infty$. Switching to `2026/1058` MPC modulus conversion with $q = \Delta \cdot t$ ($\Delta \mid q$ annihilates the 3-party mod-$q$ wrap $c_{\text{wrap}} q \equiv 0 \pmod \Delta$ locally) supports **3-custodian dishonest majority**, shrinks $\log_2 q$ to **`85–89` bits**, and achieves **exact `0` cliff leakage over unbounded steps**.
4. **Composing `aHMAC` + `1-Bit/Gate GC` / `FSS` vs. `HoistedB61` SNARKs (§4):**
   - **Refutation of Naive `DV-NIZK -> Public NIZK` Weld (`Falsifier W1`):** Proving $\exists \text{sk}: \sigma_z = s z + \mathrm{EvalKey}(\text{sk}, C, \text{id})$ inside an epoch SNARK is **trivially forgeable if the key-holder and evaluator collude** ($\sigma_{z^*} := s z^* + k_C$), and proving `EvalKey` inside ZK incurs $O(|C|)$ ring-rounding constraints.
   - **Threshold-Delayed Ephemeral `aHMAC` Weld (`Construction W2`):** Threshold-sharing ephemeral $\text{sk}^{(e)}$ across 3 custodians over *masked* wires $\bar{x} = x \oplus r$, anchoring `H(z^{(e)}, \sigma_z^{(e)})` on-ledger prior to key opening, and revealing $\text{sk}^{(e)}$ post-anchor yields near-zero online integrity overhead and public deterministic auditability against a malicious host plus up to `2-of-3` colluding custodians (whereas `3-of-3` full collusion still requires `HoistedB61` / `EinSumcheck` execution proofs).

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

### 1.4 Four Primary-Source Errata & Subtle Fixes Verified in `matrix_hss_rounding_proto.py`

> [!IMPORTANT]
> Line-by-line algebraic verification (`Suite 1` of [`matrix_hss_rounding_proto.py`](../spikes/matrix_hss_rounding_proto.py)) uncovered four concrete issues in `2026/485` that an implementation must fix:
> 1. **`OKDM` Sign Inversion (`2026/485` Construction 8, Eq. 5, p.29):** Defining $\mathrm{ct}_{s,x} = \begin{pmatrix} -c_1' & c_1 \\ c_2' & -c_2 \end{pmatrix}$ with $c_1' = r_1 b + e_1' + x\Delta$ and $c_2 = r_2 a + e_2 + x\Delta$ evaluates $\mathrm{ct}_{s,x} \cdot (1, s)^\top$ to $-\Delta(x, sx)^\top + \text{err}$ (negating every input!), contradicting p.30's proof. Using `BKS19` Fig. 4 signs $\begin{pmatrix} b r_1 + e_1' + \Delta x & -a r_1 + e_1 \\ b r_2 + e_2' & -a r_2 + e_2 + \Delta x \end{pmatrix}$ restores $+\Delta(x, sx)^\top$.
> 2. **Trace Scaling Factor $2^S$ vs. $S$ (`2026/485` Algorithm 3, p.21):** Summing $u \leftarrow u + \mathrm{Aut}_{\varphi_i}(u)$ across $\log_2 S$ loop iterations multiplies surviving coefficients by $2^{\log_2 S} = S$, **not** $2^S$ (at $S=64$, $2^{64} \neq 64$). Moreover, dividing unaligned shares $u_1 - u_0 = S \cdot w$ over $\mathbb{Z}$ without introducing rounding error is achieved *exactly* via Python/integer floor division $\lfloor u_b / S \rfloor$, since $\lfloor (u_0 + S w)/S \rfloor - \lfloor u_0 / S \rfloor = w$ holds **identically for all $u_0, w \in \mathbb{Z}$**.
> 3. **`SIMDMultTag` Cross-Term Typo (`2026/485` §5.7, p.40):** Prose writes $b \cdot (x \langle x \rangle_1 + y \langle y \rangle_1)$ instead of $b \cdot (x \langle y \rangle_1 + y \langle x \rangle_1)$ (cf. `2024/2073` Construction 10, p.67).
> 4. **Pre-Rounding $R_p \to R_q$ Entropy Deficit (`2026/485` Construction 1, p.19):** `2026/485` only adds $\mathrm{PRF}(K, \text{id}) \in R_p$ *after* rounding $\lfloor (\mathrm{evk} \cdot \langle \mathbf{s} v \rangle_b)/\Delta \rceil$. In `aHMAC` ($\log_2 p = 84$, $\log_2 q = 266$), the input share pair in $R_p^2$ carries only $168 n < 266 n$ bits of entropy—insufficient to make $\mathrm{evk} \cdot \langle \mathbf{s} v \rangle_0 \bmod q$ statistically uniform over $R_q$! Adding a shared pseudorandom $\mathbf{r}_q \leftarrow \mathrm{PRF}_q(K, \text{id} \parallel 0) \in R_q$ **before** dividing by $\Delta$ costs `0` wire bytes and `1` ring addition while making `BKS19` Lemma 1 hold unconditionally.

### 1.5 Assumptions Taxonomy & NTRU Ciphertext Compression (`2026/1854`)

| Assumption / Overhead | Where Used in `2026/485` | Removable? | Exact Mechanism & Cost |
|---|---|---|---|
| **Circular Security (`cRLWE`)** | Constant-size `CC.evk`, `CA.evk`, `aHMAC.pd` | **Yes** (bounded depth $D$) | Level-indexed secrets $s^{(0)}, \dots, s^{(D)}$ (`2024/2073` Constr. 11); `evk` scales as $O(D)$. |
| **Power-RLWE (`(a, sa+e_1, s^2 a + e_2)`)** | `aHMAC` & 1-bit/gate GC | **Yes** | Split wire secret $(s_L^{(j)}, s_R^{(j)})$ with $c = s_L s_R a + e_2 + \Delta s^{(j+1)}$ (`e_2` smudges $s_L e_{1,R}$, `2024/2073` Lemma 15); $\sim 2\times$ tag/compute cost under plain `RLWE`. |
| **Entropic Zero-Padded Secret (`D_sk`)** | `ConvCA` wrap-freedom ($R \leftrightarrow R'$) | **Yes** (for Matrix-HSS/aHMAC) | Zeroes $T^2$ of $n$ coords ($25\%$ at $n=2^{14}, T=64$). **Completely eliminated** by our Subring-Secret / Module-GEMM constructions (§2.3–2.4). |
| **4-Element RLWE `OKDM` Ciphertexts** | Input encryption $\mathrm{ct}_{s,x} \in R_q^{2 \times 2}$ | **Compressible $2\times\text{–}4\times$** | Dedicated NTRU DKG + HSS-MtA (`2026/1854` §§3–4, Table 2): $h = f^{-1} g \in R_q$ encrypts in **1 ring element** $c = p(hs+e)+m \in R_q$ (`6–95 KB`) with linear $f \cdot c$ decryption! |

---

## 2. Novel Matrix-HSS & Matrix-`aHMAC` Compositions: Free Cross-Terms & Zero-Automorphism Recurrences

### 2.1 Refuting the Naive Share-Side Projection Fallacy (`Falsifier M0`)

In `2026/485`, multiplying two $T$-slot vectors produces $T^2$ cross-terms, of which $T^2 - T$ are discarded via $\log_2 T$ trace automorphisms. For dense linear algebra ($y = W x$ or $C = A B$), **those $d^2$ cross-terms are the desired matrix product**. A tempting shortcut is to multiply polynomial-encoded $W(X)$ and $\tilde{x}(X)$ in 1D $R = \mathbb{Z}[X]/(X^n+1)$ via a single `HSS.Mult` to obtain $\langle \mathbf{s}(X) \cdot z(X) \rangle = (\langle z(X) \rangle, \langle s(X) z(X) \rangle)$, and then locally extract the $d$ target coefficients $(W x)_i$ from both components to chain into a second matrix multiplication.

**Why Naive Chaining Fails (`[EXECUTED]` in `Falsifier M0`):**
While the *first* component $\langle z(X) \rangle$ has no $s(X)$ factor—so **terminal output reconstruction or MPC-crossing reads extract $(W x)_i$ in zero automorphisms**—the *second* component holds shares of the negacyclic convolution:
$$\mathrm{coeff}_m\bigl(s(X) \cdot z(X)\bigr) = \sum_{u + v \equiv m \pmod n} (\pm 1) \cdot s_u \cdot z_v.$$
Whenever $s(X)$ has degree $> 0$, non-zero off-diagonal "garbage" coefficients $z_v$ ($v \not\equiv 0 \pmod d$) convolve with $s_u$ ($u \neq 0$) and pollute $\mathrm{coeff}_m(s \cdot z)$ at every index $m$. Thus $\Pi_{\text{local}}(\langle s \cdot z \rangle) \neq \langle s \cdot \Pi_{\text{local}}(z) \rangle$.

Below we construct **two exact algebraic solutions** (`M1` and `M2`) that preserve all $d^2$ cross-terms without falling into this trap.

### 2.2 Construction `M1`: 1D Reversed-Column Matrix-HSS & Zero-Automorphism `Dark-GDN` State Engine

Let $d^2 + d \le n$ (or $2 d^2 \le n$ when transpose reads are also required; e.g., $d = 64, n = 8192$ or $16384$; or $d = 128$ `Qwen3.8` `Gated DeltaNet` head state in 2 blocks at $n = 16384$). Define the **reversed-column matrix polynomial** over $R = \mathbb{Z}[X]/(X^n + 1)$:
$$\widehat{E}_W(X) := \sum_{i=0}^{d-1} \sum_{j=0}^{d-1} W_{i,j} X^{(i + 1)d - j} \qquad (\text{supported on degrees } \{1, 2, \dots, d^2\}).$$

Three exact polynomial identities hold simultaneously on this single representation (`Suite 2` of [`matrix_hss_rounding_proto.py`](../spikes/matrix_hss_rounding_proto.py)):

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

### 2.3 Construction `M2`: Subring-Secret Free Projections & Hoisted Module-GEMM Matrix-`aHMAC`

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

## 3. 3-Custodian Dishonest-Majority (`t = 2` of `3`) Rounding & Adaptive Cliff Security

### 3.1 Why Naive 3-Party Local Rounding Fails at Rate `1/4` Even as $\Delta \to \infty$ (`Falsifier R1`)

In 3-custodian dark custody (`DARK-LEARNING-SCHEME-DECISION.md` §3), confidentiality must hold against **any $t = 2$ colluding custodians** (`3-of-3` threshold). Consequently, any 2 shares $(t_0, t_1) \in \mathbb{Z}_q^2$ of $t_0 + t_1 + t_2 \equiv \Delta m + e \pmod q$ ($q = \Delta p$) must be marginally uniform and independent over $\mathbb{Z}_q$. Writing $t_i = \Delta z_i + r_i$ with $r_i \in [-\Delta/2, \Delta/2)$, both $u_0 = r_0/\Delta$ and $u_1 = r_1/\Delta$ are **independent** $\mathrm{Unif}[-1/2, 1/2)$ variables, while $r_2 = (e - r_0 - r_1) \bmod_{\pm} \Delta$. Even in the noiseless limit $e/\Delta \to 0$:
$$z_0 + z_1 + z_2 \equiv m \pmod p \iff r_0 + r_1 + r_2 = 0 \iff |u_0 + u_1| \le \frac{1}{2}.$$
Over $[-1/2, 1/2)^2$, the two corner triangles $u_0 + u_1 > 1/2$ and $u_0 + u_1 < -1/2$ each have area $\frac{1}{2}(\frac{1}{2})(\frac{1}{2}) = \frac{1}{8}$, proving an **exact asymptotic per-coefficient failure rate of $1/4 = 25.0\%$** for $k = 3$ parties (and $1 - \int_{-1/2}^{1/2}(\frac{3}{4}-s^2)\,ds = \mathbf{1/3 \approx 33.3\%}$ for $k = 4$ parties; measured in `Suite 3` as `0.2557`, `0.2593`, `0.2467` at $\log_2 \Delta \in \{16, 32, 64\}$, and `0.3297` for $k=4$). Across an $n = 8192$ ring, $(3/4)^{8192} \approx 2^{-3400}$: **non-interactive 3-party local deterministic rounding fails with probability $1 - 2^{-3400}$**. Moreover, pairwise zero-sum PRF masks ($\pm R_{01} \pm R_{02} \pm R_{12}$) fail dishonest-majority security because any 2 colluding custodians hold **all three** pairwise keys $(K_{01}, K_{02}, K_{12})$.

### 3.2 Distributed-Rounding `IND-CPA-D` Key Recovery (`Falsifier R2`)

Even in 2-party HSS/aHMAC (or 2-cluster replicated evaluation), setting statistical correctness to a conventional $\kappa = 40$ (`2026/485` §7.1; `2026/1854` §6) creates a severe **continual-learning secret-leakage channel** when downstream outputs are observed over $M = 10^6$ steps:

1. **Insider Remainder Knowledge (Zero-Error Half-Space Leakage):** Unlike an external FHE observer, a corrupted custodian $P_0$ **holds $t_0$ and knows its exact fractional remainder $r_{0,j} = t_{0,j} \bmod_{\pm} \Delta \in [-\Delta/2, \Delta/2)$ on every single gate**. In `KeySwitch(evk, <s*v>)` and `aHMAC.Mult`, the evaluation keys (`CC.evk`, `CA.evk`, `aHMAC.pd`) contain **static RLWE errors $e_{\text{evk}}$ fixed at `Setup`**. Whenever $r_{0,j}$ lands within $B_e$ of $-\Delta/2$ (say $r_{0,j} = -\Delta/2 + \tau$ for $|\tau| \le B_e$, occurring at rate $2 B_e / \Delta$):
   - A downstream $+1$ rounding discrepancy reveals $e_j(s) > \tau$.
   - **Crucially, even when ZERO rounding error occurs**, the *absence* of a discrepancy reveals the exact linear half-space inequality $e_j(s) \le \tau$! In `Suite 3` (`Falsifier R2b`), passive $P_0$ recovers the exact static noise scalar in `661` steps while observing only `9` actual rounding errors—the other `652` steps narrow the feasible polytope via error-free boundary-zone passes!
2. **Active Share-Shift Binary Search (`88` Queries for Full Key Recovery):** If $P_0$ is actively malicious and outputs open without prior MAC/ZK verification, $P_0$ chooses $t_{0,j} = -\Delta/2 - \text{mid}$ to binary-search $e_j(s) \in [-B_e, B_e]$ in $\lceil \log_2(2 B_e + 1)\rceil \le 6$ queries per coordinate (`88` total queries to recover the full 16-dimensional ternary secret $s$ in `Falsifier R2a`).

### 3.3 Exact $10^6$-Step Modulus Pricing, Why Local Dithering Fails, & `2026/1058` 3-Custodian Fix

Consider a $M = 10^6$-step continual-learning / stateful inference horizon on 36-layer `Gated DeltaNet` ($3,456$ ring roundings/step at $n = 8192 \implies N_{\text{tot}} = 10^6 \times 3456 \times 8192 \approx 2^{44.69}$ scalar roundings). Conditioned on $r_{0,j}$ never entering the $\pm \|e\|_\infty$ boundary strip across all $N_{\text{tot}}$ operations, rounded shares are **100% deterministic and independent of $e(s)$**; hence whole-run passive TVD is bounded by $N_{\text{tot}} (\|e\|_\infty + 1)/\Delta$.

- **Why Independent Local Dithering Cannot Shrink $q$:** Any unshared local dither $\eta_b$ adds to the secret noise $e \mapsto e + \eta_0 - \eta_1$, strictly increasing $\|e\|_\infty$ and *raising* boundary-crossing probability, while shared PRF dither $\eta_1 = \eta_0$ is already absorbed into uniform $r_0 \in [-\Delta/2, \Delta/2)$ (matching the universal $\Omega(|e|/\Delta)$ non-interactive rounding lower bound of `[DKK18]`).
- **Exact Fix for 3-Custodian Dishonest Majority (`Damgård–Kolby–Orlandi–Pawlak 2026/1058`, `Construction R3`):** Choose $q = \Delta \cdot t$ (`t = p_0 = 2^{61} - 376831`). Because $\Delta \mid q$, when 3 custodians locally reduce their mod-$q$ shares $x_i \bmod \Delta$, the unknown 3-party wrap multiple $c_{\text{wrap}} q = c_{\text{wrap}} \Delta t$ **vanishes identically modulo $\Delta$**, yielding an exact 3-party sharing $[e + \text{bias}]_\Delta$! Running `2026/1058` `Po2-Modulus-Conversion` ($\Delta = 2^{28}$, **1 round**, `1` masked opening + `1` preprocessed bit) or `Prime-Modulus-Conversion` ($\beta = 2$, **2 rounds**, degree-3 Lagrange carry polynomial $P_2(\theta) \in \mathbb{F}_t[\theta]$, `3` scalar openings) extracts the exact carry, supports **3-of-3 dishonest majority**, and achieves **exact `0` rounding-cliff leakage at $\log_2 q = 85\text{–}89$ bits**:

| Rounding Regime ($M = 10^6$ Steps, $N_{\text{tot}} = 2^{44.69}$) | Custodians (`t < k`) | Online Rounds / Crossing | Required $\log_2 \Delta$ | Required $\log_2 q$ | Whole-Run Cliff Leakage (`TVD`) |
|---|---|---|---|---|---|
| **Naive 64-Bit Local Rounding** ($\log_2 p = 32, \log_2 \Delta = 32$) | `1-of-2` only | `0` | `32` | `64` | **`~1.0` (fails every ~151 steps; key recovery)** |
| **1-Hop Crossing Local HSS** ($t = 2^{32}$, $\|e\|_\infty \le 2^{26}$) | `1-of-2` only | `0` | `151` | **`183` (`3×61b` RNS)** | **`< 2^{-80}`** (passive) |
| **Multi-Hop Unbounded-Depth Local HSS** ($\|s y\|_\infty \le 2^{21}$) | `1-of-2` only | `0` | `151` ($\log_2 p = 146$) | **`297` (`5×60b` RNS)** | **`< 2^{-80}`** (passive) |
| **Threshold BFV Noise Flooding** (`dark_gdn.rs`, $E = 2^{111}$) | **`2-of-3`** | `1` | `122` (for $1$-step $2^{-41}$) | **`203–244` (`3–4×61b`)** | Needs $+20\text{–}40$ bits for $10^6$-step $< 2^{-80}$ |
| **`2026/1058` MPC Carry-Extracted Rounding (`Construction R3`)** | **`2-of-3`** | **`1` (`Po2`) / `2` (`Prime`)** | **`24–28`** ($\|e\| < \Delta/4$) | **`85–89` (`2` limbs, $N=4096$)** | **`0` (exact carry cancellation, $\infty$ steps)** |

---

## 4. Composing `aHMAC` + `1-Bit/Gate GC` / `FSS` vs. `HoistedB61` SNARKs

### 4.1 Auditing the `DV-NIZK -> Public NIZK` Epoch Weld (`Falsifier W1` vs. `Construction W2`)

Can an untrusted host run `SIMD/Matrix aHMAC` online at near-zero overhead and emit a lightweight epoch SNARK proving the `aHMAC` verification equation publicly? Our audit separates a **fatal naive trap** from a **sound threshold-delayed construction**:

> [!WARNING]
> **Refutation of Naive `DV -> Public` SNARK Weld (`Falsifier W1`, `[EXECUTED]`):**
> Suppose a designated verifier holds `sk = (s, key_2)` committed in `com_sk` and proves in ZK:
> $$\mathcal{R}_{\text{naive}}: \exists (s, \text{key}_2) \text{ opening } \mathrm{com}_{\text{sk}} \text{ s.t. } \sigma_z = s \cdot z^* + \mathrm{EvalKey}((s, \text{key}_2), C, \text{id}).$$
> 1. **Collusion Forgery:** `aHMAC` possesses *key-holder forgeability*: if the key-holder colludes with the host, they compute $k_C = \mathrm{EvalKey}(\text{sk}, C, \text{id})$ and set $\sigma_{z^*}^{\text{forge}} := s \cdot z^* + k_C$ for **any false output $z^* \neq C(x)$**, satisfying $\mathcal{R}_{\text{naive}}$ with probability `1`!
> 2. **`EvalKey` Circuit Trap:** Even for an honest key-holder, proving $k_C = \mathrm{EvalKey}(\text{sk}, C, \text{id})$ inside a SNARK requires proving $|C|$ ring multiplications and integer roundings $\lfloor a k_1 k_2 / \Delta \rceil$—re-introducing the exact $O(|C|)$ BEHZ/rounding proof bill that `aHMAC` was meant to avoid!

**Sound `Threshold-Delayed Ephemeral aHMAC` Epoch Weld (`Construction W2`, `[EXECUTED]`):**
Both obstacles disappear under our 3-custodian model whenever **at least 1 of 3 custodians is honest during the epoch** (`t = 2` of `3`) and `aHMAC` authenticates **masked wire values** $\bar{x} = x \oplus r$ (as in `2026/485` §6 `SIMD2PC`, where $r$ is hidden under an independent HSS/FHE key $s_{\text{HSS}}$):
1. **Epoch Setup:** The 3 custodians threshold-sample an ephemeral epoch key $s^{(e)} = s_0 + s_1 + s_2$, $[ (s^{(e)})^2 ]_i$ (via pairwise ring-OLE), and per-custodian PRF seeds $\text{key}_{2,i}^{(e)}$, publishing $\mathrm{evk}^{(e)}$ and per-custodian hash commitments $\mathrm{com}_i^{(e)} = H(s_i^{(e)}, \text{key}_{2,i}^{(e)})$. No subset of $\le 2$ custodians + host knows $s^{(e)}$.
2. **Zero-SNARK Online Execution & Ledger Anchor:** Throughout epoch $e$, the host evaluates `EvalTag` locally (`3` NTT-GEMMs/layer in Matrix-`aHMAC`, `0` custodian interaction, `0` range/rescale commitments) and posts a binding digest $d^{(e)} = H(\bar{z}^{(e)}, \sigma_z^{(e)})$ to the public ledger.
3. **Post-Anchor Ephemeral Key Reveal:** Once $d^{(e)}$ is finalized on-ledger, the 3 custodians **open** $(s_i^{(e)}, \text{key}_{2,i}^{(e)})$ against $\mathrm{com}_i^{(e)}$ (rotating to fresh $\text{sk}^{(e+1)}$ for epoch $e+1$). Opening $\text{sk}^{(e)}$ leaks **zero** information about $x$ (since $\bar{x} = x \oplus r$ was already public to the host!), while allowing **any public verifier** to check $\sigma_z^{(e)} \stackrel{?}{=} s^{(e)} \bar{z}^{(e)} + \mathrm{EvalKey}(\text{sk}^{(e)}, C, \text{id})$ deterministically in cleartext (`1` GEMM/layer, or succinct STARK over cleartext `EvalKey`)!
- **Exact Trust Boundary:** Unforgeable against **Malicious Host + up to 2-of-3 Colluding Custodians**. Against **full 3-of-3 Custodian + Host Collusion prior to ledger anchor**, *no* secret-key MAC can remain sound; full-collusion public integrity requires execution SNARKs (`HoistedB61 + Coset-NTT PCS` or `EinSumcheck`).

### 4.2 Side-by-Side Latency, Bandwidth, and Trust Comparison

| Architecture / Primitive Stack | $64 \times 64$ MatVec Compute (CPU) | `Dark-GDN` ($d=128$) Crossing Wire / Turn | Nonlinearity / `51.2B` PLE Cost | Host Evaluation Key (`P3` Risk)? | Integrity Tier (`Host` / `2-of-3` / `3-of-3` Collusion) |
|---|---:|---:|---|---|---|
| **`2026/485` SIMD HSS + SIMD `aHMAC` + `1-Bit/Gate GC`** | `68.1 ms` (`w=64` SIMD, `64` cts) | `0.25–0.50 KB` (`1–2` bits/gate GC) | **CPU wall on GC:** `381 µs/gate` (`762 s` for $2\times 10^6$ gates; `0.76 s` on ASIC) | `evk` (`CC`, `CA`, `pd`) on Eval | `aHMAC`: **DV / `2-of-3` Public** (via `W2` weld); **not `3-of-3`** |
| **Novel `M1` Matrix-HSS + `2026/1058` 3P-Round + `2P-DPF`** | **`0.42 ms` (crossing) / `5.16 ms` (chained)** (`1` ct!) | **`~3–6 KB` (`d`-sized shares, `0` $N$-sized `E2S`!)** | **`2P-DPF` (`BGI16`):** `< 5 µs`/LUT; **`27.9 KB/tok`** on `51.2B` PLE (`1,250×` < `YPIR`) | **None on Host** (Custodians hold shares) | SPDZ MAC + `W2`: **`2-of-3` Active** (`+ CoSNARK` for `3-of-3`) |
| **Novel `M2` Module-GEMM Matrix-`aHMAC` (Host Eval)** | **`~1.8 ms` (`EvalTag`) / `0.6 ms` (`EvalKey`)** (`0` `Switch_big`) | `d^2` tag elements at epoch boundary only | Pairs with `DPF` / crossing at nonlinearities | Public `pd = (a,b,c)` (`3` ring elems) | **`2-of-3` Public** via `W2` Epoch Weld (`0` online SNARK!) |
| **Pure `SPDZ MPC` (`3` Custodians, `p_61`)** | Fast local (`< 0.2 ms`), **bandwidth-bound** | `~0.4 MB` ($d=64$); **`2.45 GB/step`** at $d=4096$ (`305.9M` elems) | `1,610M` prep elems (rot-table) unless replaced by `DPF` | **None** (`P3` holds) | `2-of-3` (SPDZ MAC) / **`3-of-3`** (`43–47 MB` CoSNARK, `28–33 s`) |
| **`HoistedB61` Threshold-BFV + SPDZ + `Coset-NTT PCS`** | Host `ct×ct` + prove: `0.96 s` ($d=64$), **`53.9 s`** ($d=4096$) | `2.25 MiB` `E2S/S2E` + **`2.55–22.21 MiB` PCS proof** (`9.5×–19.9×` < SPDZ at $d=4096$) | Crossing SPDZ + `2P-DPF` (`27.9 KB/tok` PLE) | `relin` key on Host in Variant `(b)`; `C8` gates decryption | **`3-of-3` Full Public Integrity** (`129.5b` Ligero / `211.6b` UD, `62–295 ms` verify) |

### 4.3 Architectural Synthesis: Where Each Primitive Wins

1. **Small-to-Medium Stateful Recurrences (`Qwen3.8` `Gated DeltaNet` $128 \times 128$ Heads, Low-Rank Adapters, Private Agent Memory):**
   **`M1` Reversed-Column Matrix-HSS + `2026/1058` Carry-Extracted Rounding + `2P-DPF`** is unmatched when `2-of-3` custodian non-collusion suffices (or between 2 non-colluding custodian clusters): it eliminates `HoistedB61`'s `N = 8192` full-ciphertext `E2S/S2E` tax (`~1,000×` less crossing wire), updates $S_t = \alpha_t S_{t-1} + \beta_t k_t u_t^\top$ in-place with **zero automorphisms and zero relinearizations** (`< 1 ms` CPU), and shrinks the ciphertext modulus to **`85–89` bits** with **zero `IND-CPA-D` rounding-cliff leakage** across $10^6+$ steps.
2. **Large-Width Untrusted-Host Throughput ($d \ge 4096$ Dense / MoE Backbones):**
   - When **`3-of-3` unconditional public verifiability** is mandatory from step 1, **`HoistedB61` (`τ = 64` temporal+spatial hoisting + `Coset-NTT PCS`)** remains uniquely required (`21.5–25.1 Gbit` committed, `22.2 MiB` proof, `9.5×` less wire than SPDZ).
   - When **`2-of-3` threshold custody** suffices for online execution (with epoch-level public settlement), **`M2` Module-GEMM Matrix-`aHMAC` + Threshold-Delayed Epoch Weld (`W2`)** lets the untrusted host execute arbitrary-depth matrix multiplications via native NTT-GEMMs (`0` `Switch_big` relinearization, `0` online range-proof commitments) and settle publicly at epoch boundaries via post-anchor ephemeral key opening.
3. **1-Bit/Gate SIMD Garbling (`2026/485` §6):**
   Best reserved for **ultra-low-bandwidth one-shot host-evaluated (`C21`) boolean policy/release predicates** (`128×–256×` smaller wire than Yao/BMR) once paired with GPU/ASIC NTT acceleration (`30 µs`–`381 ns`/gate), whereas `2P-DPF` (`BGI16`) strictly dominates for online neural lookup tables (`SiLU`, `RMSNorm`, and `51.2B` hash N-gram PLE).
