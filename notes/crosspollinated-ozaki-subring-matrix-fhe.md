# Cross-Pollinated Ozaki-II + Gaussian-Period Subring Matrix-FHE on Single-Server AI Systolic Silicon

**Companion executable verification & roofline model:** [`spikes/ozaki_subring_matrix_boot_spike.py`](../spikes/ozaki_subring_matrix_boot_spike.py) (`python3 spikes/ozaki_subring_matrix_boot_spike.py` — pure Python 3 standard library, executes in `~1.2 s (< 5 s)`, `exit 0` across all 5 algebraic, hardware-arithmetic, and cryptographic test suites).

**Related notes in this repository:**
- [`notes/algebraic-substrates-and-vfhe-folding.md`](./algebraic-substrates-and-vfhe-folding.md) (Gaussian-period subring theory, `B61Ext5` Frobenius quintic extension, and `Symphony × HoistedB61` epoch folding)
- [`notes/routing-first-asic-fpga-architecture.md`](./routing-first-asic-fpga-architecture.md) (Planar nearest-neighbor `Riesel-61` systolic ASIC/FPGA tile and `50%` on-tile PRG `a`-polynomial key compression)
- [`notes/high-speed-hss-ahmac-and-hybrid-fhe.md`](./high-speed-hss-ahmac-and-hybrid-fhe.md) (Matrix-HSS, Module-GEMM Matrix-`aHMAC`, and 3-custodian carry-extracted rounding)

---

## Executive Summary

Mapping Gentry–Lee multivariate-trace Matrix-FHE (`ePrint 2025/1935`) onto commodity AI systolic accelerators (`TPU v6e` `256 × 256` INT8 MXU, `TPU v5e` `128 × 128` MXU, `H100`/`B200`) previously exposed an awkward algebraic-architectural tension whenever pairing $n = 256$ systolic tiles with the hardware-friendly 61-bit Riesel prime $p_{61} = 2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1$:
1. **The $\Phi_{17}$ vs. $\Phi_{127}$ Ring-Dimension Trap:** Over $\mathbb{F}_{p_{61}}$, $\mathrm{ord}_{17}(p_{61}) = 16$ ($\Phi_{17}(W)$ is completely inert), whereas $\Phi_{127}(W)$ splits completely ($\mathrm{ord}_{127}(p_{61}) = 1$). Using full $\Phi_{127}(W)$ ($\varphi(127) = 126$), however, bloats the RLWE ring dimension at $n = 256$ to $N_{\mathrm{RLWE}} = 2 \cdot 256 \cdot 126 = \mathbf{64,512}$ ($16.52\text{M}$ coefficients in $R'$), inflating `Switch_big` evaluation keys to **`1.59–3.17 GB`** and forcing prime-length-127 Rader FFTs (`8×` slower for `4×` more coefficients in Crockett et al. `2026/956` Table 3).
2. **The $8 \times 8 = 64$ Byte-Limb MXU & 12-Pass VPU Wall:** Multiplying two runtime $256 \times 256$ matrices modulo $p_{61}$ via unsigned byte-limb schoolbook requires $8^2 = \mathbf{64}$ INT8 MXU GEMMs per modular product (`16` GEMMs for 28–31-bit RNS primes) plus 11–12 sequential 7-bit shift-subtract passes on TPU v6e's `7.17 TOPS` VPU (`256×` slower than its `1,836 TOPS` INT8 MXU; cf. `AlphaEvolve`, `arXiv:2605.14718`).

This synthesis fuses five independent 2025–2026 breakthroughs—**Gaussian-period cyclotomic subrings** (`Peikert et al. 2025/1760`; `Meng et al. 2026/927`), **Ozaki Scheme II coprime-byte CRT GEMMs** (`Ozaki, Uchino & Imamura, arXiv:2504.08009`), **Basis-Aligned Transformation (`BAT`) MXU residue tables** (`CROSS`, `HPCA 2026`), **Subring Matrix Bootstrapping** (`Crockett et al. 2026/956` × `Shokri & Tsoutsos 2026/811`), and **PRG Seeded-`a` + `NPUFHE` Compact-Shoup KSK compression** (`Ke et al., arXiv:2611.29353`)—into a single balanced single-server Matrix-FHE datapath:

1. **Index-7 Gaussian-Period Subring $C_{127}^{(7)}$ (`deg = 18`, $N_{\mathrm{RLWE}} = 9,216$, `0` Rader FFTs, §1):** Restricting $W$ from $\mathbb{Z}[\zeta_{127}]$ to its fixed subring $\mathcal{O}_M = \mathbb{Z}[\zeta_{127}]^H$ under the unique subgroup $H \le (\mathbb{Z}/127\mathbb{Z})^\times$ of order $|H| = 7$ shrinks $N_{\mathrm{RLWE}}$ by **`7.00×`** (`64,512 -> 9,216`, packing **`36` exact $256 \times 256$ integer matrices** per ciphertext; or index-3 `deg = 42`, $N_{\mathrm{RLWE}} = 10,752$ at $n = 128$ on TPU v5e). In the normal integral period basis $\{\eta_0, \dots, \eta_{17}\}$, the exact bilinear $\ell_\infty$ noise expansion factor is **`239`** (vs. `251` in $\Phi_{127}$ and **`6,467,567,504,850,945` (`2.71 × 10^{13}×` worse)** in the non-monogenic monomial suborder $\mathbb{Z}[\eta_0]$ of index $[\mathcal{O}_M : \mathbb{Z}[\eta_0]] \approx 2^{181.75}$!), Galois automorphisms are **exact 18-point cyclic shifts**, and both $U_W$ and $U_W^{-1}$ have **closed-form $18 \times 18$ shift-circulant representations** (`(U_W^{-1})_{j,l} = 127^{-1}(\omega_{(j+l+9)\bmod 18} - 7) \bmod q$) compiled into a single `uint8` BAT MXU call with **zero Rader FFTs**.
2. **Ozaki Scheme II Coprime-Byte CRT + MXU-BAT Conversion (`2.00×–3.76×` Fewer MXU GEMMs, §2):**
   - For **28-bit RNS primes** ($q_i \le 327,654,485 \approx 2^{28.29}$, matching `NPUFHE`'s $2^{27} < q_i < 2^{28}$ basis), the 8 largest pairwise-coprime bytes `m_8 = (256, 255, 253, 251, 247, 241, 239, 233)` ($M_8 \approx 2^{63.58}$) execute an exact $256 \times 256$ modular GEMM in **8 signed `int8` MXU calls** (`2.00×` fewer than $4 \times 4 = 16$ schoolbook); appending `229` (`m_9`, $M_9 \approx 2^{71.41}$) covers all **30–32-bit RNS primes** in **9 MXU calls** (`1.78×` fewer).
   - For **full 61-bit $p_{61}$ GEMMs** at $n = 256$ (and up to $n_{\max} = 3,359$), the 17 largest pairwise-coprime bytes `m_17 = (256, 255, ..., 181)` ($M_{17} \approx 2^{132.69} > 2 \cdot 256 \cdot (p_{61}/2)^2 \approx 2^{128.98}$) execute in **17 signed `int8` MXU calls vs. 64 (`3.76×` fewer)** with symmetric `int8` worst-case `|i32|` $= 4,194,304$ (`512×` below `INT32_MAX`; unsigned `u8` max $= 16,646,400$).
   - **Eliminating VPU Division Starvation via MXU-BAT:** Rather than performing 133-bit multiprecision divisions/Garner steps on TPU v6e's `7.17 TOPS` VPU (`449 µs` VPU stall!), forward CRT reduction runs as a preknown $17 \times 8$ `int8 × uint8` GEMM on the MXU, the exact CRT wrap integer $k \in [0, 17]$ is extracted by a **16-bit fixed-point dot product** (guaranteed 100% exact by the $3.71$-bit $M_{17}$ slack $|C|/M_{17} \le 0.0381 \ll 0.5$), and mod-$p_{61}$ reconstruction executes as a **single $8 \times 18$ `uint8` BAT GEMM on the MXU** followed by **at most 3 Riesel shift-subtract passes** (cutting VPU passes `4×` from `12 -> 3`!).
3. **Subring Matrix Bootstrapping & Balanced `4096 × 4096` Modeled Roofline (`~110–131 µs` MXU vs. `~16–48 µs` HBM & `~40–85 µs` Hoisted VPU, §3):** Specializing `2026/956` and `2026/811` to $\mathcal{O}_M = C_{127}^{(7)}$ shrinks `2026/956`'s auxiliary $W \leftrightarrow V$ ring $R_{\mathrm{aux}}$ by **$49\times$** (`8.13M -> 165.9k` scalars) and cuts `2026/811`'s online `SHIP` plaintext pool by **`6.68×`** (`254 -> 38` plaintexts/slice). Accumulating $H = 16\text{..}64$ inner blocks **directly inside `int32` Ozaki-II CRT channels** (`m_9` for 28b, `m_18 = m_17 ∪ {179}` for `p61`, $H_{\max} = \min(588_{\mathrm{CRT}}, 511_{i32}) = \mathbf{511}$ bounded by $H \cdot 256 \cdot (-128)^2 \le 2^{31}-1$ on the $m_0 = 256$ channel) before running a single backward CRT reconstruction + PRG seeded-`a` / `NPUFHE` Compact-Shoup `Switch_big` shrinks KSKs from `6,341.8 MB -> 226.5 MB` (`28×` vs. paired Shoup, `14×` vs. raw), driving modeled encrypted `4096 × 4096` block matmul on a **single cloud TPU v6e chip (`175 W`, modeled roofline)** to **`13.93 ms` per $4096 \times 4096$ matrix (`4,935` plaintext GMAC/s, `28.2` GMAC/s/W — `23.5×` lower block latency and `3.36×` higher throughput than full-$\Phi_{127}$ schoolbook)**.

---

## 1. Gaussian-Period $p_{61}$ Subring Gentry–Lee Matrix-FHE ($C_{127}^{(7)}$, $\deg = 18$)

### 1.1 Algebraic Construction & Exact Splitting over $\mathbb{F}_{p_{61}}$ and 28-Bit Subring Primes

Let $p_{61} = 2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1$. Because $p_{61} - 1 = 2^{54} \cdot 127$, $\mathbb{F}_{p_{61}}^\times$ simultaneously contains $I = 3^{(p_{61}-1)/4}$ ($I^2 \equiv -1$), primitive $4n$-th roots of unity for every $n = 2^k \le 2^{52}$, and primitive $127$-th roots of unity ($\mathrm{ord}_{127}(p_{61}) = 1$).

Let $K = \mathbb{Q}(\zeta_{127})$ ($\deg = 126$), whose Galois group $\mathrm{Gal}(K/\mathbb{Q}) \cong (\mathbb{Z}/127\mathbb{Z})^\times \cong C_{126}$ is generated by $\sigma: \zeta_{127} \mapsto \zeta_{127}^3$. For any divisor $h \mid 126$, let $H = \langle 3^{d_W} \bmod 127 \rangle$ be the unique subgroup of order $|H| = h$, where $d_W = 126 / h$, and let $M = K^H$ be its fixed subfield with ring of integers $\mathcal{O}_M = \mathbb{Z}[\zeta_{127}]^H$:
- **TPU v6e ($n = 256$ MXU):** Choose $|H| = 7 \implies d_W = \mathbf{18}$ ($C_{127}^{(7)}$). Since $\gcd(4n, 127) = 1$, $M$ is linearly disjoint from $\mathbb{Q}(i, \zeta_{4n})$, so the Gentry–Lee secret ring $R_M = \mathbb{Z}[I, X]/(I^2+1, X^n-I) \otimes_{\mathbb{Z}} \mathcal{O}_M$ has RLWE dimension:
  $$N_{\mathrm{RLWE}} = 2 \cdot 256 \cdot 18 = \mathbf{9,216} \qquad (\mathbf{7.00\times}\text{ smaller than full }\Phi_{127}\text{'s }64,512!),$$
  packing $2 d_W = \mathbf{36}$ exact $256 \times 256$ integer matrices ($2,359,296$ scalar slots) per ciphertext in $R'_M = R_M[Y]/(Y^n - I)$.
- **TPU v5e ($n = 128$ MXU):** Choose $|H| = 3 \implies d_W = \mathbf{42}$ ($C_{127}^{(3)}$), giving $N_{\mathrm{RLWE}} = 2 \cdot 128 \cdot 42 = \mathbf{10,752}$ and `84` exact $128 \times 128$ integer matrices per ciphertext.
- **Bonus Splitting Theorem for Auxiliary/28-Bit RNS Primes (`Suite 1 & 2`):** Full $\Phi_{127}(W)$ splits into linear factors modulo a prime $q$ *only* when $q \equiv 1 \pmod{127}$ (`1` of `126` residue classes). By contrast, $\mathcal{O}_M = \mathbb{Z}[\zeta_{127}]^H$ splits **completely into $d_W = 18$ degree-1 $\mathbb{F}_q$-slots** whenever $(q \bmod 127) \in H$ (`7` of `126` residue classes, i.e. $\mathrm{ord}_{127}(q) \in \{1, 7\}$—verified constructively in `Suite 1` at $t = 953$ and `Suite 2` at $q_{28} = 268,280,833$, where $\Phi_{127}$ is irreducible of degree 7 on each factor yet $\mathcal{O}_M / q_{28}\mathcal{O}_M \cong \mathbb{F}_{q_{28}}^{18}$!).

### 1.2 Why the Normal Gaussian-Period Basis is Mandatory (`239` vs. Monomial Explosion)

Define the **Gaussian periods** $\eta_j := \sum_{u \in H} \zeta_{127}^{3^j u} \in \mathcal{O}_M$ for $j \in \{0, \dots, 17\}$. By Hilbert–Speiser (`Peikert et al. 2025/1760` §2.2; `Meng et al. 2026/927` §3), $\{\eta_0, \dots, \eta_{17}\}$ is a **normal $\mathbb{Z}$-basis** of the full ring of integers $\mathcal{O}_M$ satisfying $\sum_{j=0}^{17} \eta_j = -1$ and $\sigma(\eta_j) = \eta_{(j+1)\bmod 18}$.

> [!WARNING]
> **Non-Monogenicity & Monomial-Basis Falsifier (`Suite 1`, `[EXECUTED]`):**
> One might be tempted to write $\mathcal{O}_M$ as a univariate polynomial quotient $\mathbb{Z}[W]/\langle \Psi_{18}(W) \rangle$, where $\Psi_{18}(W)$ is the minimal polynomial of $\eta_0$:
> $$\Psi_{18}(W) = W^{18} + W^{17} + 4 W^{16} + 20 W^{15} + \dots + 573440 W + 1048576.$$
> Exact rational elimination in [`ozaki_subring_matrix_boot_spike.py`](../spikes/ozaki_subring_matrix_boot_spike.py) proves two fatal defects of the power basis $\{1, \eta_0, \dots, \eta_0^{17}\}$:
> 1. **Non-maximal suborder:** $[\mathcal{O}_M : \mathbb{Z}[\eta_0]] = |\det V| \approx \mathbf{2^{181.75}}$—$\mathbb{Z}[\eta_0]$ misses almost the entire integral lattice $\mathcal{O}_M$, distorting RLWE geometry and failing prime-ideal factorizations at primes dividing the index.
> 2. **Catastrophic noise expansion:** Reducing $W^{18+s} \bmod \Psi_{18}(W)$ yields a bilinear $\ell_\infty$ expansion factor of **`6,467,567,504,850,945` (`52.52` bits)**—**`27,060,951,903,142×` (`2.71 × 10^{13}×`) worse** than the normal Gaussian-period basis!

In the normal Gaussian-period basis $\{\eta_0, \dots, \eta_{17}\}$, complex conjugation $\zeta_{127} \mapsto \zeta_{127}^{-1} = \zeta_{127}^{3^{63}}$ acts as an exact half-turn shift $\eta_j^* = \eta_{(j+9)\bmod 18}$ ($63 \equiv 9 \pmod{18}$), and $\eta_i \eta_j = \sum_{k=0}^{17} c_{i,j,k} \eta_k$ has **exact bilinear $\ell_\infty$ expansion factor**:
$$\gamma_{\eta}\!\left(C_{127}^{(7)}\right) = \max_{0 \le k < 18} \sum_{i=0}^{17} \sum_{j=0}^{17} |c_{i,j,k}| = \mathbf{239} \quad (\text{1-operand }\ell_1\text{ norm} = \mathbf{14}), \qquad \gamma_{\eta}\!\left(C_{127}^{(3)}\right) = \mathbf{247} \quad (\text{1-operand }\ell_1 = \mathbf{6}).$$

### 1.3 Closed-Form $18 \times 18$ Shift-Circulant $W$-Transform (`0` Rader FFTs!)

Let $\omega_k = \sum_{u \in H} \zeta_{127}^{3^k u} \bmod q \in \mathbb{F}_q$ ($0 \le k < 18$) denote the 18 slot evaluations of the periods. Because $7$ diagonal pairs collide at $\zeta_{127}^0 = 1$ in $\eta_i \eta_i^*$ while all off-diagonal pairs sum nontrivial $H$-orbits of trace $-1$, the Galois trace pairing in $\mathcal{O}_M$ satisfies the exact identity:
$$\mathrm{Tr}_{M/\mathbb{Q}}\!\left(\eta_i \cdot \eta_j^*\right) = \sum_{l=0}^{17} \omega_{(i+l)\bmod 18}\,\omega_{(j+9+l)\bmod 18} = \mathbf{127\,\delta_{i,j} - 7} \qquad \forall i, j \in \{0, \dots, 17\}.$$

Consequently (`Suite 1`, verified modulo $p_{61}$, $q_{28}$, and $t$):
- **Forward $W$-DFT ($U_W$):** $(U_W)_{l, j} = \omega_{(l + j) \bmod 18}$ — an exact $18 \times 18$ Hankel/shift-circulant matrix.
- **Analytical Inverse $W$-iDFT ($U_W^{-1}$, `Encode`):** Using $\sum_{l=0}^{17} y_l = -\sum_{j=0}^{17} x_j$ so $-7 \sum_j x_j = +7 \sum_l y_l$ cancels the $-7$ trace bias identically,
  $$\bigl(U_W^{-1}\bigr)_{j, l} = \mathbf{127^{-1}\bigl(\omega_{(j + l + 9) \bmod 18} - 7\bigr) \pmod q}.$$
- **MXU BAT Compilation:** Offline, $U_W$ and $U_W^{-1}$ compile via `CROSS` Basis-Aligned Transformation (`BAT`) into preknown $72 \times 72$ ($K=4$) or $144 \times 144$ ($K=8$) `uint8` matrices executed directly on the TPU MXU in **one layout-stationary pass with zero Rader prime-length FFTs and zero XLU shuffles**.

---

## 2. Ozaki Scheme II Coprime-Byte CRT vs. Byte-Limb Schoolbook on TPU v6e MXUs

### 2.1 Exact Dynamic-Range Thresholds & `int8` / `int32` Headroom at $n = 256$

In byte-limb schoolbook (`CROSS`), multiplying two runtime $256 \times 256$ matrices with $K$-byte limbs executes $K^2$ (`16` for $K=4$; `64` for $K=8$) `uint8 × uint8 -> int32` MXU GEMMs. **Ozaki Scheme II** (`arXiv:2504.08009` §3.1) instead reduces centered inputs $A, B \in (-q/2, q/2]^{256 \times 256}$ modulo $s$ pairwise-coprime byte moduli $m_0, \dots, m_{s-1} \le 256$ using **symmetric residues**:
$$(A_t)_{r, u} := A_{r, u} - m_t \left\lfloor \frac{A_{r, u}}{m_t} + \frac{1}{2} \right\rfloor \in \left[-\left\lfloor \frac{m_t}{2}\right\rfloor,\; \left\lceil \frac{m_t}{2}\right\rceil - 1\right] \subseteq [-128, 127].$$
For $m_0 = 256$, the residue $+128$ maps to $-128 \equiv +128 \pmod{256}$, so **every modulus $\le 256$ fits natively inside signed `int8` without overflow**. Every integer dot product $(A B)_{r, c} \in [-n \lfloor q/2\rfloor^2, +n \lfloor q/2\rfloor^2]$ is uniquely determined modulo $M_s = \prod_{t=0}^{s-1} m_t$ whenever $2 n \lfloor q/2 \rfloor^2 < M_s$:

| Target Limb Width ($n = 256$) | Coprime-Byte Set $m_0, \dots, m_{s-1}$ | $\log_2 M_s$ | Exact Range Threshold ($q_{\max}$ or $n_{\max}$) | INT8 MXU GEMMs (Ozaki-II vs. Schoolbook) | Worst-Case `i32` Accumulator (`sym i8` / `u8`) |
|---|---|---:|---|---:|---:|
| **28-Bit RNS** (`NPUFHE` $q_i < 2^{28}$) | **`m_8`** $= (256, 255, 253, 251, 247, 241, 239, 233)$ | **`63.5752`** | **$q_{\max} = 327,654,485 \approx 2^{28.29}$** | **`8` vs. `16` (`2.00×` fewer)** | `4,194,304` / `16,646,400` (`\ll 2^{31}-1`) |
| **30–32-Bit RNS** ($q_i < 2^{32}$) | **`m_9`** $= \mathbf{m}_8 \cup (229)$ | **`71.4144`** | **$q_{\max} \approx 2^{32.21}$** | **`9` vs. `16` (`1.78×` fewer)** | `4,194,304` / `16,646,400` (`129×` margin) |
| **Full 61-Bit $p_{61}$** (`2.29e18`) | **`m_17`** $= \mathbf{m}_9 \cup (227, 223, 211, 199, 197, 193, 191, 181)$ | **`132.6914`** | $\log_2(2\cdot 256 (p_{61}/2)^2) = \mathbf{128.9774}$ (**$n_{\max} = 3,359$**) | **`17` vs. `64` (`3.76×` fewer)** | `4,194,304` (`512×` margin) / `16,646,400` |

*(Primary-source note: Ozaki et al. `2504.08009` Eq. (19) omitted the prime `241` while including composite `217 = 7 × 31`, which is also coprime to the remaining primes; our `m_17` uses `241` and achieves $3.71$ bits of clean headroom over $2^{128.98}$.)*

### 2.2 Defeating VPU Division Starvation: MXU-BAT CRT-Mod + 16-Bit Fixed-Point Quotient + MXU-BAT Reconstruct

On TPU v6e, the INT8 MXU delivers **`1,836 TOPS`** while the 32-bit VPU delivers only **`7.17 TOPS`** (`256×` imbalance; `AlphaEvolve 2605.14718`). Naively reducing 61-bit inputs modulo 17 non-power-of-two bytes and running 133-bit multiprecision Garner/CRT reconstruction on the VPU would consume **`449.2 µs` of VPU time** per `ct × ct` block—completely starving the **`95.3 µs` MXU**!

We eliminate multiprecision VPU work entirely by reformulating both CRT conversions as tiny **preknown `int8`/`uint8` BAT GEMMs on the MXU** (`Suite 2`, `[EXECUTED]` bit-exact):

1. **MXU-BAT Forward CRT-Mod (`61-bit -> 17 × int8`):** Shift $x \in (-p_{61}/2, p_{61}/2]$ by $+2^{60}$ into $K = 8$ unsigned bytes $x^{(0)}, \dots, x^{(7)} \in [0, 255]$. Precompute the tiny **`136-byte`** ($17 \times 8$) signed `int8` matrix $W_{t, b} := (2^{8b} \bmod_{\pm} m_t) \in [-128, 127]$. Multiplying $W$ by the byte-decomposed operand matrix **on the MXU** produces bounded 18-bit integers $|\tilde{R}_t| \le 8 \cdot 128 \cdot 255 = 261,120$, which a **single 32-bit Barrett multiply-shift** (`4` VPU `i32` ops) reduces to $[-128, 127]$.
2. **Zero-Multiprecision CRT Wrap $k$ + $8 \times 18$ `uint8` BAT Mod-$p_{61}$ Reconstruction:** From the MXU's `int32` inner products $C'_t$, compute $u_t = \bigl((C'_t \bmod m_t) \cdot (M_{17}/m_t)^{-1}\bigr) \bmod m_t \in [0, m_t - 1]$ (**already a single `uint8` byte!**). Over $\mathbb{Z}$, exact Shenoy–Kumaresan / `FastBConv` CRT reconstruction gives:
   $$C = \sum_{t=0}^{16} u_t \frac{M_{17}}{m_t} - k \cdot M_{17}, \qquad \sum_{t=0}^{16} \frac{u_t}{m_t} = k + \frac{C}{M_{17}}, \qquad k \in \{0, 1, \dots, 17\}.$$
   **Why 16-bit fixed-point is 100% exact (zero failure probability):** Because $M_{17}$ has $3.71$ bits of slack over $2 c_{\max}$, $|C|/M_{17} \le 2^{127.98 - 132.69} = \mathbf{0.0381 \ll 0.50}$! Approximating $1/m_t$ by 16-bit integers $\tilde{w}_t = \lfloor 2^{16}/m_t + 1/2 \rceil$ incurs total error $\le 17 \cdot 255 \cdot 2^{-17} = 0.0331 < 0.50 - 0.0381 = 0.4619$, so:
   $$k = \left\lfloor \frac{2^{15} + \sum_{t=0}^{16} u_t \tilde{w}_t}{2^{16}} \right\rfloor \in [0, 17] \quad \text{is }\mathbf{100\%\text{ deterministic and bit-exact!}}$$
   Since $(u_0, \dots, u_{16}, k)$ are **18 single-byte `uint8` scalars**, reducing $C \bmod p_{61}$ collapses to a **single preknown $8 \times 18$ (`144-byte`!) `uint8 × uint8 -> int32` BAT GEMM on the MXU** using $\alpha_t = (M_{17}/m_t) \bmod p_{61}$ and $\alpha_{17} = (-M_{17}) \bmod p_{61}$, followed by **at most `3` Riesel shift-subtract passes** (`74b -> 67b -> 62b -> 61b`, down `4×` from `12` passes in byte-limb schoolbook!). Across the entire `ct × ct` block, forward + backward MXU-BAT CRT adds only **`+6.4%` MXU ops (`+5.8 µs`)** while slashing VPU time **`5.0×` (`449.2 µs -> 90.0 µs`)**.

---

## 3. Subring Matrix Bootstrapping (`2026/956` × `2026/811`) & Hoisted Compact-Shoup Roofline

### 3.1 Specializing `2026/956` and `2026/811` from $\Phi_{127}(W)$ to $\mathcal{O}_M = C_{127}^{(7)}$

```mermaid
flowchart LR
  subgraph Input["Encrypted 4096 x 4096 Block MatMul (H = 16..64)"]
    CT["Subring GL Ciphertexts\nN_RLWE = 9,216 (36 x 256^2 slots)\n7x smaller than Phi_127"]
    OZ["Ozaki-II Coprime-Byte MXU\n8 GEMMs (28b) or 17 GEMMs (p61)\n+ MXU-BAT CRT (3 Riesel passes)"]
    HOIST["Sum-Before-Switch_big Hoist\nAccumulate H = 16..64 Tr_Z blocks\nbefore 1 fused relinearization"]
    KS["PRG Seeded-a + Compact Shoup\nSwitch_big KSK: 3,171 -> 226.5 MB\n1-(limb,w) tile = 3.0 MiB in VMEM"]
    CT --> OZ --> HOIST --> KS
  end

  subgraph Boot["Subring Matrix Bootstrapping (0 Rader FFTs)"]
    B956["High-Precision Regime (2026/956)\n3-KSK CtS/StC via W <-> V Transpose\nR_aux shrinks 49x (8.13M -> 165.9k)"]
    B811["Low-Depth 6-Level Regime (2026/811)\nDepth-1 StC + Slice-Wise SHIP\nOnline Pt Pool: 254 -> 38 / slice (6.68x)"]
  end

  KS --> B811
  KS --> B956
```

1. **Crockett–Gentry–Kim–Lee–Lee (`ePrint 2026/956`) in $\mathcal{O}_M(W) \otimes_{\mathbb{Z}} \mathcal{O}_M(V)$:**
   - In `2026/956` (§3.3 & §4.2), `CtS`/`StC` batches slice ciphertexts along an auxiliary variable $V$, applies Hermitian transpose $(W \leftrightarrow V)$, multiplies on the right by $u_W(V^{-1}, U^{-1})$, and applies $\mathrm{Tr}_U$ in **3 key-switches total**.
   - Replacing $\Phi_{127}(W), \Phi_{127}(V)$ (`deg = 126`) by $\mathcal{O}_M(W), \mathcal{O}_M(V)$ (`deg = 18`) preserves exact trace linearity (`Suite 1` verifies $\mathrm{Tr}_{M/\mathbb{Q}}(a b^*) = 127 \widehat{A}\widehat{B}'^\top - 7(\widehat{A}\mathbf{1})(\widehat{B}'\mathbf{1})^\top$ bit-for-bit!), shrinks $R_{\mathrm{aux}}$ coefficient count by **$7^2 = 49\times$ (`8,128,512 -> 165,888` scalars)**, shrinks `ksk^{\mathrm{aux}}` by **`49×`**, and eliminates the prime-127 Rader FFTs along both $W$ and $V$ that made $R_{\mathrm{aux}}$ `8×` slower in `2026/956` Table 3! *(Note: polynomial `EvalMod` requires $\log_2(QP) \approx 748\text{–}868$ bits, so 128-bit security uses $C_{127}^{(3)}$ at $n=256$ ($N_{\mathrm{RLWE}} = 21,504$) or $2\times$ $X$-batched $N_{\mathrm{RLWE}} = 36,864$; by contrast, `2026/811` runs natively at $N_{\mathrm{RLWE}} = 9,216$!)*
2. **Shokri & Tsoutsos (`ePrint 2026/811`) Low-Depth Slice-Wise `SHIP` in $\mathcal{O}_M$:**
   - `2026/811` consumes only **6 multiplicative levels** (`1` grouped `StC` + `5` for $h = 31$ balanced product tree decryption-in-the-exponent), requiring $\log_2(QP) \approx 214\text{–}244$ bits—**128-bit secure directly at $N_{\mathrm{RLWE}} = 9,216$ (`L=5, k=2` 28-bit or `L=2, k=1` `p61`)!**
   - In `2026/811` §3.1 Eq. (11), the sparse secret $s_{\mathrm{sp}} = \sum_{e=0}^{h-1} c_e X^{u_e} \eta_{v_e}$ ($0 \le v_e < 18$) requires **zero encrypted $W$-axis `HMux`** because multiplication by $\eta_{v_e}$ is applied publicly to $A \bmod q_0$ via $(A \cdot \eta_{v_e})_{r_0, k} = \sum_{j=0}^{17} c_{j, v_e, k} A_{r_0, j}$.
   - **Online Plaintext Pool Drops `6.68×` (`254 -> 38`):** In `2026/811` §3.2, the factored online plaintext pool per $Y$-slice requires $2 d_W + 2$ `Encode` calls. Moving from $\Phi_{127}$ ($d_W = 126$) to $C_{127}^{(7)}$ ($d_W = 18$) cuts online plaintexts from **`254` to `38` per $Y$-slice** (unfactored bound `4,034 -> 578` at $\theta = 4$), each encoded via the $18 \times 18$ BAT circulant with **`0` Rader FFTs**, while grouped `StC` needs only `7` small cyclic-shift $W$-keys (`\eta_j \mapsto \eta_{(j+s)\bmod 18}`, zero reduction noise!).

### 3.2 Balancing TPU v6e HBM with Ozaki-II MXU via Hoisted Seeded/Compact-Shoup `Switch_big`

In Gentry–Lee `ct × ct` (`2026/956` Theorem 9), the extended key $(1, s(X,\eta), s^*(Y,\eta), s(X,\eta)s^*(Y,\eta))$ is invariant across inner block summation $h \in [0, H)$. Accumulating $\sum_{h=0}^{H-1} (\mathrm{Tr}_Z(d_{0,h}), \dots, \mathrm{Tr}_Z(d_{3,h}))$ **before** firing one fused `Switch_big` amortizes relinearization compute and KSK HBM traffic by $H = 16$ (`4096 × 4096` block matmul) to $H = 64$ (`16384 × 16384`). Pairing **on-chip PRG seeded-`a`** (`-50%` KSK by omitting `evk.a`) with **`NPUFHE` Compact Shoup** (`arXiv:2611.29353` §4.3: storing only $s_b = \lfloor b B / q \rfloor$ and recovering $b = s_b - \lfloor s_b(B-q)/B\rfloor$ locally in VRegs, `-50%` vs. paired Shoup `(b, s_b)`) cuts KSK HBM traffic **`4×`** vs. paired Shoup.

Table 1 reports deterministic **modeled Big-T roofline** numbers from `Suite 3` of [`ozaki_subring_matrix_boot_spike.py`](../spikes/ozaki_subring_matrix_boot_spike.py) on **1 cloud TPU v6e chip (`175 W`, modeled)**, alongside modeled `ASAP7` FHE silicon (for measured CPU kernels and synthesized RTL, see [`notes/benchmarks-and-rtl-synthesis.md`](./benchmarks-and-rtl-synthesis.md)):

| System / Single-Server Configuration *(all rows modeled roofline)* | $N_{\mathrm{RLWE}}$ (Matrices/ct) | `Switch_big` KSK Size | `T_MXU` / Block | `T_VPU` / Block *(Naive CRT)* | `T_HBM` / Block | Total / $256^2$ Block | Amortized `4096×4096` MatMul | Sustained Plaintext `GMAC/s` (`GMAC/s/W`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **A. TPU v6e Full $\Phi_{127}$ + `8×8` Schoolbook + Paired KSK** ($H=16$) | `64,512` (`252`) | `6,341.8 MB` | `2,605.0 µs` | `2,299.3 µs` | `423.3 µs` | `2,880.9 µs` | `46.83 ms` | `1,467.5` (`8.4`) |
| **B. TPU v6e Subring $C_{127}^{(7)}$ + `8×8` Schoolbook + Raw KSK** ($H=16$) | `9,216` (`36`) | `453.0 MB` | `352.2 µs` | `328.5 µs` | `43.2 µs` | `389.9 µs` | `44.36 ms` | `1,549.3` (`8.9`) |
| **C. TPU v6e $C_{127}^{(7)}$ + Ozaki-II (`s=18`, `p61`) + Hoisted `i32` CRT & Seeded KSK** ($H=16$) | **`9,216` (`36`)** | **`226.5 MB`** | **`110.4 µs`** | **`84.8 µs`** *(`3,085 µs`)* | **`34.6 µs`** | **`122.4 µs`** | **`13.93 ms`** | **`4,934.9` (`28.2`)** |
| **D. TPU v6e $C_{127}^{(7)}$ + Ozaki-II (`s=9`, `28b`) + Hoisted `i32` CRT & Compact-Shoup** ($H=16$) | **`9,216` (`36`)** | **`396.4 MB`** | **`130.7 µs`** | **`158.8 µs`** *(`3,905 µs`)* | **`47.5 µs`** | **`176.7 µs`** | **`20.11 ms`** | **`3,417.9` (`19.5`)** |
| **E. TPU v6e $C_{127}^{(7)}$ + Ozaki-II (`s=9`, `28b`) + Hoisted `i32` CRT & Compact-Shoup** ($H=64, B=4$) | **`9,216` (`36`)** | **`396.4 MB`** | **`121.5 µs`** | **`39.7 µs`** *(`3,819 µs`)* | **`16.2 µs`** | **`127.1 µs`** | **`14.46 ms`** | **`4,752.1` (`27.2`)** |
| **Custom `ASAP7` 7 nm `p61` Systolic ASIC *(modeled)*** (`44.9 mm²`, `31.1 W`, $n=128$) | `32,256` (`252`) | `378.0 MB` | *(`3,768` GMAC/s 61b)* | *Fused in-PE* | *`0%` stall* | `—` | `~7.5 ms` | **`~17,900` (`575.6`)** |

> [!IMPORTANT]
> **Key Synthesis Takeaway (`Block-Hoisted int32 Ozaki-II CRT`):**
> Unhoisted per-block CRT conversion across 17–18 coprime bytes would stall TPU v6e's `7.17 TOPS` VPU unless amortized across the block-matmul inner loop. Adding a single coprime byte (`m_18 = m_17 ∪ {179}`, $\log_2 M_{18} = 140.18$, $H_{\mathrm{CRT}} = 588$ and signed `int32` channel cap $H_{\max} = \lfloor (2^{31}-1)/(256 \cdot 128^2)\rfloor = \mathbf{511}$ for `p61`; `m_9 = m_8 ∪ {229}`, $\log_2 M_9 = 71.41$, $H_{\max} = 340$ for 28-bit) lets all $H = 16\text{..}64$ inner $256 \times 256$ GEMMs **accumulate directly inside `int32` CRT accumulators** (`max |i32| <= 2.68e8 << 2^31 - 1` at $H=64$, verified bit-exact in `Suite 2`), slashing KSK footprint **`28×`** (`6.34 GB -> 226.5 MB`), cutting modeled per-block latency **`23.5×`** (`2,880.9 µs -> 122.4 µs`), and delivering **`13.93 ms` modeled per $4096 \times 4096$ encrypted matrix multiplication (`4,935` plaintext GMAC/s)** on a single rentable TPU v6e chip!

---

## Primary References

- E. Crockett, C. Gentry, H. Kim, Y. Lee, and Y. Lee, *"Efficient Bootstrapping in Fully Homomorphic Encryption for Matrix Arithmetic,"* IACR ePrint `2026/956`, 2026.
- P. Shokri and N. G. Tsoutsos, *"Low-Depth Bootstrapping for Matrix-Native Homomorphic Encryption,"* IACR ePrint `2026/811`, 2026.
- K. Ozaki, Y. Uchino, and T. Imamura, *"Ozaki Scheme II: A GEMM-oriented emulation of floating-point matrix multiplication using an integer modular technique,"* `arXiv:2504.08009`, Apr 2025.
- C. Ke et al., *"NPUFHE: An Efficient CKKS Execution System for Ascend NPUs,"* `arXiv:2611.29353`, Nov 2026.
- Google / Google DeepMind, *"Accelerating Homomorphic Encryption on TPUs with AlphaEvolve,"* `arXiv:2605.14718`, May 2026.
- C. Peikert et al., *"Vive Galois! Part I: Optimal SIMD FHE,"* IACR ePrint `2025/1760`, Sep 2025; X. Meng et al., *"FHE on the Ring of Gaussian Periods,"* IACR ePrint `2026/927`, May 2026.
- C. Gentry and Y. Lee, *"Fully Homomorphic Encryption for Matrix Arithmetic,"* IACR ePrint `2025/1935`, Oct 2025.
- J. Tong et al., *"Leveraging ASIC AI Chips for Homomorphic Encryption (CROSS),"* IEEE HPCA 2026 (`ePrint 2026/160`).
