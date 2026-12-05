# The Gaussian-Period Subring `C_127^(7)` and Ozaki-II Coprime-Byte CRT for Matrix FHE

**Target.** The ring and the integer arithmetic under the C127 `ct x ct` datapath: the index-7
Gaussian-period subring that makes Gentry–Lee matrix FHE small (`deg_W = 18`, `N = 9,216`) with an exact
normal-basis noise expansion, and Ozaki-II coprime-byte CRT so a modular GEMM runs as a few `int8`
channel GEMMs. The subring is implemented; Ozaki-II exists as CPU kernels and a Lean certificate and is
the next step inside the device datapath. The datapath, its measurements and the cost model across devices
are in [`tpu-mxu-matrix-fhe-datapath.md`](./tpu-mxu-matrix-fhe-datapath.md).

Tags: `[Measured]` = a file under `validation/results/`, named; `[Modeled]` = output of
[`spikes/ozaki_subring_matrix_boot_spike.py`](../spikes/ozaki_subring_matrix_boot_spike.py)
(`python3 spikes/ozaki_subring_matrix_boot_spike.py`, five suites, `exit 0`); `[Mechanized]` = a Lean
theorem, named; `[External]` = a figure from a cited paper.

**Related notes:**
- [`c127-ctct-private-lora.md`](./c127-ctct-private-lora.md) (the implemented scheme) and
  [`gpu-fhe-rx6750xt.md`](./gpu-fhe-rx6750xt.md) (its device datapath)
- [`algebraic-substrates-and-vfhe-folding.md`](./algebraic-substrates-and-vfhe-folding.md) (Gaussian-period subring theory, `B61Ext5` quintic extension, `Symphony × HoistedB61` epoch folding)
- [`routing-first-asic-fpga-architecture.md`](./routing-first-asic-fpga-architecture.md) (planar nearest-neighbour `Riesel-61` systolic ASIC/FPGA tile, `50%` on-tile PRG `a`-polynomial key compression)
- [`high-speed-hss-ahmac-and-hybrid-fhe.md`](./high-speed-hss-ahmac-and-hybrid-fhe.md) (Matrix-HSS, Module-GEMM Matrix-`aHMAC`, 3-custodian carry-extracted rounding)

---

## 0. What the code implements

- **The subring.** `crates/dark-pouw/src/c127_ctct_lora.rs` works over `O_W = C_127^(7)`: `DEG_W = 18`,
  `H_7 = <2>` (the order-7 subgroup of `(Z/127)^*`), slot matrix `omega_{(l + w) mod 18}` with
  `omega_k = sum_{h in H_7} zeta^(3^k h)` (`slot_matrices`), integer structure constants of the normal basis
  (`normal_basis_mul_table`), and `gamma_W = 239` (`gamma_w`, asserted in the test
  `output_switch_exact_bound_matches_lean`; the slot product is checked against the table in
  `slot_product_matches_normal_basis_table_and_shift_is_galois`). The noise bound of every stage is computed
  from that `gamma_W`. Plaintext primes `t = 2,096,009`, `2,091,437` and RNS primes are `= 1 mod 127`, so all
  18 slots split (§1.1).
- **Ring shape.** The implemented ring is `Z[X, W] / (X^n + 1, O_W)` at `n = 512` with three 54-bit RNS
  primes, not the Gentry–Lee `Z[I, X] / (I^2 + 1, X^n - I)` at `n = 256` over `p61` or 28-bit primes that §1–§3
  price. Both have `N = 9,216`. The security estimate is for the implemented one
  (`spikes/c127_ctct_lwe_estimate.py`: `167.6` bits classical core-SVP).
- **The `W` transform on the device.** `crates/dark-pouw/shaders/fhe/slot.comp` evaluates the `18 x 18`
  Hankel matrix as a cyclic convolution over `x^18 - 1` by CRT, 82 multiplications per point, bit-identical to
  the CPU (`[Measured]` gate in `validation/results/gpu_fhe_rx6750xt.json`). §1.3's closed-form inverse and
  `BAT` compilation are the matrix-unit form of the same transform.
- **Ozaki-II.** CPU kernels `ozaki8_gemm_256` (28-bit RNS prime) and `ozaki17_gemm_256_p61` in
  `benches/src/lib.rs`, checked bit-exact against schoolbook before timing in `benches/src/bin/bench_hfhss.rs`
  (reported timings in [`benchmarks-and-rtl-synthesis.md`](./benchmarks-and-rtl-synthesis.md) §2.2).
  `[Mechanized]` `ozaki_crt8_and_crt17_injective` in `lean/Hfhss/CarryRoundingAndFolding.lean`: both lists
  pairwise coprime, `prod m_17 > 2 * 256 * ((p61 - 1) / 2)^2`, the `int32` diagonal bound, and CRT
  injectivity below `prod m_17`. The C127 device GEMM does not use it yet: it runs 49 byte products per 54-bit
  modular product. Target: Ozaki-II channels in that GEMM, with a Lean certificate for the channel list at the
  implemented primes and contraction length
  ([`tpu-mxu-matrix-fhe-datapath.md`](./tpu-mxu-matrix-fhe-datapath.md) §0.2).
- **Not implemented:** the subring bootstrapping of §3.1, PRG-seeded compact-Shoup `Switch_big` in the form
  §3.2 prices (the implemented keys are seeded in `a`), MXU-BAT CRT conversions (§2.2).

## Summary

Pairing $n = 256$ systolic tiles with the 61-bit Riesel prime $p_{61} = 2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1$ exposes two problems:
1. **$\Phi_{17}$ against $\Phi_{127}$.** Over $\mathbb{F}_{p_{61}}$, $\mathrm{ord}_{17}(p_{61}) = 16$ ($\Phi_{17}(W)$ is inert), while $\Phi_{127}(W)$ splits completely ($\mathrm{ord}_{127}(p_{61}) = 1$). Full $\Phi_{127}(W)$ ($\varphi(127) = 126$) makes the ring dimension at $n = 256$ $N_{\mathrm{RLWE}} = 2 \cdot 256 \cdot 126 = \mathbf{64,512}$ ($16.52\text{M}$ coefficients in $R'$), `Switch_big` keys **`1.59–3.17 GB`**, and prime-length-127 Rader FFTs (`8×` slower for `4×` more coefficients in Crockett et al. `2026/956` Table 3, `[External]`).
2. **64 byte-limb GEMMs and 12 reduction passes.** Multiplying two runtime $256 \times 256$ matrices modulo $p_{61}$ by unsigned byte-limb schoolbook needs $8^2 = \mathbf{64}$ INT8 GEMMs per modular product (`16` for 28–31-bit RNS primes) plus 11–12 sequential 7-bit shift-subtract passes on the vector unit.

Five 2025–2026 results combine into one datapath: **Gaussian-period cyclotomic subrings** (`Peikert et al. 2025/1760`; `Meng et al. 2026/927`), **Ozaki Scheme II coprime-byte CRT GEMMs** (`Ozaki, Uchino & Imamura, arXiv:2504.08009`), **Basis-Aligned Transformation (`BAT`) residue tables** (`CROSS`, `HPCA 2026`), **subring matrix bootstrapping** (`Crockett et al. 2026/956` × `Shokri & Tsoutsos 2026/811`), and **PRG seeded-`a` + `NPUFHE` compact-Shoup KSK compression** (`Ke et al., arXiv:2611.29353`):

1. **Index-7 Gaussian-period subring $C_{127}^{(7)}$ (`deg = 18`, $N_{\mathrm{RLWE}} = 9,216$, `0` Rader FFTs, §1).** Restricting $W$ from $\mathbb{Z}[\zeta_{127}]$ to $\mathcal{O}_M = \mathbb{Z}[\zeta_{127}]^H$, $|H| = 7$, shrinks $N_{\mathrm{RLWE}}$ **`7.00×`** (`64,512 -> 9,216`, **`36` exact $256 \times 256$ integer matrices** per ciphertext; or index-3 `deg = 42`, $N_{\mathrm{RLWE}} = 10,752$ at $n = 128$). In the normal period basis $\{\eta_0, \dots, \eta_{17}\}$ the bilinear $\ell_\infty$ expansion factor is **`239`** (`251` in $\Phi_{127}$; **`6,467,567,504,850,945`** in the monomial suborder $\mathbb{Z}[\eta_0]$, of index $\approx 2^{181.75}$), Galois automorphisms are **18-point cyclic shifts**, and $U_W$, $U_W^{-1}$ have **closed-form $18 \times 18$ shift-circulant forms** (`(U_W^{-1})_{j,l} = 127^{-1}(\omega_{(j+l+9)\bmod 18} - 7) \bmod q`).
2. **Ozaki-II coprime-byte CRT (`2.00×–3.76×` fewer int8 GEMMs, §2).**
   - **28-bit RNS primes** ($q_i \le 327,654,485 \approx 2^{28.29}$, the `NPUFHE` range $2^{27} < q_i < 2^{28}$): `m_8 = (256, 255, 253, 251, 247, 241, 239, 233)` ($M_8 \approx 2^{63.58}$) gives an exact $256 \times 256$ modular GEMM in **8 signed `int8` GEMMs** (`16` by schoolbook); adding `229` (`m_9`, $M_9 \approx 2^{71.41}$) covers **30–32-bit primes** in **9**.
   - **61-bit $p_{61}$** at $n = 256$ (up to $n_{\max} = 3,359$): `m_17 = (256, 255, ..., 181)` ($M_{17} \approx 2^{132.69} > 2 \cdot 256 \cdot (p_{61}/2)^2 \approx 2^{128.98}$) gives **17 GEMMs against 64**, worst-case `|i32|` $= 4,194,304$ with symmetric `int8` residues (`512×` below `INT32_MAX`; unsigned `u8` max $16,646,400$).
   - **CRT conversions on the matrix unit.** Forward reduction is a preknown $17 \times 8$ `int8 × uint8` GEMM; the CRT wrap integer $k \in [0, 17]$ comes from a **16-bit fixed-point dot product**, exact because $|C|/M_{17} \le 0.0381 \ll 0.5$; reduction mod $p_{61}$ is a **single $8 \times 18$ `uint8` BAT GEMM** plus **at most 3 Riesel shift-subtract passes** (down from 12).
3. **Subring bootstrapping and hoisted key switching (§3).** Specializing `2026/956` and `2026/811` to $C_{127}^{(7)}$ shrinks `2026/956`'s auxiliary ring $R_{\mathrm{aux}}$ **$49\times$** (`8.13M -> 165.9k` scalars) and `2026/811`'s online `SHIP` plaintext pool **`6.68×`** (`254 -> 38` per slice). Accumulating $H = 16\text{..}64$ inner blocks inside `int32` CRT channels ($H_{\max} = \min(588_{\mathrm{CRT}}, 511_{i32}) = \mathbf{511}$) before one backward CRT, with PRG seeded-`a` / compact-Shoup `Switch_big`, shrinks KSKs `6,341.8 MB -> 226.5 MB`. The priced configurations are in [`tpu-mxu-matrix-fhe-datapath.md`](./tpu-mxu-matrix-fhe-datapath.md) §4.3 (`[Modeled]`).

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
> **Non-Monogenicity & Monomial-Basis Falsifier (`Suite 1`, executed in the spike):**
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
- **MXU BAT Compilation:** Offline, $U_W$ and $U_W^{-1}$ compile via `CROSS` Basis-Aligned Transformation (`BAT`) into preknown $72 \times 72$ ($K=4$) or $144 \times 144$ ($K=8$) `uint8` matrices executed on a matrix unit in **one layout-stationary pass with zero Rader prime-length FFTs and zero cross-lane shuffles** (`[Modeled]`).
- **Implemented form.** `slot_matrices` in `c127_ctct_lora.rs` builds $U_W$ and inverts it by Gauss–Jordan modulo each prime; on the device `slot.comp` applies the Hankel matrix as an 82-multiplication CRT cyclic convolution. The closed-form inverse above is not used by the code; using it, and running the transform as a `uint8` GEMM on the int8 path, is the matrix-unit target.

---

## 2. Ozaki Scheme II Coprime-Byte CRT vs. Byte-Limb Schoolbook on an int8 Matrix Unit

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

### 2.2 Keeping CRT Off the Vector Unit: MXU-BAT CRT-Mod + 16-Bit Fixed-Point Quotient + MXU-BAT Reconstruct

On TPU v6e, the INT8 MXU delivers **`1,836 TOPS`** while the 32-bit VPU delivers **`7.17 TOPS`** (`256×` imbalance; `AlphaEvolve 2605.14718`, `[External]`). Reducing 61-bit inputs modulo 17 non-power-of-two bytes and running 133-bit multiprecision Garner/CRT reconstruction on the VPU would take **`449.2 µs` of VPU time** per `ct × ct` block against a **`95.3 µs` MXU** span (`[Modeled]`).

Both CRT conversions become small **preknown `int8`/`uint8` BAT GEMMs on the matrix unit**, removing the multiprecision vector work (`Suite 2`, checked bit-exact in the spike; not in the device datapath yet):

1. **MXU-BAT Forward CRT-Mod (`61-bit -> 17 × int8`):** Shift $x \in (-p_{61}/2, p_{61}/2]$ by $+2^{60}$ into $K = 8$ unsigned bytes $x^{(0)}, \dots, x^{(7)} \in [0, 255]$. Precompute the tiny **`136-byte`** ($17 \times 8$) signed `int8` matrix $W_{t, b} := (2^{8b} \bmod_{\pm} m_t) \in [-128, 127]$. Multiplying $W$ by the byte-decomposed operand matrix **on the MXU** produces bounded 18-bit integers $|\tilde{R}_t| \le 8 \cdot 128 \cdot 255 = 261,120$, which a **single 32-bit Barrett multiply-shift** (`4` VPU `i32` ops) reduces to $[-128, 127]$.
2. **Zero-Multiprecision CRT Wrap $k$ + $8 \times 18$ `uint8` BAT Mod-$p_{61}$ Reconstruction:** From the MXU's `int32` inner products $C'_t$, compute $u_t = \bigl((C'_t \bmod m_t) \cdot (M_{17}/m_t)^{-1}\bigr) \bmod m_t \in [0, m_t - 1]$ (**already a single `uint8` byte!**). Over $\mathbb{Z}$, exact Shenoy–Kumaresan / `FastBConv` CRT reconstruction gives:
   $$C = \sum_{t=0}^{16} u_t \frac{M_{17}}{m_t} - k \cdot M_{17}, \qquad \sum_{t=0}^{16} \frac{u_t}{m_t} = k + \frac{C}{M_{17}}, \qquad k \in \{0, 1, \dots, 17\}.$$
   **Why 16-bit fixed-point is 100% exact (zero failure probability):** Because $M_{17}$ has $3.71$ bits of slack over $2 c_{\max}$, $|C|/M_{17} \le 2^{127.98 - 132.69} = \mathbf{0.0381 \ll 0.50}$! Approximating $1/m_t$ by 16-bit integers $\tilde{w}_t = \lfloor 2^{16}/m_t + 1/2 \rceil$ incurs total error $\le 17 \cdot 255 \cdot 2^{-17} = 0.0331 < 0.50 - 0.0381 = 0.4619$, so:
   $$k = \left\lfloor \frac{2^{15} + \sum_{t=0}^{16} u_t \tilde{w}_t}{2^{16}} \right\rfloor \in [0, 17] \quad \text{is }\mathbf{100\%\text{ deterministic and bit-exact!}}$$
   Since $(u_0, \dots, u_{16}, k)$ are **18 single-byte `uint8` scalars**, reducing $C \bmod p_{61}$ collapses to a **single preknown $8 \times 18$ (`144-byte`!) `uint8 × uint8 -> int32` BAT GEMM on the MXU** using $\alpha_t = (M_{17}/m_t) \bmod p_{61}$ and $\alpha_{17} = (-M_{17}) \bmod p_{61}$, followed by **at most `3` Riesel shift-subtract passes** (`74b -> 67b -> 62b -> 61b`, down `4×` from `12` passes in byte-limb schoolbook!). Across the `ct × ct` block, forward + backward MXU-BAT CRT adds **`+6.4%` MXU ops (`+5.8 µs`)** and cuts VPU time **`5.0×` (`449.2 µs -> 90.0 µs`)** (`[Modeled]`).

---

## 3. Subring Matrix Bootstrapping (`2026/956` × `2026/811`) & Hoisted Compact-Shoup Key Switching (design, not built)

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

### 3.2 Hoisted CRT accumulation and the compact `Switch_big` key

In Gentry–Lee `ct × ct` (`2026/956` Theorem 9), the extended key $(1, s(X,\eta), s^*(Y,\eta), s(X,\eta)s^*(Y,\eta))$ is invariant across inner block summation $h \in [0, H)$. Accumulating $\sum_{h=0}^{H-1} (\mathrm{Tr}_Z(d_{0,h}), \dots, \mathrm{Tr}_Z(d_{3,h}))$ **before** one fused `Switch_big` amortizes relinearization compute and KSK traffic by $H = 16$ (`4096 × 4096` block matmul) to $H = 64$ (`16384 × 16384`). **On-chip PRG seeded-`a`** (`-50%` KSK by omitting `evk.a`) with **`NPUFHE` compact Shoup** (`arXiv:2611.29353` §4.3: store only $s_b = \lfloor b B / q \rfloor$ and recover $b = s_b - \lfloor s_b(B-q)/B\rfloor$ in registers, `-50%` against paired Shoup `(b, s_b)`) cuts KSK traffic **`4×`** against paired Shoup. The implemented scheme already expands the `a` halves from a seed, on the CPU and on the device ([`gpu-fhe-rx6750xt.md`](./gpu-fhe-rx6750xt.md)); compact Shoup is not implemented.

> [!IMPORTANT]
> **Hoisted `int32` Ozaki-II CRT: the accumulation bound (`Suite 2`).**
> Unhoisted per-block CRT conversion across 17–18 coprime bytes would stall a vector unit unless amortized across the block-matmul inner loop. One more coprime byte (`m_18 = m_17 ∪ {179}`, $\log_2 M_{18} = 140.18$, $H_{\mathrm{CRT}} = 588$, and signed `int32` channel cap $H_{\max} = \lfloor (2^{31}-1)/(256 \cdot 128^2)\rfloor = \mathbf{511}$ for `p61`; `m_9 = m_8 ∪ {229}`, $\log_2 M_9 = 71.41$, $H_{\max} = 340$ for 28-bit) lets all $H = 16\text{..}64$ inner $256 \times 256$ GEMMs **accumulate inside `int32` CRT accumulators** (`max |i32| <= 2.68e8 << 2^31 - 1` at $H=64$, checked bit-exact in `Suite 2`). `H = 512` overflows the `int32` cap.
>
> What that buys on the model (`[Modeled]`, rows A–E of [`tpu-mxu-matrix-fhe-datapath.md`](./tpu-mxu-matrix-fhe-datapath.md) §4.3, which also carries the modeled `ASAP7` systolic ASIC row): KSK `6.34 GB -> 226.5 MB` (`28×`) and per-block time `2,880.9 µs -> 122.4 µs` (`23.5×`) between our own full-$\Phi_{127}$ schoolbook configuration and the subring + Ozaki-II + hoisted configuration.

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
