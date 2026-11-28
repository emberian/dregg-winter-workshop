# Datapath-Rate Matrix-Native FHE and Fused `vFHE` on AI-Accelerator Systolic Arrays

**Executable companion (`exit 0`, zero dependencies):** [`../spikes/tpu_matrix_fhe_roofline.py`](../spikes/tpu_matrix_fhe_roofline.py)

---

## 0. Executive Summary & Verdicts

1. **Why 1D Slot-Encoded RLWE Matrix Multiplication Underperforms on TPUs (`§1`):**
   Even with `CROSS` (`HPCA 2026`, `BAT` + `MAT`), 1D slot-encoded matrix multiplication (`Halevi-Shoup 2018`, `JKLS 2018`, `Aikata-Roy 2024`, `THOR 2024`) remains trapped behind three hardware walls on TPU v5e/v6e:
   - **Runtime Galois automorphism gather/scatter (`XLU` wall):** $\psi_d : X \mapsto X^{5^d \bmod 2N}$ permutes runtime ciphertext coefficients across both dimensions of the coarse `(8, 128)` 32-bit `VReg` (`4 KiB` SIMD tile). Because the ciphertext is unknown offline, `MAT` cannot fold sequential slot rotations into static matrices (`21%` of `Rotate` and `35.6%` of bootstrapping latency in `CROSS`, dropping `MXU` share to `24%`).
   - **Multi-key HBM streaming + VPU-bound `KeyInnerProd`:** `JKLS`-family `ct x ct` multiplication of $256 \times 256$ matrices requires $O(n)$ distinct rotation evaluation keys (`~0.88–25 GB` aggregate across levels), blowing past `16 MiB` (TPU v5e) and `32 MiB` (TPU v6e) `VMEM`. Worse, `KeyInnerProd` has per-point reduction width $d_{\text{num}} \cdot K = 12 \ll 256$ (`0.29%` systolic fill on a `256x256` `MXU`), forcing `CROSS` to execute evaluation-key inner products on the `VPU` (`51%` of `HE-Mult` time).
   - **$O(N^{3/2})$ layout-stationary NTT inflation:** Avoiding butterfly `XLU` shuffles at $N = 2^{16}$ via `MAT` 3-step NTT inflates arithmetic by $2\sqrt{N}/\log_2 N = 32\times$ (`16x` net slowdown vs dedicated butterfly silicon in `CROSS §V-G`).

2. **Exact Match Between Gentry-Lee Matrix-FHE (`2025/1935`) and TPU `MXU` Geometry (`§2`):**
   Setting Gentry-Lee's matrix dimension $n = 128$ (matching TPU v5e's `128x128` systolic array) and $n = 256$ (matching TPU v6e's `256x256` systolic array) over $R'_q = \mathbb{Z}_q[I, X, Y, W]/\langle I^2+1, X^n - I, Y^n - I, \Phi_p(W)\rangle$ with $Y$-independent secret $s(I, X, W) \in R_q$:
   - **Zero slot rotations, 8 dense $\mathbb{Z}_{q_\ell}$ GEMMs packed as one `(2n) x n x (2n)` block contraction:** In the split $(I, W)$-evaluation domain (`Z_{q_l}[I]/(I^2+1) ~= Z_{q_l} x Z_{q_l}`), all four `Tr_Z` ciphertext-component products $(b_u \circledast b_v, b_u \circledast a_v, a_u \circledast b_v, a_u \circledast a_v)$ fuse into a single dense `(512 x 256) @ (256 x 512)` contraction per $(\pm, W\text{-slot}, \text{limb})$ on TPU v6e (`(256 x 128) @ (128 x 256)` on TPU v5e), doubling systolic operand reuse.
   - **Exact `runtime x runtime` `u8 x u8 -> i32` diagonal-grouped outer-product GEMMs:** Unlike `CROSS`'s `BAT` (which requires one preknown operand), `ct x ct` decomposes both runtime matrices into $K$ unsigned bytes and accumulates equal-radix diagonals $D^{(d)} = \sum_{i+j=d} A^{(i)} B^{(j)}$ directly in `int32` systolic accumulators. At $n = 256$, a single tile maxes at $256 \times 255^2 = 16,646,400$ (`128.9x` headroom below `2^31 - 1`), and even summing all $K = 8$ diagonal pairs inside `int32` peaks at **`133,171,200 < 2^27` (`16.1x` headroom, zero overflow)**.
   - **Arithmetic winner (`K=4` 31-bit RNS vs `K=8` $p_{61}$ vs `MORPH` extended-RNS):**
     - **31-bit RNS primes $q_\ell = 17 r_\ell \cdot 2^{16} + 1$ (`K = 4`, e.g., sieved $q_0 = 1,086,259,201$)** simultaneously satisfy $4 \cdot 256 \cdot 17 \mid (q_\ell - 1)$ AND $q_\ell \bmod 2^{16} = 1$ (halving 16-bit Montgomery `VPU` multiplications). Two 31-bit limbs cost **$2 \times 4^2 = 32$ `INT8` tile GEMMs** per ~61 bits of modulus.
     - **61-bit Riesel $p_{61} = 2^{61} - 2^{54} + 1$ (`K = 8`)** costs **$8^2 = 64$ `INT8` tile GEMMs** (`2.0x` worse on `MXU`) AND suffers two non-obvious algebraic/datapath penalties discovered and verified in [`tpu_matrix_fhe_roofline.py`](../spikes/tpu_matrix_fhe_roofline.py): **(a)** $2^{61} \equiv 2^{54} - 1 \pmod{p_{61}}$ sheds only **$7$ bits per pass** (`61 - 54 = 7`), requiring **`11–12` sequential `VPU` shift-subtract passes (`~88` `u32` ops/coeff vs `24` for $K=4$)**; **(b)** $\operatorname{ord}_{17}(p_{61} \bmod 17) = \operatorname{ord}_{17}(3) = 16$, so **$\Phi_{17}(W)$ stays irreducible of degree 16 over $\mathbb{F}_{p_{61}}$** (`16x` `ct x ct` penalty unless $p = 127$ is chosen, since $p_{61} - 1 = 127 \cdot 2^{54}$ splits $\Phi_{127}$ into 126 slots!).
     - **`MORPH`'s extended-RNS lazy reduction (`DAC 2026`)** is designed for non-factorable prime fields (256–753 bits); applying it to already-RNS FHE moduli doubles memory and exceeds direct limb-GEMM compute (`80+` vs `32` `INT8` tiles per 61 bits), remaining useful only as `BAT-BConv` inside `Switch_big`.
   - **W-axis `BAT` eliminates Rader's FFT — and power-of-two $\Phi_{2^k}(W)$ is cryptographically broken (`§2.3`):**
     - **Security Refutation (Constructive Falsifier):** Replacing $\Phi_p(W)$ with $\Phi_{2^k}(W) = W^{2^{k-1}} + 1$ violates $\gcd(4n, p) = 1$. Over $\mathbb{Z}_q[I, X]/\langle I^2+1, X^n - I\rangle$, $W^{2^{k-1}} + 1$ factors publicly into $\varphi(2^k)$ linear roots $W = X^{(2n/2^k)(2r+1)}$, splitting nominal degree-$2n\varphi(2^k)$ RLWE into $\varphi(2^k)$ independent RLWE instances of tiny degree $2n \in \{256, 512\}$ (`< 15` bits of security).
     - **Composite odd $p = 51 = 3 \times 17$ ($\varphi(51) = 32$):** Satisfies $\gcd(4n, 51) = 1$, giving exact $N_{\text{RLWE}} = 2 \cdot 128 \cdot 32 = 8,192$ for TPU v5e ($n = 128$) with $2 \times 16$ 2D torus inter-matrix rotations (verified bit-exact in Python).
     - **Zero Rader's FFT for $p = 17$:** `ct x ct` stays in the $W$-evaluation domain (`0` $W$-transforms). Inside `Switch_big`, the length-16 $W$-DFT is a preknown $16 \times 16$ Vandermonde matrix compiled via `BAT` into a `64x64` `uint8` `MXU` GEMM across `131,072` fibres (`0.58 us`/limb on TPU v6e, `0` `XLU` shuffles). Likewise, $X$ and $Y$ have small length $n \in \{128, 256\}$, executing as 1-step `BAT` `MXU` GEMMs with **zero intermediate twiddle `VPU` passes and zero transposes**.

3. **Breaking the `Switch_big` KSK HBM Wall (`§3`):**
   - At $(n = 256, p = 17, L = 5, k = 2, d_g = 3)$, $(\text{ksk}_1 + \text{ksk}_2) \in (R'_{q q_o})^{4 d_g}$ occupies **`704.64 MB` (`672.0 MiB`)** — **`21x` larger than TPU v6e's `32 MiB` `VMEM`**, refuting naive whole-key SRAM residency.
   - However, in the $(I, X, Y, W)$-NTT domain, a single `(limb, w_slot)` tile of both keys is **`6.00 MiB`** (`1.50 MiB` at $n = 128$), fitting comfortably inside `32 MiB` `VMEM` (`16 MiB` on v5e) alongside a batch slice of $B$ ciphertexts (`eff_b = 11` on v6e, `32` at sub-tiled `X`). Combined with **(a) fused single-`ModDown`** across $d_1 \odot \text{ksk}_1 + d_3 \odot \text{ksk}_2$ (`-50%` `ModDown` cost), **(b) `Sum-Before-Switch_big` inner-block hoisting** ($M = 16$ for $4096 \times 4096$ matmul), and **(c) depth-adaptive `HKS -> KLSS` switching** (`HKS` wins at $L = 5$ with `704.6 MB` vs `805.3 MB`; `KLSS` wins at $L \ge 18$, cutting $L = 38$ KSK from `5.34 GB` to `2.42 GB` and 3D-NTTs from `424` to `190`), HBM traffic drops to **`56.0 MB` per 32-matrix block (`34.2 us` HBM span vs `299.5 us` compute — completely compute-bound!)**.
   - Across the 5-device fleet on $4096^2$ block-hoisted Gentry-Lee (`B=32, M=16`), **TPU v6e sits right at the `MXU`/`VPU` balance ridge (`254.9 us` `MXU` vs `299.5 us` `VPU`, `329.0 us` total = `10.3 us` per $256 \times 256$ integer matrix)**, achieving **`6.374 Gbps` sustained exact plaintext output** and **`9.325 encrypted GMAC/s/W`** — **`3.0x` higher perf/W than NVIDIA H100 (`3.118`), `1.88x` higher than NVIDIA B200 (`4.964`), and `38.4x` higher than AMD RX 6750 XT (`0.243`)**.

4. **Fused On-Chip `vFHE` on a Single TPU (`§4`):**
   - Spilling Gentry-Lee's intermediate $(Q_{\text{quot}}, R_{\text{rem}})$ witness (`671.1 MB`/block) to HBM and hashing degree-7 Poseidon2 leaves on the `VPU` slows TPU v6e down by **`45.10x`** (`14.84 ms` vs `329.0 us`).
   - Consuming $(Q_{\text{quot}}, R_{\text{rem}})$ directly from `VRegs`/`VMEM` via **`BAT`-compiled `Gruen` Mode-2 `EinSumcheck`** (`0.0 MB` extra HBM) plus **`MXU` `BAT`-Ajtai MSIS commitments** on the already byte-decomposed `VReg` limbs cuts **100%-proved `vFHE` to `1.88x` (`618.6 us` total, `24.0x` faster than unfused)**, and **`1.03x` (`+2.8%` overhead)** under `2%` commit-then-audit sampling.

---

## 1. Why 1D Slot-Encoded RLWE Matmul Bottlenecks on TPUs

### 1.1 Architectural Ratios and Granularity Constraints on Google TPUs

All on-chip compute and data movement on TPU v4/v5e/v6e operate strictly on `(8, 128)` 32-bit vector registers (`VReg`, `4 KiB` per register) across four units (`CROSS §II-B`, `MORPH §2.1`):

| Hardware Unit | Native Operation | TPU v5e (1 chip / 1 TC) | TPU v6e Trillium (1 chip / 1 TC) | Asymmetric Penalty |
| :--- | :--- | :--- | :--- | :--- |
| **`MXU`** (Systolic Array) | `u8 x u8 -> i32` / `bf16` | `128x128` (`393.2 INT8 TOPS`) | `256x256` (`1,836.0 INT8 TOPS`) | Requires dense `>= 128` / `>= 256` contractions |
| **`VPU`** (SIMD Vector ALU) | `u32` add/shift/mul16 | `3.07 INT32 TOPS` (`128:1` vs MXU) | `7.17 INT32 TOPS` (`256:1` vs MXU) | `~18–24` `u32` ops per 31-bit Montgomery mul |
| **`XLU`** (Cross-Axis Permute) | `(8, 128)` transpose/shuffle | `~6.14 TB/s` tile, `1 elem/cyc` scalar | `~14.3 TB/s` tile, `1 elem/cyc` scalar | Non-tile-aligned gather wastes up to `1024x` |
| **`VMEM` -> `HBM`** | `4 KiB`-aligned DMA | `16 MiB` VMEM, `819.3 GB/s` HBM2e | `32 MiB` VMEM, `1,638.5 GB/s` HBM3 | `CMEM` (`128 MiB` on v4) removed on v5e/v6e |

### 1.2 Three Structural Bottlenecks of 1D Slot/Coefficient Matrix FHE

In standard univariate RLWE over $R_Q = \mathbb{Z}_Q[X]/(X^N + 1)$ (`N = 2^15..2^16`), matrix multiplication faces an outside-in mismatch:

1. **Non-`MAT`-able Galois Automorphisms (`JKLS18`, `HS18`, `AR24`, `MYJK24`):**
   Multiplying encrypted $256 \times 256$ matrices via `JKLS18` requires $65,536$ slots ($N = 2^{17}$, or $8$ block products of $128 \times 128$ across $4$ ciphertexts at $N = 2^{15}$), executing `~1,024` `HE-Mult`s and `~1,536` `Rotate`s. Each `Rotate` applies $\psi_d(i) = i \cdot 5^d \bmod N$, scattering adjacent indices across both the `8`-row and `128`-column axes of `VReg`. Because `c_0, c_1` are runtime ciphertexts, `CROSS`'s `MAT` cannot absorb $\psi_d$ offline (`CROSS §V-C.d, §V-E`), leaving `21%` of `Rotate` (`35.6%` of bootstrapping) stalled on `XLU`/VMEM gather-scatter.
2. **Evaluation-Key HBM Streaming + VPU-Bound `KeyInnerProd`:**
   In `CROSS` Set D ($N = 65,536, L = 51, k = 17, d_{\text{num}} = 3$), a *single* rotation key occupies $2 \times 3 \times 68 \times 65,536 \times 4\text{ B} = \mathbf{107.0\text{ MB}}$ (`102.0 MiB`). Even at shallow depth $L = 5, k = 2, N = 32,768$, `160` distinct BSGS rotation keys total **`880 MB`** (`> 27x` TPU v6e `VMEM`), forcing uncached HBM streaming on every rotation step. Furthermore, `KeyInnerProd` contracts only $d_{\text{num}} \cdot K = 12$ byte limbs per coefficient: mapping `8 x 12` onto a `256 x 256` `MXU` yields **`0.15%–0.29%` systolic utilization**, forcing `CROSS` (`Appendix §I`) to keep `KeyInnerProd` on the `VPU` (`51%` of `HE-Mult` latency).
3. **Comparison Against Recent Matrix-Ring and Normal-Basis Alternatives (`Table 1`):**
   - **Coefficient-encoded matmul (`Bae et al. CRYPTO'24`, `Park EUROCRYPT'25`):** Locks matrix dimension to ring degree $N \ge 4096$ and requires expensive $O(\sqrt{N})$-rotation `SlotToCoeff`/`CoeffToSlot` transforms before any elementwise nonlinearity (`Gentry-Lee §1.1`).
   - **Module-LWE Matrix-Ring FHE (`Mali 2025/972`):** Generalizes ciphertexts to $M_d(R'_q)$ (`d = 256, N' = 32`), but noncommutativity produces a quadratic term $C_1 S D_1 S$ whose superoperator $\Psi_2 \in M_{d^2 \times d^4}(R'_q)$ inflates naive relinearization keys to $O(d^4)$ ciphertexts — and even with `§3.5` column compression ($O(d^3)$), `ksk` exceeds **`90.2 GB`** at $(d = 256, L = 5)$, taking `> 55 ms` of pure HBM read per operation.
   - **Cohn-Umans / Block-Strassen Self-Dual Normal Bases (`Izbudak et al. 2026/1592`):** Eliminates `CMult` basis switching via `SDNB`, but single-ciphertext capacity is bounded by $\tilde{O}(N_{\text{RLWE}}^{1/\log_2 7}) \le 32$; a $256 \times 256$ product requires $7^3 = 343$ `ct x ct` multiplications plus `320` towered Galois trace automorphisms (`~39.8 ms` on TPU v6e).

| Paradigm ($256 \times 256$ Encrypted Matmul, $L = 5$, $\lambda \ge 128$) | Matrices / Op | Automorphisms | KSK Footprint | Amortized / $256^2$ on TPU v6e | Primary Hardware Bottleneck |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **1D Slot RLWE (`JKLS18` + `CROSS`)** | `1` | `1,536` | `0.88 GB` | `~233,100 us` (`233 ms`) | `XLU` gather + `VPU` `evk` + HBM KSK |
| **Module-LWE Matrix-Ring (`Mali 2025/972`, col-opt)** | `32` | `0` | `90.20 GB` | `~1,720 us` (HBM floor) | $O(d^3\text{–}d^4)$ superoperator KSK OOM |
| **Block-Strassen `SDNB` (`Izbudak 2026/1592`)** | `1` | `320` | `0.14 GB` | `~39,800 us` (`39.8 ms`) | $343$ `Mult`s + $320$ `XLU` trace auts |
| **Gentry-Lee + Limb-GEMM + `BAT`-3D (`M=1`, `B=32`)** | **`32`** | **`0`** | **`0.705 GB`** | **`64.0 us`** (`10.3 us` @ `M=16`) | Balanced `MXU`/`VPU` (`0` `XLU` auts!) |

---

## 2. Gentry-Lee Matrix-FHE + Systolic Limb-GEMM Datapath

### 2.1 Multivariate-Trace Algebra & Packed `8`-GEMM Mapping (`n = 128` on v5e, `n = 256` on v6e)

Gentry-Lee (`2025/1935 §3–§4`) encodes $2\varphi(p)$ exact integer matrices $U^{(\ell, \pm)} \in M_n(\mathbb{Z}_t)$ ($t \equiv 1 \pmod{4np}$) into
$$R'_q = \mathbb{Z}_q[I, X, Y, W] / \langle I^2 + 1,\, X^n - I,\, Y^n - I,\, \Phi_p(W) \rangle,$$
encrypted as $n$ slices over the $Y$-independent RLWE ring $R_q = \mathbb{Z}_q[I, X, W]/\langle I^2+1, X^n - I, \Phi_p(W)\rangle \cong \mathbb{Z}_q[Z]/\langle \Phi_{4np}(Z)\rangle$ of security degree $N_{\text{RLWE}} = 2n\varphi(p)$ whenever $\gcd(4n, p) = 1$.

For each RNS prime $q_\ell \equiv 1 \pmod{4np}$, let $I_{q_\ell}^2 \equiv -1 \pmod{q_\ell}$ and let $\{\eta_{0, q_\ell}, \dots, \eta_{\varphi(p)-1, q_\ell}\}$ be the primitive $p$-th roots of unity in $\mathbb{Z}_{q_\ell}$. Under the split $(I, W)$-isomorphism
$$(a + b I) \mapsto (a + b I_{q_\ell},\; a - b I_{q_\ell}) \in \mathbb{Z}_{q_\ell}^2, \qquad W \mapsto (\eta_{m, q_\ell})_{m=0}^{\varphi(p)-1},$$
Gaussian conjugation $I \mapsto -I$ is a **zero-arithmetic swap of the two channels**, $W \mapsto W^{-1}$ is a **static permutation $m \mapsto m_{\text{inv}}$ of the $\varphi(p)$ slots**, and $X^{-(n-k)} \equiv -I X^k$ reverses rows $1 \dots n-1$ with a $\mp I_{q_\ell}$ sign scale. Consequently, all four `Tr_Z` components of $\text{ct}(U) \otimes \text{ct}(V) = (b_u \circledast b_v,\, b_u \circledast a_v,\, a_u \circledast b_v,\, a_u \circledast a_v) = (d_0, d_1, d_2, d_3)$ collapse into **one block matrix product per $(\text{channel} \in \{0,1\},\, m \in [0, \varphi(p)),\, \ell \in [0, L))$**:
$$\begin{bmatrix} D_0 & D_1 \\ D_2 & D_3 \end{bmatrix}_{2n \times 2n} = \begin{bmatrix} B_u \\ A_u \end{bmatrix}_{2n \times n} \cdot \begin{bmatrix} (B'_v)^T & (A'_v)^T \end{bmatrix}_{n \times 2n} \pmod{q_\ell}.$$
- **TPU v5e (`128x128` MXU, $n = 128$):** Each contraction has shape **`256 x 128 x 256`** (`2 x 1 x 2` exact `128x128` systolic tiles, **100% MXU fill**).
- **TPU v6e (`256x256` MXU, $n = 256$):** Each contraction has shape **`512 x 256 x 512`** (`2 x 1 x 2` exact `256x256` systolic tiles, **100% MXU fill**).
- *Note on decryption key order (verified in [`tpu_matrix_fhe_roofline.py`](../spikes/tpu_matrix_fhe_roofline.py#L1075-L1080)):* Under Theorem 3.12, $(d_0, d_1, d_2, d_3)$ pairs with $(1,\; s(-I, Y^{-1}, W^{-1}),\; s(I, X, W),\; s(I, X, W)s(-I, Y^{-1}, W^{-1}))$, so $d_2$ already lies under $s(I, X, W)$ while **`(d_1, d_3)` enter `Switch_big`**.

### 2.2 `Runtime x Runtime` Diagonal-Grouped Byte-Limb GEMMs & Overflow Proof

Because both $\text{ct}(U)$ and $\text{ct}(V)$ are runtime ciphertexts, `CROSS`'s offline `BAT` cannot fold modular shifts into the left matrix without incurring an online `VPU` preprocessing pass. Instead, decomposing $A = \sum_{i=0}^{K-1} A^{(i)} 2^{8i}$ and $B = \sum_{j=0}^{K-1} B^{(j)} 2^{8j}$ ($A^{(i)}, B^{(j)} \in [0, 255]$) executes $K^2$ dense `u8 x u8 -> i32` tile products with **zero Toeplitz zero-padding**, accumulating equal-radix diagonals directly inside `int32` `VReg` accumulators:
$$D^{(d)} = \sum_{\substack{0 \le i, j < K \\ i + j = d}} A^{(i)} B^{(j)} \in \mathbb{Z}^{2n \times 2n}, \qquad d \in \{0, \dots, 2K - 2\}.$$

> [!IMPORTANT]
> **Exact `int32` Accumulator Non-Overflow Bound (`n = 256`, Verified in Suite 2):**
> Even under adversarial all-`0xFF` inputs ($A^{(i)}_{r,u} = B^{(j)}_{u,c} = 255$), the central diagonal $d = K - 1$ sums $K$ tile products of inner dimension $n = 256$:
> - **Single `256x256` tile:** $256 \times 255^2 = \mathbf{16,646,400} < 2^{24}$ (**`128.9x` headroom** below `INT32_MAX = 2,147,483,647`).
> - **`K = 4` (31-bit prime diagonal $d = 3$):** $4 \times 16,646,400 = \mathbf{66,585,600} < 2^{26}$ (**`32.2x` headroom**; random-input max observed = `13,576,979`).
> - **`K = 8` (61-bit prime diagonal $d = 7$):** $8 \times 16,646,400 = \mathbf{133,171,200} < 2^{27}$ (**`16.1x` headroom**; random-input max observed = `30,626,287`).
> Grouping into $2K - 1$ diagonals inside `MXU`/`VReg` cuts `VPU` post-GEMM reduction inputs from $K^2$ (`16` or `64`) down to $2K - 1$ (`7` or `15`) matrices with **zero carry overflow**.

#### Three-Way Modular Arithmetic Comparison on TPU (`MXU` + `VPU`)

| Metric (Normalized per ~61 Bits of Ciphertext Modulus) | **Regime A: Two 31-bit Primes (`K=4`, $q_\ell = 17 r_\ell 2^{16}+1$)** | **Regime B: Single 61-bit Riesel (`K=8`, $p_{61} = 2^{61}-2^{54}+1$)** | **Regime C: `MORPH` Extended-RNS Lazy Red. (`DAC'26`)** |
| :--- | :---: | :---: | :---: |
| **`INT8` `MXU` Tile GEMMs / 61b** | **`2 x 16 = 32` (1.00x)** | `1 x 64 = 64` (`2.00x` worse) | `>= 5 x 16 + red = 80+` (`>2.5x` worse) |
| **`VPU` Reduction Ops / Coeff** | **`2 x 24 = 48` `u32` ops** ($q_{\text{lo}} = 1$ Mont.) | `88` `u32` ops (**`11–12` passes** @ `7 b/pass`!) | `~60` `u32` ops + `20x20` `u8` base-conv |
| **Memory Footprint / 61b** | `8 B` (`2 x u32`) | `8 B` (`1 x u64`) | `16–20 B` (`2x` extended $Q > M^2$) |
| **W-Axis $p=17$ Compatibility** | **Splits $\Phi_{17}$ (`q_0 = 1,086,259,201`)** | **FAILS ($\operatorname{ord}_{17}(p_{61}) = 16$, inert!)**; needs $p=127$ | Agnostic, but redundant for RNS FHE |
| **`TPU v6e` $4096^2$ `GMAC/s/W`** | **`9.325 GMAC/s/W` (Winner)** | `7.009 GMAC/s/W` (at $p = 127$) | `< 3.8 GMAC/s/W` |

**Two Non-Obvious Hazards Caught on $p_{61} = 2^{61} - 2^{54} + 1$:**
1. **The 7-Bit Solinas Shedding Trap:** Unlike Goldilocks ($2^{64} - 2^{32} + 1$, gap = 32 bits, 2 folds), $p_{61}$ has exponent gap $61 - 54 = \mathbf{7\text{ bits}}$. Folding a ~135-bit `K=8` diagonal sum via $2^{61} \equiv 2^{54} - 1 \pmod{p_{61}}$ requires **$\lceil (135 - 61)/7 \rceil = 11\text{–}12$ sequential `VPU` shift-subtract passes** (verified in Suite 2: `11` measured passes on random inputs, `12` worst-case), costing `~88` `u32` ops/coeff despite using zero multipliers.
2. **The $p = 17$ Cyclotomic Inertia Trap:** $p_{61} - 1 = 127 \cdot 2^{54}$, and $p_{61} \equiv 3 \pmod{17}$ (a primitive root mod 17, $\operatorname{ord}_{17}(3) = 16$). Thus $\Phi_{17}(W)$ remains **irreducible of degree 16 over $\mathbb{F}_{p_{61}}$**, turning diagonal $W$-slot products into $16 \times 16$ companion-matrix convolutions (`16x` `MXU` blowup) unless **$p = 127$** ($\varphi(127) = 126 \mid p_{61} - 1$) is selected (`N_RLWE = 64,512` at $n = 256$, `32,256` at $n = 128$).

### 2.3 W-Axis Design: `BAT` Eliminates Rader's FFT, While Power-of-Two $\Phi_{2^k}(W)$ Breaks RLWE

- **Why Power-of-Two $\Phi_{2^k}(W)$ Is Cryptographically Broken (Constructive Falsifier in Suite 1):**
  If $\Phi_p(W)$ is replaced by $\Phi_{2^k}(W) = W^{2^{k-1}} + 1$ ($k \ge 2$), then $\gcd(4n, 2^k) = 2^k \ne 1$. Because $X^{2n} = -1$ in $R_q = \mathbb{Z}_q[I, X]/\langle I^2+1, X^n - I\rangle$, the elements $\rho_r = X^{(2n/2^{k-1})(2r+1)} \in R_q$ ($r = 0, \dots, 2^{k-1}-1$) satisfy $\rho_r^{2^{k-1}} = -1$. Whenever $q$ is odd, CRT splits $R_q[W]/(W^{2^{k-1}} + 1) \cong \bigoplus_{r} R_q$ **publicly without the secret key**: evaluating $(b(X, W), a(X, W))$ at $W = \rho_r$ projects nominal degree-$2n \cdot 2^{k-1}$ RLWE onto **independent RLWE instances of tiny ring degree $2n \in \{256, 512\}$** (`< 15` bits security at $\log_2(q q_o) = 200$).
- **Two-Factor Odd Composite $p = 51 = 3 \times 17$ for TPU v5e ($n = 128$):**
  No odd prime satisfies $\varphi(p) = 32$ ($33 = 3 \times 11$). Choosing the Fermat semiprime **$p = 51 = 3 \times 17$** gives $\varphi(51) = 32$ and $\gcd(512, 51) = 1$, preserving full irreducible RLWE security over $\Phi_{26112}$ at **$N_{\text{RLWE}} = 2 \cdot 128 \cdot 32 = 8,192$**! The only algebraic change is $\mathbb{Z}_{51}^* \cong C_2 \times C_{16}$, replacing 1D cyclic inter-matrix rotation with a $2 \times 16$ 2D inter-matrix torus (`EncryptInt` + `Tr_Z` + `Switch_big` verified bit-exact on composite $p = 15 = 3 \times 5$ in Suite 1). If cyclic $\mathbb{Z}_p^*$ is needed on v5e, prime $p = 41$ ($\varphi(41) = 40$, $N_{\text{RLWE}} = 10,240$) aligns cleanly with `8`-row `VReg` tiling.
- **Zero Rader's FFT on TPU `MXU` for $p = 17$ ($\varphi(17) = 16$):**
  On CPUs, Gentry-Lee (`Table 3`) and Shokri-Tsoutsos (`2026/811`) needed Rader's prime-length FFT for $\Phi_{17}(W)$. On a TPU:
  1. `ct x ct` executes entirely in the $W$-evaluation domain (**`0` $W$-axis transforms** during matrix multiplication).
  2. Inside `Switch_big` (`ModUp`/`ModDown`), transforming $2 n^2 = 131,072$ fibres along $W$ is multiplication by the **preknown $16 \times 16$ Vandermonde matrix $V_W \pmod{q_\ell}$**, which `BAT` (`K = 4`) compiles offline into a **`64 x 64` `uint8` matrix** (stacking 4 limbs block-diagonally fills one `256 x 256` `MXU` tile at 100% utilization), taking **`1.07 INT8 GOPS` = `0.58 us`/limb** on TPU v6e with **zero Rader zero-padding and zero `XLU` permutations**.
  3. Similarly, the $X$ and $Y$ axes have length $n = 256$ ($n = 128$ on v5e), so 1-step `BAT` DFT matrices (`1024 x 1024` `uint8` on v6e, `512 x 512` `uint8` on v5e) execute `F_X @ M` and `M @ F_Y^T` directly on `MXU` with **zero Step-2 elementwise twiddle `VPU` passes and zero `XLU` transposes**.

---

## 3. Killing the `Switch_big` Key-Switching HBM Bottleneck

### 3.1 Exact KSK Byte Footprint vs On-Chip SRAM

In Gentry-Lee `§3.5`, relinearizing $(d_1, d_3)$ requires $\text{ksk}_1 = \text{ksk}_{s(-I, Y^{-1}, W^{-1}) \mapsto s}$ and $\text{ksk}_2 = \text{ksk}_{s(I, X, W)s(-I, Y^{-1}, W^{-1}) \mapsto s}$, totaling $4 d_g$ polynomials in $R'_{q q_o}$ ($\dim_{\mathbb{Z}} R' = 2 n^2 \varphi(p)$):
$$\text{Bytes}(\text{ksk}_1 + \text{ksk}_2) = 4 \, d_g \, (L + k) \, (2 n^2 \varphi(p)) \, w_{\text{bytes}}.$$

| Configuration | $N_{\text{RLWE}}$ | $\dim_{\mathbb{Z}} R'$ | Single `ct` | Total `ksk_1 + ksk_2` | Single `(limb, w)` KSK Tile | Fits `VMEM`? |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`GL-128` ($p=51, L=5, k=2, d_g=3$)** | `8,192` | `1,048,576` | `41.94 MB` | **`352.32 MB` (`336.0 MiB`)** | **`1.50 MiB`** | Whole: **No**; Tile: **Yes** (`16 MiB` v5e) |
| **`GL-256` ($p=17, L=5, k=2, d_g=3$)** | `8,192` | `2,097,152` | `83.89 MB` | **`704.64 MB` (`672.0 MiB`)** | **`6.00 MiB`** | Whole: **No**; Tile: **Yes** (`32 MiB` v6e) |
| **`GL-256` $p_{61}$ ($p=127, L=2, k=1, d_g=2$)** | `64,512` | `16,515,072` | `528.48 MB` | **`3,170.89 MB` (`3,024 MiB`)** | **`8.00 MiB`** | Whole: **No**; Tile: **Yes** (`32 MiB` v6e) |

### 3.2 Four Orthogonal Techniques That Eliminate KSK HBM Stalls

1. **`(limb, w_slot)` Lexicographic `VMEM` Tile Reuse Across Batch $B$:**
   Although `672 MiB` cannot sit in `32 MiB` `VMEM` at once, `KeyInnerProd` in the full 3D-NTT domain is pointwise across $(\text{limb}, w)$. Scheduling a JAX Pallas `emit_pipeline` grid with `(limb, w_slot)` as leading axes holds one `6.00 MiB` KSK slice stationary in `32 MiB` `VMEM` across `eff_b = 11` ciphertexts (`B = 32` when sub-tiled `128x256` along $X$, `3.00 MiB` KSK tile), cutting HBM KSK reads per ciphertext from `704.6 MB` to **`22.0 MB`**!
2. **Fused Single-`ModDown` Across $(\text{ksk}_1, \text{ksk}_2)$ (`-50%` `ModDown` Cost):**
   Accumulating $d_1 \odot \text{ksk}_1 + d_3 \odot \text{ksk}_2 \in (R'_{q q_o})^2$ *before* calling `ModDown` (verified exact in Suite 1 `fused_double_switch_big`) halves `ModDown` 3D-iNTTs, `BAT-BConv`s, and 3D-NTTs at the cost of `< 1` bit of additive rounding noise.
3. **Block-Matmul `Sum-Before-Switch_big` Hoisting ($M = 16$ for $4096 \times 4096$):**
   For matrices $D \times D$ partitioned into $M \times M$ blocks of $n \times n$ ($M = 16$ for $4096 \times 4096$ on TPU v6e), all $M$ inner block products $(d_0^{(m)}, d_1^{(m)}, d_2^{(m)}, d_3^{(m)})$ share the identical 4-component secret key! Summing in $(R'_q)^4$ before `Switch_big` amortizes `Switch_big` compute and KSK HBM traffic by **$16\times$** (`32x` on TPU v5e at $n = 128$), dropping total HBM traffic to **`55.99 MB` per block (`34.2 us` HBM span vs `299.5 us` compute)**.
4. **Depth-Adaptive `HKS` vs `KLSS` Crossover (`Table 2`, Derived in Suite 4A):**
   Because `KLSS` (`Xu et al. 2026`, `2609.09423`) uses 61-bit special limbs ($K = 8 \implies 4\times$ `MXU` ops per 3D-NTT limb vs $K = 4$), `HKS` wins at shallow levels ($L \le 10$), whereas `KLSS` wins at medium/deep levels ($L \ge 16$) by slashing 3D-NTT counts and KSK bytes:

| Circuit Depth Regime ($n=256, p=17$) | `HKS` KSK | `HKS` 3D-NTTs (`MXU GOPS`) | `KLSS` KSK | `KLSS` 3D-NTTs (`MXU GOPS`) | TPU Winner |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Shallow ($L=5$, GL Table 1)** | **`704.6 MB`** | `56` (**`1,984.3 GOPS`**) | `805.3 MB` | `42` (`3,614.2 GOPS`) | **`HKS`** (`1.82x` less MXU) |
| **Medium ($L=18$, Deep CNN/LLM)** | `2,415.9 MB` | `192` (`6,803.2 GOPS`) | **`1,610.6 MB`** | **`100` (`6,519.8 GOPS`)** | **`KLSS`** (`1.50x` smaller KSK) |
| **Deep ($L=38$, Bootstrappable)** | `5,335.2 MB` | `424` (`15,023.8 GOPS`) | **`2,415.9 MB`** | **`190` (`10,559.2 GOPS`)** | **`KLSS`** (`2.21x` smaller KSK) |

---

## 4. Cross-Hardware `Big-T` & Roofline Analysis (`5` Accelerators)

Deterministic outputs of [`tpu_matrix_fhe_roofline.py`](../spikes/tpu_matrix_fhe_roofline.py) (`Suite 4B`; dense `INT8` rates only — structured `2:4` sparsity on H100/B200 is inapplicable to uniform RLWE ciphertexts; plaintext bits = `16-bit` exact $\mathbb{Z}_t$ entries across `32` batched $256 \times 256$ matrices per ciphertext block):

### 4.1 Unbatched Single-Block (`GL-256`, $p=17, L=5, K=4, B=1, M=1$)

| Accelerator | TDP (W) | `INT8` Ops | `VPU`/SIMT Ops | HBM Traffic | `T_MXU` (us) | `T_VPU` (us) | `T_HBM` (us) | Total `Big-T` (us) | Bottleneck | HBM BW Used | Plaintext Gbps | Enc. `GMAC/s/W` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **TPU v5e (1 chip)** | `95` | `2,333 G` | `13.60 G` | `956.3 MB` | `5,934.0` | `4,429.3` | `1,167.2` | `6,495.0` | `MXU` | `147.2 GB/s` | `5.166` | `0.870` |
| **TPU v6e (1 chip)** | `175` | `2,333 G` | `13.60 G` | `956.3 MB` | `1,270.8` | `1,896.5` | `583.6` | **`2,082.5`** | **`VPU`** | `459.2 GB/s` | `16.112` | **`1.473`** |
| **NVIDIA H100 SXM** | `700` | `2,333 G` | `13.60 G` | `956.3 MB` | `1,179.0` | `405.9` | `285.5` | `1,249.7` | `MXU` | `765.2 GB/s` | `26.851` | `0.614` |
| **NVIDIA B200 SXM** | `1000` | `2,333 G` | `13.60 G` | `956.3 MB` | `518.5` | `181.3` | `119.5` | **`549.3`** | `MXU` | `1,741.0 GB/s` | **`61.088`** | `0.977` |
| **AMD RX 6750 XT** | `250` | `2,333 G` | `13.60 G` | `956.3 MB` | `43,857.9` | `1,022.4` | `2,213.7` | `44,187.1` | `MXU` (`dot4`) | `21.6 GB/s` | `0.759` | `0.049` |

*(Note: Even at $B = 1, M = 1$, a single 175 W TPU v6e chip completes 32 integer / 16 complex $256 \times 256$ encrypted matrix multiplications in **`2.08 ms`** — **`3,475x` faster** than Gentry-Lee's `7.24 s` FLINT benchmark on i9-11900K!)*

### 4.2 Block-Hoisted $4096 \times 4096$ Matmul (`GL-256`, $p=17, L=5, K=4, B=32, M=16$, Per $256^2$ Block)

| Accelerator | `INT8` Ops | `VPU`/SIMT Ops | `XLU` MB | HBM MB | `T_MXU` (us) | `T_VPU` (us) | `T_HBM` (us) | Total `Big-T` (us) | Bottleneck | HBM BW Used | Plaintext Out Gbps | Enc. `GMAC/s/W` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **TPU v5e (1 chip)** | `467.95 G` | `2.147 G` | `41.9` | `91.23` | `1,190.1` | `699.5` | `111.3` | `1,272.6` | `MXU` | `71.7 GB/s` | `1.648` (`4.46` @ `GL-128`) | `4.441` (`4.464` @ `GL-128`) |
| **TPU v6e (1 chip)** | `467.95 G` | `2.147 G` | `41.9` | `55.99` | `254.9` | `299.5` | `34.2` | **`329.0`** | **`VPU` (ridge!)** | `170.2 GB/s` | `6.374` | **`9.325` (`1.00x` Winner)** |
| **NVIDIA H100 SXM** | `467.95 G` | `2.147 G` | `41.9` | `52.08` | `236.5` | `64.1` | `15.5` | `245.9` | `MXU` | `211.7 GB/s` | `8.527` | `3.118` (`0.33x` v6e) |
| **NVIDIA B200 SXM** | `467.95 G` | `2.147 G` | `41.9` | `48.95` | `104.0` | `28.6` | `6.1` | **`108.2`** | `MXU` | `452.5 GB/s` | **`19.389`** | `4.964` (`0.53x` v6e) |
| **AMD RX 6750 XT** | `467.95 G` | `2.147 G` | `41.9` | `49.63` | `8,796.1` | `161.5` | `114.9` | `8,829.3` | `MXU` (`dot4`) | `5.6 GB/s` | `0.238` | `0.243` (`0.026x` v6e) |

*Note on output vs MAC rate under block hoisting $M = 16$:* Each $4096 \times 4096$ batch (`32` integer matrices) comprises $16^3 = 4,096$ block products (`4,096 * 329.0 us = 1.348 s` on 1 TPU v6e chip = **`42.1 ms` per encrypted $4096 \times 4096$ matrix multiply**, sustaining **`1,631.9 encrypted plaintext-equivalent GMAC/s`** on one 175 W chip!).

---

## 5. Fused On-Chip `vFHE` (`Gentry-Lee` + `EinSumcheck` + `BAT`-Ajtai on One TPU)

### 5.1 Zero-Spill Witness Extraction Inside `VRegs`

During Gentry-Lee `ct(U) x ct(V)` (`§2.2`), the `VPU` carry-ripples the `int32` diagonal accumulators $D^{(0)}, \dots, D^{(2K-2)}$ and reduces modulo $q_\ell$, simultaneously holding the exact integer quotient $Q_{\text{quot}}$ and remainder $R_{\text{rem}}$ satisfying the ring-free integer matrix relation
$$A \cdot B = Q_{\text{quot}} \cdot q_\ell + R_{\text{rem}} \quad \text{in } \mathbb{Z}^{2n \times 2n}$$
inside `VRegs`/`VMEM` (`23.3 TB/s` read, `16.1 TB/s` write on TPU v6e — `14x` higher than HBM).

```mermaid
flowchart LR
    A["ct(U), ct(V) in VMEM\n(u8 Byte-Decomposed)"] --> MXU["TPU MXU (256x256)\nu8 x u8 -> i32 Diagonals D^(0..6)"]
    MXU --> VPU["TPU VPU Carry + MontRed\nIn-Reg Witness (Q_quot, R_rem)"]
    VPU --> FHE["Hoisted Sum-Before-Switch_big\nOutput ct_out in VMEM"]
    VPU --> SC["BAT Outer-Bind (r_x, r_y)\n+ TensorZKP Inner Sumcheck"]
    VPU --> AJ["MXU BAT-Ajtai Commitment\nA_MSIS @ R_bytes + Shout Norm Check"]
```

1. **`BAT`-Accelerated `Gruen` Mode-2 `EinSumcheck` (`Verified in Suite 3`):**
   Binding the outer row/column multilinear evaluation weights $\mathbf{w}_x = \text{eq}(\mathbf{r}_x, \cdot)$ and $\mathbf{w}_y = \text{eq}(\mathbf{r}_y, \cdot)$ over $\mathbb{F}_{p_{\text{BB}}^4}$ has a **publicly known challenge vector** once squeezed from Fiat-Shamir. Thus `BAT` compiles $\mathbf{w}_x, \mathbf{w}_y$ on the fly into `4 x (2n * 4)` `uint8` tables and contracts $\mathbf{w}_x^T A$ and $B \mathbf{w}_y$ on the **`MXU`** (`< 1.6%` of the FHE `MXU` budget!), leaving only $\log_2 n = 8$ short inner sumcheck rounds in `VMEM` (1-bit tamper of either $Q_{\text{quot}}$ or $R_{\text{rem}}$ deterministically rejected in Suite 3).
2. **Confronting the `VPU` Hash Wall — Why `BAT`-Ajtai MSIS Beats Poseidon2 on TPU (`Suite 4C`):**
   Even when intermediate $(Q_{\text{quot}}, R_{\text{rem}})$ are folded away in `VMEM` without touching HBM, committing the hoisted boundary ciphertext via Poseidon2-16 Merkle forces `~141` degree-7 S-boxes ($x^7 \bmod p_{\text{BB}}$) per 8 felts onto the **scalar/vector `VPU` (`~950–1,200` `u32` ops/felt)**, because nonlinear S-boxes cannot map to the `INT8` `MXU`.
   By contrast, an **additively homomorphic Ring/Matrix Ajtai (`MSIS`) commitment** $C_{\text{Ajtai}} = A_{\text{MSIS}} \cdot W_{\text{bytes}} \bmod q_{\text{sis}}$ multiplies a **preknown public matrix $A_{\text{MSIS}}$** against the **already byte-decomposed `uint8` limbs sitting in `VRegs`**, executing **100% on the `1,836 TOPS` `MXU` via `BAT`** while folding linearly across `HoistedB61` / `Sum-Before-Switch_big` block sums for free!

| On-Chip `vFHE` Mode on TPU v6e ($4096^2$ Hoisted, $B=32, M=16$) | Extra HBM / Block | Prover Time / Block | Total FHE + Proof | End-to-End Overhead |
| :--- | :---: | :---: | :---: | :---: |
| **0. Unverified Gentry-Lee FHE Baseline** | `0.0 MB` | `0.0 us` | `329.0 us` | `1.00x` |
| **1. Unfused HBM Witness Spill + `VPU` Poseidon2 Merkle** | `671.1 MB` | `14,507.5 us` | `14,836.5 us` | `45.10x` (`VPU` hash-bound) |
| **2. Fused `VMEM` `EinSumcheck` + Hoisted `VPU` Poseidon2** | **`0.0 MB`** | `548.1 us` | `877.1 us` | **`2.67x`** (`16.9x` vs Unfused) |
| **3. Fused `VMEM` `EinSumcheck` + `MXU` `BAT`-Ajtai (100% Proved)** | **`0.0 MB`** | **`289.6 us`** | **`618.6 us`** | **`1.88x`** (`24.0x` vs Unfused) |
| **4. Fused `VMEM` + `BAT`-Ajtai Boundary + `2%` Audit Sampling** | **`0.0 MB`** | **`9.3 us`** | **`338.3 us`** | **`1.03x` (`+2.8%`)** |

---

## 6. Honest Failure Modes, Caveats, and Open Seams

1. **TPU `VPU` Bottleneck Cliff on Trillium (`256:1` `MXU:VPU` Ratio):**
   On TPU v6e, `MXU` throughput jumped `4.67x` over v5e while `VPU` grew only `2.33x`. Consequently, `GL-256` at $M = 16$ is already **`VPU`-bound (`299.5 us` `VPU` vs `254.9 us` `MXU`)**, and at $M = 1$ (`2,082.5 us`) `KeyInnerProd` on `VPU` dominates (`1,896.5 us` vs `1,270.8 us` `MXU`). Any XLA lowering inefficiency that spills `u32` Montgomery carries or `uint8` byte-extractions to `VMEM` (which cost `13% + 7% + 4% = 24%` overhead in `CROSS Fig. 12`) will widen the `VPU` span unless hand-scheduled in JAX Pallas with fused `VReg` bit-shifts.
2. **Transposed Right-Operand Convention ($U V^T$ vs $U V$) in Chained Matmuls:**
   Gentry-Lee's `u (*) v` natively computes $n^{-1} U^{(\ell, +)} (V^{(\ell, -)})^T$ (`Theorem 4.1`). For plaintext-encrypted or fresh client-encrypted weights ($W$ pre-encoded as $(W^T)^{(\ell, \mp)}$), this costs **zero** homomorphic operations. However, multiplying two *dynamically computed* encrypted activations $C = A \cdot B$ (`e.g.`, $Q K^T$ in attention is ALREADY transposed and free, whereas $(Q K^T) V$ needs $V^T$!) requires one homomorphic transpose + slot-swap (`1 Switch_big` + `1 Switch_small`) on $V$ before `(*)`, adding `~0.5x` of an unhoisted `M=1` `Switch_big` per right-hand activation matrix.
3. **Ajtai Norm-Slack Soundness Gate (`s = 0` Byte-Bound Requirement):**
   In Mode 3 (`BAT`-Ajtai MSIS commitment), feeding `uint8` limbs to $A_{\text{MSIS}}$ binds the ring element $r = \sum_{k=0}^3 r_k 2^{8k} \bmod q_\ell$ **only if** both **(a)** $r_k \in [0, 255]$ is enforced (via a batched 256-entry `Shout`/lookup check, priced inside Mode 3's `VPU` budget) and **(b)** canonical wraparound $\sum_{k=0}^3 r_k 2^{8k} < q_\ell$ is checked so a malicious prover cannot commit two byte representations of the same residue mod $q_\ell$.
4. **Rectangular / Skinny Decode Matrices ($1 \times D \cdot D \times D$):**
   Gentry-Lee's systolic win relies on dense $n \times n$ blocks ($n \in \{128, 256\}$). Single-user autoregressive LLM decode ($B_{\text{tokens}} = 1$) leaves `255/256` rows of an activation matrix empty unless **cross-request batching ($B_{\text{users}} \ge 128\text{–}256$)** or speculative multi-token tree verification packs full $n \times n$ tiles.

---

## 7. Primary References

- **CROSS (`HPCA 2026`):** J. Tong et al., *"Leveraging ASIC AI Chips for Homomorphic Encryption,"* IEEE HPCA 2026 (`ePrint 2026/160`).
- **MORPH (`DAC 2026`):** J. Tong et al., *"MORPH: Enabling AI ASICs for Zero Knowledge Proof,"* ACM/IEEE DAC 2026 (`arXiv:2604.17808`).
- **Gentry-Lee (`2025`):** C. Gentry and Y. Lee, *"Fully Homomorphic Encryption for Matrix Arithmetic,"* IACR `ePrint 2025/1935`, Oct 2025.
- **Low-Depth GL Bootstrapping (`2026`):** R. Shokri and N. G. Tsoutsos, *"Low-Depth Bootstrapping for Matrix-Native FHE,"* IACR `ePrint 2026/811`.
- **Matrix-Ring BGV/BFV/CKKS (`2025`):** B. Mali, *"Generalized BGV, BFV, and CKKS for Homomorphic Encryption over Matrix Rings,"* IACR `ePrint 2025/972`.
- **Sub-Cubic SDNB Matmul (`2026`):** E. Izbudak, K. Kaytanci, F. Ozbudak, and E. Savas, *"Sub-Cubic Homomorphic Matrix Multiplication via Self-Dual Normal Bases,"* IACR `ePrint 2026/1592`.
- **Adaptive HKS/KLSS (`2026`):** Z. Xu, J. Adivarahan, R. Kannan, and V. K. Prasanna, *"FPGA Acceleration of Fully Homomorphic Encryption with Adaptive Key Switching,"* `arXiv:2609.09423`.
- **TensorZKP (`2026`):** *"TensorZKP,"* IACR `ePrint 2026/1250` (`INT8` limb-GEMM sumcheck + `BAT` linear folds).
