# Gentry–Lee / C127 Matrix FHE on int8 Matrix Units

**Target.** The whole server side of the C127 `ct x ct` scheme runs at matrix-unit rate: every
contraction an int8 matrix-unit GEMM, every transform and key inner product kept on the device,
bit-identical to the CPU, measured on our own device against our own CPU and against our own earlier
versions. The device we have is an RX 6750 XT (packed `u8` dot products, `v_dot4_u32_u8`). TPU-class
`int8` systolic arrays are the design point the cost model below prices; nothing on a TPU has been run.

Tags: `[Measured]` = a number in a file under `validation/results/`, named at the point of use;
`[Modeled]` = output of the cost model [`../spikes/tpu_matrix_fhe_roofline.py`](../spikes/tpu_matrix_fhe_roofline.py)
(`python3 spikes/tpu_matrix_fhe_roofline.py`) or of [`../spikes/ozaki_subring_matrix_boot_spike.py`](../spikes/ozaki_subring_matrix_boot_spike.py);
`[External]` = a figure quoted from a cited paper, as design context.

The algebra of the ring (Gaussian-period subring `C_127^(7)`, normal basis, `gamma_W = 239`, Ozaki-II
coprime-byte CRT, subring bootstrapping) is in
[`crosspollinated-ozaki-subring-matrix-fhe.md`](./crosspollinated-ozaki-subring-matrix-fhe.md). This note
is the datapath.

---

## 0. Where it stands

### 0.1 Built and measured

- **The scheme.** `crates/dark-pouw/src/c127_ctct_lora.rs`: Gentry–Lee style `ct x ct` over
  `R = Z[X, W] / (X^n + 1, O_W)`, `O_W = C_127^(7)`, `n = 512`, `N = 9,216`, three 54-bit RNS primes
  `= 1 mod 127 * 2048`, hybrid key switching (`HybridR2` and `GaloisBsgs`), a Galois trace over `W`, and an
  encrypted rank-32 LoRA `X A B` end to end. In the evaluation domain the four `Tr_Z` traces of a `ct x ct`
  product are one `(2n x K) * (K x 2n)` modular GEMM per `(prime, W-slot)` — the matrix-unit shape of §2.
  Note: [`c127-ctct-private-lora.md`](./c127-ctct-private-lora.md).
- **The device datapath.** `crates/dark-pouw/src/c127_gpu.rs` runs that server pass as Vulkan kernels
  (`crates/dark-pouw/shaders/fhe/`), one submission, operands and keys on the device, output ciphertext
  bit-identical to the CPU's. The stage-tensor GEMM `gemm_i8.comp` is the runtime x runtime
  diagonal-grouped byte-limb product of §2.2 at `K = 7` bytes per 54-bit residue: 13 diagonal accumulators,
  49 packed-byte dot products per output per 4 contraction steps. Note: [`gpu-fhe-rx6750xt.md`](./gpu-fhe-rx6750xt.md).

`[Measured]` `validation/results/gpu_fhe_rx6750xt.json`, `n = 512`, `K = 5120` (`K_1 = 285`), `r = 32`,
i9-12900 host (22 threads), AMDVLK:

| Server pass (`lora_forward`) | Run in the JSON | CPU ms (i9) | Device ms |
| :--- | :--- | ---: | ---: |
| First port, one submission per kernel, loaded host | `loaded_amdvlk_lora_k1_285_rank_32` | 3,338.9 | 115.2 |
| `HybridR2`, one submission, int8 GEMM | `idle_amdvlk_hybrid_lora_k1_285_rank_32_at_210c5f2` | 2,020.6 | **84.5** |
| `HybridR2`, one submission, native-word GEMM | same run | 2,020.6 | 87.0 |
| `GaloisBsgs`, one submission, int8 GEMM | `idle_amdvlk_galois_lora_k1_285_rank_32_at_210c5f2` | 2,884.3 | **112.3** |

The int8 GEMM against the native-word GEMM on the full tensor at `K_1 = 285`, GPU timestamps: 38.8 ms
against 48.2 ms (minima). From those minima, about `1.4e13` int8 MAC/s, about half of the card's
packed-dot peak (derivation in [`gpu-fhe-rx6750xt.md`](gpu-fhe-rx6750xt.md)).

Earlier CPU versions of the same pass, same shape, on a 32-vCPU EPYC-Milan: 5,219 / 5,309 ms per plaintext
prime at `b24e791`, 3,584 / 3,504 ms at `f45b94a` (`[Measured]` `validation/results/c127_ctct_lora.json`),
3,045 / 3,082 ms at `79c528c` (`[Measured]` `validation/results/c127_shape_sweep_epyc.json`), and 3,085 ms for
the whole pass in the per-phase run (`cpu_baseline_epyc_milan_32_vcpu` in `gpu_fhe_rx6750xt.json`).

### 0.2 What is between this and the target

From the kernel breakdown in [`gpu-fhe-rx6750xt.md`](./gpu-fhe-rx6750xt.md):

1. **NTT.** Bound by the 64-bit integer multiply (RDNA2 has none; four `umulExtended` per 128-bit product),
   not by memory. Target: the `X` and `Z` transforms as dense DFT-matrix GEMMs on the int8 path (the
   1-step `BAT` form of §2.3, item 3), so the transform runs on the same unit as the tensor.
2. **Key inner product.** Bandwidth-bound at 79% of 432 GB/s. Target: fewer bytes per key word (smaller
   primes, or fusing the inner product into the pass that produces the digits).
3. **Byte products per modular product.** 49 at 54-bit residues in the current kernel. Two constructions cut
   it, both `[Modeled]` arithmetic, not measured:
   - 31-bit primes: `4 x 4 = 16` byte products (§2.2, Regime A). Needs a different parameter set.
   - Ozaki-II coprime-byte CRT on the current 54-bit primes: at `K_1 = 285` the integer dot product is
     bounded by `K_1 q^2 / 2 ~ 2^115.2`, and the first 15 moduli of the `m_17` list
     `(256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193)` give `M_15 ~ 2^117.6`: 15
     channel GEMMs of one byte product each, plus a forward and a backward CRT conversion. The Lean
     certificate `ozaki_crt8_and_crt17_injective` (`lean/Hfhss/CarryRoundingAndFolding.lean`) covers the 8-
     and 17-channel lists for `p61`; this 15-channel list at `K_1 = 285` needs its own.
4. **Encryption, key generation and decryption** stay on the CPU.

---

## 1. Why 1D slot-encoded RLWE matmul fits matrix units badly

`[External]` throughout this section: figures are from the cited papers, used as design context for why
the datapath is built on Gentry–Lee's matrix-native encoding.

### 1.1 Architectural ratios and granularity on TPUs

All on-chip compute and data movement on TPU v4/v5e/v6e operates on `(8, 128)` 32-bit vector registers
(`VReg`, `4 KiB` per register) across four units (`CROSS §II-B`, `MORPH §2.1`):

| Hardware Unit | Native Operation | TPU v5e (1 chip / 1 TC) | TPU v6e Trillium (1 chip / 1 TC) | Asymmetry |
| :--- | :--- | :--- | :--- | :--- |
| **`MXU`** (Systolic Array) | `u8 x u8 -> i32` / `bf16` | `128x128` (`393.2 INT8 TOPS`) | `256x256` (`1,836.0 INT8 TOPS`) | Requires dense `>= 128` / `>= 256` contractions |
| **`VPU`** (SIMD Vector ALU) | `u32` add/shift/mul16 | `3.07 INT32 TOPS` (`128:1` vs MXU) | `7.17 INT32 TOPS` (`256:1` vs MXU) | `~18–24` `u32` ops per 31-bit Montgomery mul |
| **`XLU`** (Cross-Axis Permute) | `(8, 128)` transpose/shuffle | `~6.14 TB/s` tile, `1 elem/cyc` scalar | `~14.3 TB/s` tile, `1 elem/cyc` scalar | Non-tile-aligned gather wastes up to `1024x` |
| **`VMEM` -> `HBM`** | `4 KiB`-aligned DMA | `16 MiB` VMEM, `819.3 GB/s` HBM2e | `32 MiB` VMEM, `1,638.5 GB/s` HBM3 | `CMEM` (`128 MiB` on v4) removed on v5e/v6e |

The same asymmetry holds on our card in a different form: the packed `u8` dot product is the fast path, the
64-bit multiply is emulated.

### 1.2 Three structural costs of 1D slot/coefficient matrix FHE

In univariate RLWE over $R_Q = \mathbb{Z}_Q[X]/(X^N + 1)$ (`N = 2^15..2^16`):

1. **Galois automorphisms on runtime data (`JKLS18`, `HS18`, `AR24`, `MYJK24`).**
   Multiplying encrypted $256 \times 256$ matrices via `JKLS18` needs $65,536$ slots ($N = 2^{17}$, or $8$
   block products of $128 \times 128$ across $4$ ciphertexts at $N = 2^{15}$), about `1,024` `HE-Mult`s and
   `1,536` `Rotate`s. Each `Rotate` applies $\psi_d(i) = i \cdot 5^d \bmod N$, scattering adjacent indices
   across both axes of a `VReg`. CROSS's `MAT` folds static permutations into matrices offline; it cannot
   fold $\psi_d$ on a runtime ciphertext (`CROSS §V-C.d, §V-E`), and CROSS reports `21%` of `Rotate`
   (`35.6%` of bootstrapping) in `XLU`/VMEM gather-scatter. Gentry–Lee's encoding has no slot rotations in
   `ct x ct`, which is why we build on it.
2. **Evaluation-key streaming and a narrow `KeyInnerProd`.**
   In CROSS Set D ($N = 65,536, L = 51, k = 17, d_{\text{num}} = 3$) one rotation key is
   $2 \times 3 \times 68 \times 65,536 \times 4\text{ B} = 107.0\text{ MB}$. At $L = 5, k = 2, N = 32,768$,
   `160` BSGS rotation keys total `880 MB`. `KeyInnerProd` contracts only $d_{\text{num}} \cdot K = 12$
   byte limbs per coefficient, so CROSS keeps it on the `VPU` (`Appendix §I`, `51%` of `HE-Mult`). In our
   datapath the key inner product is likewise not a matrix-unit operation; on our card it is
   bandwidth-bound (§0.2, item 2).
3. **Other matrix encodings, as design context.**
   - Coefficient-encoded matmul (`Bae et al. CRYPTO'24`, `Park EUROCRYPT'25`) ties the matrix dimension to
     $N \ge 4096$ and needs $O(\sqrt{N})$-rotation `SlotToCoeff`/`CoeffToSlot` before nonlinearities
     (`Gentry-Lee §1.1`).
   - Module-LWE matrix-ring FHE (`Mali 2025/972`) has a quadratic term $C_1 S D_1 S$ whose relinearization
     superoperator needs $O(d^4)$ (column-compressed $O(d^3)$) key material.
   - Self-dual normal bases (`Izbudak et al. 2026/1592`) bound single-ciphertext capacity by
     $\tilde{O}(N_{\text{RLWE}}^{1/\log_2 7}) \le 32$.

`[Modeled]` the same `256 x 256`, `L = 5` product under each encoding, priced by the cost model on TPU v6e
peak rates:

| Paradigm ($256 \times 256$ Encrypted Matmul, $L = 5$, $\lambda \ge 128$) | Matrices / Op | Automorphisms | KSK Footprint | Amortized / $256^2$ | Dominant cost |
| :--- | :---: | :---: | :---: | :---: | :--- |
| 1D Slot RLWE (`JKLS18`-style) | `1` | `1,536` | `0.88 GB` | `~233,100 us` | `XLU` gather + `VPU` `evk` + HBM KSK |
| Module-LWE Matrix-Ring (`2025/972`, col-opt) | `32` | `0` | `90.20 GB` | `~1,720 us` (HBM floor) | $O(d^3\text{–}d^4)$ superoperator KSK |
| Block-Strassen `SDNB` (`2026/1592`) | `1` | `320` | `0.14 GB` | `~39,800 us` | $343$ `Mult`s + $320$ trace auts |
| Gentry-Lee + Limb-GEMM + `BAT`-3D (`M=1`, `B=32`) | `32` | `0` | `0.705 GB` | `64.0 us` (`10.3 us` @ `M=16`) | Balanced `MXU`/`VPU` |

---

## 2. Gentry-Lee Matrix-FHE + Systolic Limb-GEMM Datapath

### 2.1 Multivariate-trace algebra and the packed GEMM shape

Gentry-Lee (`2025/1935 §3–§4`) encodes $2\varphi(p)$ exact integer matrices $U^{(\ell, \pm)} \in M_n(\mathbb{Z}_t)$ ($t \equiv 1 \pmod{4np}$) into
$$R'_q = \mathbb{Z}_q[I, X, Y, W] / \langle I^2 + 1,\, X^n - I,\, Y^n - I,\, \Phi_p(W) \rangle,$$
encrypted as $n$ slices over the $Y$-independent RLWE ring $R_q = \mathbb{Z}_q[I, X, W]/\langle I^2+1, X^n - I, \Phi_p(W)\rangle \cong \mathbb{Z}_q[Z]/\langle \Phi_{4np}(Z)\rangle$ of security degree $N_{\text{RLWE}} = 2n\varphi(p)$ whenever $\gcd(4n, p) = 1$.

For each RNS prime $q_\ell \equiv 1 \pmod{4np}$, let $I_{q_\ell}^2 \equiv -1 \pmod{q_\ell}$ and let $\{\eta_{0, q_\ell}, \dots, \eta_{\varphi(p)-1, q_\ell}\}$ be the primitive $p$-th roots of unity in $\mathbb{Z}_{q_\ell}$. Under the split $(I, W)$-isomorphism
$$(a + b I) \mapsto (a + b I_{q_\ell},\; a - b I_{q_\ell}) \in \mathbb{Z}_{q_\ell}^2, \qquad W \mapsto (\eta_{m, q_\ell})_{m=0}^{\varphi(p)-1},$$
Gaussian conjugation $I \mapsto -I$ is a **zero-arithmetic swap of the two channels**, $W \mapsto W^{-1}$ is a **static permutation $m \mapsto m_{\text{inv}}$ of the $\varphi(p)$ slots**, and $X^{-(n-k)} \equiv -I X^k$ reverses rows $1 \dots n-1$ with a $\mp I_{q_\ell}$ sign scale. Consequently, all four `Tr_Z` components of $\text{ct}(U) \otimes \text{ct}(V) = (b_u \circledast b_v,\, b_u \circledast a_v,\, a_u \circledast b_v,\, a_u \circledast a_v) = (d_0, d_1, d_2, d_3)$ collapse into **one block matrix product per $(\text{channel} \in \{0,1\},\, m \in [0, \varphi(p)),\, \ell \in [0, L))$**:
$$\begin{bmatrix} D_0 & D_1 \\ D_2 & D_3 \end{bmatrix}_{2n \times 2n} = \begin{bmatrix} B_u \\ A_u \end{bmatrix}_{2n \times n} \cdot \begin{bmatrix} (B'_v)^T & (A'_v)^T \end{bmatrix}_{n \times 2n} \pmod{q_\ell}.$$
- **`128x128` array, $n = 128$:** each contraction is **`256 x 128 x 256`** (`2 x 1 x 2` exact tiles).
- **`256x256` array, $n = 256$:** each contraction is **`512 x 256 x 512`** (`2 x 1 x 2` exact tiles).
- **Implemented form.** `c127_ctct_lora.rs` uses the negacyclic `X^n + 1` with the secret in the row
  (`s_X`) or column (`s_Z`) variable, so its four traces are the `(2n x K) * (K x 2n)` GEMM per
  `(prime, W-slot)` with contraction length `K` (the operand's index), not `n`. At `n = 512`,
  `N = 18 n = 9,216`.
- *Decryption key order (checked in [`tpu_matrix_fhe_roofline.py`](../spikes/tpu_matrix_fhe_roofline.py#L1075-L1080)):* Under Theorem 3.12, $(d_0, d_1, d_2, d_3)$ pairs with $(1,\; s(-I, Y^{-1}, W^{-1}),\; s(I, X, W),\; s(I, X, W)s(-I, Y^{-1}, W^{-1}))$, so $d_2$ already lies under $s(I, X, W)$ while **`(d_1, d_3)` enter `Switch_big`**.

### 2.2 Runtime x runtime diagonal-grouped byte-limb GEMMs and the overflow bound

Both $\text{ct}(U)$ and $\text{ct}(V)$ are runtime ciphertexts. CROSS's `BAT` folds modular shifts into a
preknown operand offline; with two runtime operands that would cost an online `VPU` pass per product, so we
decompose both: $A = \sum_{i=0}^{K-1} A^{(i)} 2^{8i}$ and $B = \sum_{j=0}^{K-1} B^{(j)} 2^{8j}$
($A^{(i)}, B^{(j)} \in [0, 255]$), run $K^2$ dense `u8 x u8 -> i32` tile products with no Toeplitz
zero-padding, and accumulate equal-radix diagonals in `int32`:
$$D^{(d)} = \sum_{\substack{0 \le i, j < K \\ i + j = d}} A^{(i)} B^{(j)} \in \mathbb{Z}^{2n \times 2n}, \qquad d \in \{0, \dots, 2K - 2\}.$$

This is what `gemm_i8.comp` does on our card at `K = 7` (54-bit residues): `2K - 1 = 13` diagonal `u32`
accumulators per output, `K^2 = 49` dot products per output per 4 contraction steps, staged per chunk of
contraction steps. `[Measured]` 38.8 ms against 48.2 ms for the native-word kernel
(`validation/results/gpu_fhe_rx6750xt.json`, run `idle_amdvlk_tensor_gemm_ab_k1_285`).

> [!IMPORTANT]
> **`int32` accumulator non-overflow bound (`n = 256`, Suite 2 of the cost model):**
> Under all-`0xFF` inputs the central diagonal $d = K - 1$ sums $K$ tile products of inner dimension $n = 256$:
> - **Single `256x256` tile:** $256 \times 255^2 = \mathbf{16,646,400} < 2^{24}$ (`128.9x` below `INT32_MAX`).
> - **`K = 4` (31-bit prime, $d = 3$):** $4 \times 16,646,400 = \mathbf{66,585,600} < 2^{26}$ (`32.2x`; random-input max `13,576,979`).
> - **`K = 8` (61-bit prime, $d = 7$):** $8 \times 16,646,400 = \mathbf{133,171,200} < 2^{27}$ (`16.1x`; random-input max `30,626,287`).
> Grouping into $2K - 1$ diagonals cuts post-GEMM reduction inputs from $K^2$ (`16` or `64`) to $2K - 1$ (`7` or `15`) matrices.

#### Three modular-arithmetic regimes on a matrix unit (`[Modeled]`)

| Metric (per ~61 bits of ciphertext modulus) | **A: two 31-bit primes (`K=4`, $q_\ell = 17 r_\ell 2^{16}+1$)** | **B: one 61-bit Riesel (`K=8`, $p_{61} = 2^{61}-2^{54}+1$)** | **C: extended-RNS lazy reduction (the `MORPH` technique)** |
| :--- | :---: | :---: | :---: |
| **`INT8` tile GEMMs / 61b** | **`2 x 16 = 32`** | `1 x 64 = 64` | `>= 5 x 16 + red = 80+` |
| **`VPU` reduction ops / coeff** | **`2 x 24 = 48` `u32` ops** ($q_{\text{lo}} = 1$ Mont.) | `88` `u32` ops (**`11–12` passes** @ `7 b/pass`) | `~60` `u32` ops + `20x20` `u8` base-conv |
| **Memory / 61b** | `8 B` (`2 x u32`) | `8 B` (`1 x u64`) | `16–20 B` (`2x` extended $Q > M^2$) |
| **W-axis $p=17$** | **Splits $\Phi_{17}$ (`q_0 = 1,086,259,201`)** | **Inert ($\operatorname{ord}_{17}(p_{61}) = 16$)**; needs $p=127$ | Agnostic |
| **`4096^2` `GMAC/s/W` on TPU v6e peak rates** | `9.325` | `7.009` (at $p = 127$) | `< 3.8` |

Extended-RNS lazy reduction is built for non-factorable prime fields (256–753 bits, the ZKP case MORPH
targets). On moduli that are already RNS it doubles memory and costs more tile GEMMs than direct limbs; the
place it still fits is `BAT-BConv` inside `Switch_big`.

The implemented scheme sits between A and B: three 54-bit primes, `K = 7`, 49 byte products per modular
product. Regime A on our card is the §0.2 item 3 target.

**Two hazards on $p_{61} = 2^{61} - 2^{54} + 1$:**
1. **7-bit Solinas shedding.** Unlike Goldilocks ($2^{64} - 2^{32} + 1$, gap 32 bits, 2 folds), $p_{61}$ has exponent gap $61 - 54 = \mathbf{7\text{ bits}}$. Folding a ~135-bit `K=8` diagonal sum via $2^{61} \equiv 2^{54} - 1 \pmod{p_{61}}$ needs **$\lceil (135 - 61)/7 \rceil = 11\text{–}12$ sequential shift-subtract passes** (Suite 2: `11` on random inputs, `12` worst-case), `~88` `u32` ops/coeff with no multipliers.
2. **$p = 17$ cyclotomic inertia.** $p_{61} - 1 = 127 \cdot 2^{54}$ and $p_{61} \equiv 3 \pmod{17}$ (a primitive root mod 17, $\operatorname{ord}_{17}(3) = 16$). So $\Phi_{17}(W)$ is **irreducible of degree 16 over $\mathbb{F}_{p_{61}}$**, turning diagonal $W$-slot products into $16 \times 16$ companion-matrix convolutions unless **$p = 127$** ($\varphi(127) = 126 \mid p_{61} - 1$) is chosen (`N_RLWE = 64,512` at $n = 256$). The Gaussian-period subring $C_{127}^{(7)}$ brings that back to `deg = 18`, `N = 9,216`; it is the ring the implemented code uses.

### 2.3 W-axis design: `BAT` removes Rader's FFT, power-of-two $\Phi_{2^k}(W)$ breaks RLWE

- **Why power-of-two $\Phi_{2^k}(W)$ is broken (constructive falsifier, Suite 1; `[Mechanized]` `gl_pow2_phi_rlwe_projection`, `gl8_pow2_cyclotomic_four_public_roots` in `lean/Hfhss/CryptanalysisFalsifiers.lean`):**
  If $\Phi_p(W)$ is replaced by $\Phi_{2^k}(W) = W^{2^{k-1}} + 1$ ($k \ge 2$), then $\gcd(4n, 2^k) = 2^k \ne 1$. Because $X^{2n} = -1$ in $R_q = \mathbb{Z}_q[I, X]/\langle I^2+1, X^n - I\rangle$, the elements $\rho_r = X^{(2n/2^{k-1})(2r+1)} \in R_q$ ($r = 0, \dots, 2^{k-1}-1$) satisfy $\rho_r^{2^{k-1}} = -1$. Whenever $q$ is odd, CRT splits $R_q[W]/(W^{2^{k-1}} + 1) \cong \bigoplus_{r} R_q$ **publicly without the secret key**: evaluating $(b(X, W), a(X, W))$ at $W = \rho_r$ projects nominal degree-$2n \cdot 2^{k-1}$ RLWE onto **independent RLWE instances of tiny ring degree $2n \in \{256, 512\}$** (`< 15` bits security at $\log_2(q q_o) = 200$). The implemented ring keeps $\gcd(2n, 127) = 1$.
- **Two-factor odd composite $p = 51 = 3 \times 17$ for $n = 128$:**
  No odd prime satisfies $\varphi(p) = 32$ ($33 = 3 \times 11$). The Fermat semiprime **$p = 51 = 3 \times 17$** gives $\varphi(51) = 32$ and $\gcd(512, 51) = 1$, keeping irreducible RLWE over $\Phi_{26112}$ at **$N_{\text{RLWE}} = 2 \cdot 128 \cdot 32 = 8,192$**. The only algebraic change is $\mathbb{Z}_{51}^* \cong C_2 \times C_{16}$: 1D cyclic inter-matrix rotation becomes a $2 \times 16$ torus (`EncryptInt` + `Tr_Z` + `Switch_big` checked bit-exact on composite $p = 15 = 3 \times 5$ in Suite 1). For a cyclic $\mathbb{Z}_p^*$ at $n = 128$, prime $p = 41$ ($\varphi(41) = 40$, $N_{\text{RLWE}} = 10,240$) aligns with `8`-row `VReg` tiling.
- **No Rader's FFT on a matrix unit:**
  On CPUs, Gentry-Lee (`Table 3`) and Shokri-Tsoutsos (`2026/811`) use Rader's prime-length FFT along $W$. On a matrix unit:
  1. `ct x ct` runs entirely in the $W$-evaluation domain (`0` $W$-axis transforms during the product).
  2. Inside `Switch_big` (`ModUp`/`ModDown`), the $W$ transform of $2 n^2$ fibres is multiplication by a preknown small matrix ($16 \times 16$ Vandermonde for $p = 17$; the $18 \times 18$ Hankel matrix $\omega_{(l+w) \bmod 18}$ for $C_{127}^{(7)}$), which `BAT` compiles into one `uint8` GEMM (`[Modeled]` `0.58 us`/limb on TPU v6e for $p = 17$). On our card the $18 \times 18$ transform is `slot.comp`, an 82-multiplication CRT cyclic convolution over $x^{18} - 1$, bit-identical to `SlotConv::apply`.
  3. The $X$ and $Y$ axes have length $n$, so 1-step `BAT` DFT matrices (`1024 x 1024` `uint8` at $n = 256$) execute `F_X @ M` and `M @ F_Y^T` on the matrix unit with no twiddle passes and no transposes. On our card the NTT is a butterfly kernel (`ntt.comp`); moving it onto the int8 GEMM path is §0.2 item 1.

---

## 3. The `Switch_big` key-switching wall

### 3.1 KSK bytes against on-chip SRAM (`[Modeled]`)

In Gentry-Lee `§3.5`, relinearizing $(d_1, d_3)$ requires $\text{ksk}_1 = \text{ksk}_{s(-I, Y^{-1}, W^{-1}) \mapsto s}$ and $\text{ksk}_2 = \text{ksk}_{s(I, X, W)s(-I, Y^{-1}, W^{-1}) \mapsto s}$, totaling $4 d_g$ polynomials in $R'_{q q_o}$ ($\dim_{\mathbb{Z}} R' = 2 n^2 \varphi(p)$):
$$\text{Bytes}(\text{ksk}_1 + \text{ksk}_2) = 4 \, d_g \, (L + k) \, (2 n^2 \varphi(p)) \, w_{\text{bytes}}.$$

| Configuration | $N_{\text{RLWE}}$ | $\dim_{\mathbb{Z}} R'$ | Single `ct` | Total `ksk_1 + ksk_2` | Single `(limb, w)` KSK Tile | Fits `VMEM`? |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`GL-128` ($p=51, L=5, k=2, d_g=3$)** | `8,192` | `1,048,576` | `41.94 MB` | **`352.32 MB`** | **`1.50 MiB`** | Whole: no; tile: yes (`16 MiB`) |
| **`GL-256` ($p=17, L=5, k=2, d_g=3$)** | `8,192` | `2,097,152` | `83.89 MB` | **`704.64 MB`** | **`6.00 MiB`** | Whole: no; tile: yes (`32 MiB`) |
| **`GL-256` $p_{61}$ ($p=127, L=2, k=1, d_g=2$)** | `64,512` | `16,515,072` | `528.48 MB` | **`3,170.89 MB`** | **`8.00 MiB`** | Whole: no; tile: yes (`32 MiB`) |

The implemented scheme, for comparison (`[Measured]` byte counts in
[`c127-ctct-private-lora.md`](./c127-ctct-private-lora.md), seeded `a`, per plaintext prime): 398.3 MB of
key-switching keys in `HybridR2`, 218.3 MB in `GaloisBsgs`. On the card the `b` halves upload once per key set
(455 MB `HybridR2`, 258 MB `GaloisBsgs`) and the `a` halves are expanded on the device from the seed.

### 3.2 Four techniques against KSK traffic (`[Modeled]` unless stated)

1. **`(limb, w_slot)` tile reuse across batch $B$.**
   `KeyInnerProd` in the full 3D-NTT domain is pointwise across $(\text{limb}, w)$. A JAX Pallas `emit_pipeline` grid with `(limb, w_slot)` as leading axes holds one `6.00 MiB` KSK slice in `32 MiB` `VMEM` across `eff_b = 11` ciphertexts (`B = 32` with `128x256` sub-tiles along $X$, `3.00 MiB` tile), cutting HBM KSK reads per ciphertext from `704.6 MB` to `22.0 MB`. On our card the analogous cache tiling (2,048-row tiles inside the 96 MB Infinity Cache) did not pay at driver granularity (`[Measured]`, [`gpu-fhe-rx6750xt.md`](./gpu-fhe-rx6750xt.md)); the target there is tiling inside one submission.
2. **Fused single `ModDown` across $(\text{ksk}_1, \text{ksk}_2)$.**
   Accumulating $d_1 \odot \text{ksk}_1 + d_3 \odot \text{ksk}_2 \in (R'_{q q_o})^2$ *before* `ModDown` (checked exact in Suite 1 `fused_double_switch_big`) halves the `ModDown` 3D-iNTTs, `BAT-BConv`s and 3D-NTTs for `< 1` bit of extra rounding noise. The implemented `relin_switch_out` does the analogous fusion: one `ModDown` by `P q_1`.
3. **Sum-before-`Switch_big` hoisting ($M = 16$ for $4096 \times 4096$).**
   For $D \times D$ matrices in $M \times M$ blocks of $n \times n$, all $M$ inner block products $(d_0^{(m)}, \dots, d_3^{(m)})$ share the same 4-component secret. Summing in $(R'_q)^4$ before `Switch_big` amortizes its compute and KSK traffic by $16\times$ (`32x` at $n = 128$), to `55.99 MB` per block (`34.2 us` HBM span against `299.5 us` compute on TPU v6e peak rates).
4. **Depth-adaptive `HKS` vs `KLSS` (`Table 2`, Suite 4A).**
   `KLSS` (`Xu et al. 2026`, `2609.09423`) uses 61-bit special limbs ($K = 8 \implies 4\times$ matrix-unit ops per 3D-NTT limb against $K = 4$), so `HKS` is cheaper at shallow depth and `KLSS` at medium and deep:

| Depth ($n=256, p=17$) | `HKS` KSK | `HKS` 3D-NTTs (`GOPS`) | `KLSS` KSK | `KLSS` 3D-NTTs (`GOPS`) | Cheaper |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Shallow ($L=5$)** | **`704.6 MB`** | `56` (**`1,984.3`**) | `805.3 MB` | `42` (`3,614.2`) | `HKS` (`1.82x` less matrix work) |
| **Medium ($L=18$)** | `2,415.9 MB` | `192` (`6,803.2`) | **`1,610.6 MB`** | **`100` (`6,519.8`)** | `KLSS` (`1.50x` smaller KSK) |
| **Deep ($L=38$)** | `5,335.2 MB` | `424` (`15,023.8`) | **`2,415.9 MB`** | **`190` (`10,559.2`)** | `KLSS` (`2.21x` smaller KSK) |

---

## 4. Cost model across devices (`[Modeled]`)

Deterministic outputs of [`tpu_matrix_fhe_roofline.py`](../spikes/tpu_matrix_fhe_roofline.py) (`Suite 4B`;
dense `INT8` rates; plaintext bits = `16-bit` exact $\mathbb{Z}_t$ entries across `32` batched $256 \times 256$
matrices per ciphertext block). Each row prices **one design** on a device's published peak rates. None is a
measurement and none is a comparison between products. The RX 6750 XT row is the one we can check: the
target is to calibrate the model on the measured int8 rate (`1.4e13` int8 MAC/s, §0.1) and measured
bandwidth, and to report model against measurement for the C127 pass.

### 4.1 Unbatched single block (`GL-256`, $p=17, L=5, K=4, B=1, M=1$)

| Device | TDP (W) | `INT8` Ops | `VPU`/SIMT Ops | HBM Traffic | `T_MXU` (us) | `T_VPU` (us) | `T_HBM` (us) | Total (us) | Bound | HBM BW Used | Plaintext Gbps | Enc. `GMAC/s/W` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| TPU v5e (1 chip) | `95` | `2,333 G` | `13.60 G` | `956.3 MB` | `5,934.0` | `4,429.3` | `1,167.2` | `6,495.0` | `MXU` | `147.2 GB/s` | `5.166` | `0.870` |
| TPU v6e (1 chip) | `175` | `2,333 G` | `13.60 G` | `956.3 MB` | `1,270.8` | `1,896.5` | `583.6` | `2,082.5` | `VPU` | `459.2 GB/s` | `16.112` | `1.473` |
| H100 SXM | `700` | `2,333 G` | `13.60 G` | `956.3 MB` | `1,179.0` | `405.9` | `285.5` | `1,249.7` | `MXU` | `765.2 GB/s` | `26.851` | `0.614` |
| B200 SXM | `1000` | `2,333 G` | `13.60 G` | `956.3 MB` | `518.5` | `181.3` | `119.5` | `549.3` | `MXU` | `1,741.0 GB/s` | `61.088` | `0.977` |
| RX 6750 XT | `250` | `2,333 G` | `13.60 G` | `956.3 MB` | `43,857.9` | `1,022.4` | `2,213.7` | `44,187.1` | `MXU` (`dot4`) | `21.6 GB/s` | `0.759` | `0.049` |

### 4.2 Block-hoisted $4096 \times 4096$ matmul (`GL-256`, $p=17, L=5, K=4, B=32, M=16$, per $256^2$ block)

| Device | `INT8` Ops | `VPU`/SIMT Ops | `XLU` MB | HBM MB | `T_MXU` (us) | `T_VPU` (us) | `T_HBM` (us) | Total (us) | Bound | HBM BW Used | Plaintext Out Gbps | Enc. `GMAC/s/W` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| TPU v5e (1 chip) | `467.95 G` | `2.147 G` | `41.9` | `91.23` | `1,190.1` | `699.5` | `111.3` | `1,272.6` | `MXU` | `71.7 GB/s` | `1.648` (`4.46` @ `GL-128`) | `4.441` (`4.464` @ `GL-128`) |
| TPU v6e (1 chip) | `467.95 G` | `2.147 G` | `41.9` | `55.99` | `254.9` | `299.5` | `34.2` | `329.0` | `VPU` (ridge) | `170.2 GB/s` | `6.374` | `9.325` |
| H100 SXM | `467.95 G` | `2.147 G` | `41.9` | `52.08` | `236.5` | `64.1` | `15.5` | `245.9` | `MXU` | `211.7 GB/s` | `8.527` | `3.118` |
| B200 SXM | `467.95 G` | `2.147 G` | `41.9` | `48.95` | `104.0` | `28.6` | `6.1` | `108.2` | `MXU` | `452.5 GB/s` | `19.389` | `4.964` |
| RX 6750 XT | `467.95 G` | `2.147 G` | `41.9` | `49.63` | `8,796.1` | `161.5` | `114.9` | `8,829.3` | `MXU` (`dot4`) | `5.6 GB/s` | `0.238` | `0.243` |

What the model says about the design: with block hoisting the TPU v6e configuration sits at the `MXU`/`VPU`
ridge (`254.9 us` against `299.5 us`), so on that class of part the vector-unit reduction, not the matrix unit,
sets the rate; each $4096 \times 4096$ batch (`32` integer matrices) is $16^3 = 4,096$ block products, `42.1 ms`
per encrypted $4096 \times 4096$ multiply on the model.

### 4.3 The `C_127^(7)` subring configurations (`[Modeled]`, Suite 3 of the Ozaki spike)

From [`ozaki_subring_matrix_boot_spike.py`](../spikes/ozaki_subring_matrix_boot_spike.py), on TPU v6e peak
rates (`175 W`), with one modeled `ASAP7` systolic ASIC row; the algebra behind rows C–E is in
[`crosspollinated-ozaki-subring-matrix-fhe.md`](./crosspollinated-ozaki-subring-matrix-fhe.md) §2–§3. Measured
CPU kernels and the synthesized RTL are in [`benchmarks-and-rtl-synthesis.md`](./benchmarks-and-rtl-synthesis.md).

| Configuration *(all rows modeled)* | $N_{\mathrm{RLWE}}$ (Matrices/ct) | `Switch_big` KSK Size | `T_MXU` / Block | `T_VPU` / Block *(Naive CRT)* | `T_HBM` / Block | Total / $256^2$ Block | Amortized `4096×4096` MatMul | Plaintext `GMAC/s` (`GMAC/s/W`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **A.** Full $\Phi_{127}$ + `8×8` schoolbook + paired KSK ($H=16$) | `64,512` (`252`) | `6,341.8 MB` | `2,605.0 µs` | `2,299.3 µs` | `423.3 µs` | `2,880.9 µs` | `46.83 ms` | `1,467.5` (`8.4`) |
| **B.** Subring $C_{127}^{(7)}$ + `8×8` schoolbook + raw KSK ($H=16$) | `9,216` (`36`) | `453.0 MB` | `352.2 µs` | `328.5 µs` | `43.2 µs` | `389.9 µs` | `44.36 ms` | `1,549.3` (`8.9`) |
| **C.** $C_{127}^{(7)}$ + Ozaki-II (`s=18`, `p61`) + hoisted `i32` CRT & seeded KSK ($H=16$) | `9,216` (`36`) | `226.5 MB` | `110.4 µs` | `84.8 µs` *(`3,085 µs`)* | `34.6 µs` | `122.4 µs` | `13.93 ms` | `4,934.9` (`28.2`) |
| **D.** $C_{127}^{(7)}$ + Ozaki-II (`s=9`, `28b`) + hoisted `i32` CRT & compact Shoup ($H=16$) | `9,216` (`36`) | `396.4 MB` | `130.7 µs` | `158.8 µs` *(`3,905 µs`)* | `47.5 µs` | `176.7 µs` | `20.11 ms` | `3,417.9` (`19.5`) |
| **E.** $C_{127}^{(7)}$ + Ozaki-II (`s=9`, `28b`) + hoisted `i32` CRT & compact Shoup ($H=64, B=4$) | `9,216` (`36`) | `396.4 MB` | `121.5 µs` | `39.7 µs` *(`3,819 µs`)* | `16.2 µs` | `127.1 µs` | `14.46 ms` | `4,752.1` (`27.2`) |
| Custom `ASAP7` 7 nm `p61` systolic ASIC *(modeled)* (`44.9 mm²`, `31.1 W`, $n=128$) | `32,256` (`252`) | `378.0 MB` | *(`3,768` GMAC/s 61b)* | *Fused in-PE* | *`0%` stall* | `—` | `~7.5 ms` | `~17,900` (`575.6`) |

Between our own alternatives on the model: the subring (B against A) cuts the KSK `14×` and the per-block time
`7.4×`; Ozaki-II with hoisted `int32` CRT and a seeded key (C against B) cuts the per-block time a further
`3.2×`. The parenthesized `T_VPU` is the unhoisted per-block CRT conversion, which would stall the vector unit;
hoisting it across the `H` inner blocks is what rows C–E price.

---

## 5. Fused on-chip `vFHE` (`[Modeled]`, not built)

The design: prove the `ct x ct` product on the same device that computes it, from the witness while it is
still in registers.

### 5.1 Zero-spill witness extraction

During Gentry-Lee `ct(U) x ct(V)` (`§2.2`), the vector unit carry-ripples the `int32` diagonal accumulators $D^{(0)}, \dots, D^{(2K-2)}$ and reduces modulo $q_\ell$, holding the exact integer quotient $Q_{\text{quot}}$ and remainder $R_{\text{rem}}$ of
$$A \cdot B = Q_{\text{quot}} \cdot q_\ell + R_{\text{rem}} \quad \text{in } \mathbb{Z}^{2n \times 2n}$$
in `VRegs`/`VMEM` (`23.3 TB/s` read, `16.1 TB/s` write on TPU v6e, `14x` HBM).

```mermaid
flowchart LR
    A["ct(U), ct(V) in VMEM\n(u8 Byte-Decomposed)"] --> MXU["Matrix unit (256x256)\nu8 x u8 -> i32 Diagonals D^(0..6)"]
    MXU --> VPU["Vector unit Carry + MontRed\nIn-Reg Witness (Q_quot, R_rem)"]
    VPU --> FHE["Hoisted Sum-Before-Switch_big\nOutput ct_out in VMEM"]
    VPU --> SC["BAT Outer-Bind (r_x, r_y)\n+ TensorZKP Inner Sumcheck"]
    VPU --> AJ["Matrix-unit BAT-Ajtai Commitment\nA_MSIS @ R_bytes + Shout Norm Check"]
```

1. **`BAT`-accelerated `Gruen` mode-2 `EinSumcheck` (Suite 3).**
   The outer row/column weights $\mathbf{w}_x = \text{eq}(\mathbf{r}_x, \cdot)$ and $\mathbf{w}_y = \text{eq}(\mathbf{r}_y, \cdot)$ over $\mathbb{F}_{p_{\text{BB}}^4}$ are public once squeezed from Fiat-Shamir, so `BAT` compiles them into `4 x (2n * 4)` `uint8` tables and contracts $\mathbf{w}_x^T A$ and $B \mathbf{w}_y$ on the matrix unit (`< 1.6%` of the FHE matrix-unit budget), leaving $\log_2 n = 8$ inner sumcheck rounds in `VMEM`. A 1-bit tamper of $Q_{\text{quot}}$ or $R_{\text{rem}}$ is rejected in Suite 3.
2. **Commitment: Poseidon2 against `BAT`-Ajtai on a matrix unit (Suite 4C).**
   A Poseidon2-16 Merkle commitment of the hoisted boundary ciphertext needs `~141` degree-7 S-boxes per 8 felts on the vector unit (`~950–1,200` `u32` ops/felt); nonlinear S-boxes do not map to the int8 array. An additively homomorphic Ajtai (`MSIS`) commitment $C_{\text{Ajtai}} = A_{\text{MSIS}} \cdot W_{\text{bytes}} \bmod q_{\text{sis}}$ multiplies a public matrix against the byte limbs already in registers, runs on the matrix unit via `BAT`, and folds linearly across hoisted block sums.

| On-chip `vFHE` mode, TPU v6e peak rates ($4096^2$ hoisted, $B=32, M=16$) | Extra HBM / Block | Prover Time / Block | Total FHE + Proof | Overhead |
| :--- | :---: | :---: | :---: | :---: |
| 0. Unverified Gentry-Lee FHE | `0.0 MB` | `0.0 us` | `329.0 us` | `1.00x` |
| 1. HBM witness spill + vector-unit Poseidon2 Merkle | `671.1 MB` | `14,507.5 us` | `14,836.5 us` | `45.10x` |
| 2. Fused `VMEM` `EinSumcheck` + hoisted Poseidon2 | `0.0 MB` | `548.1 us` | `877.1 us` | `2.67x` |
| 3. Fused `VMEM` `EinSumcheck` + matrix-unit `BAT`-Ajtai (100% proved) | `0.0 MB` | `289.6 us` | `618.6 us` | `1.88x` |
| 4. Fused `VMEM` + `BAT`-Ajtai boundary + `2%` audit sampling | `0.0 MB` | `9.3 us` | `338.3 us` | `1.03x` |

Target on our card: the same split for the C127 tensor GEMM — the `gemm_i8.comp` diagonals feed a sumcheck and
an Ajtai commitment in the same submission — measured against the unproved pass (84.5 ms, §0.1).

---

## 6. Open problems and the constructions that close them

1. **Vector-unit ridge on wide arrays (`256:1` matrix:vector ratio).**
   On TPU v6e the matrix unit grew `4.67x` over v5e and the vector unit `2.33x`, so `GL-256` at $M = 16$ is vector-bound on the model (`299.5 us` against `254.9 us`) and at $M = 1$ `KeyInnerProd` dominates (`1,896.5 us` against `1,270.8 us`). CROSS reports `13% + 7% + 4% = 24%` overhead from spilled Montgomery carries and byte extractions (`CROSS Fig. 12`, `[External]`). Construction: move the reduction onto the matrix unit (MXU-BAT CRT conversions and Riesel passes, [`crosspollinated-ozaki-subring-matrix-fhe.md`](./crosspollinated-ozaki-subring-matrix-fhe.md) §2.2), and hand-schedule the remaining carries in fused register shifts.
2. **Transposed right operand ($U V^T$) in chained matmuls.**
   Gentry-Lee's `u (*) v` computes $n^{-1} U^{(\ell, +)} (V^{(\ell, -)})^T$ (`Theorem 4.1`). Client-encrypted weights can be pre-encoded transposed at zero cost, and $Q K^T$ is already transposed; $(Q K^T) V$ needs $V^T$, one homomorphic transpose + slot swap (`1 Switch_big` + `1 Switch_small`, `~0.5x` of an unhoisted `M=1` `Switch_big`). Construction: fold the transpose into the relinearization that produces $V$, so it rides an existing key switch.
3. **Ajtai norm-slack soundness (`s = 0` byte bound).**
   In mode 3, feeding `uint8` limbs to $A_{\text{MSIS}}$ binds $r = \sum_{k=0}^3 r_k 2^{8k} \bmod q_\ell$ **only if** (a) $r_k \in [0, 255]$ is enforced (a batched 256-entry `Shout`/lookup, priced in mode 3) and (b) canonical wraparound $\sum_{k=0}^3 r_k 2^{8k} < q_\ell$ is checked, so a prover cannot commit two byte representations of one residue. Both checks are part of the construction, not optional.
4. **Skinny decode matrices ($1 \times D \cdot D \times D$).**
   Single-user autoregressive decode leaves `255/256` rows of an activation tile empty. Construction: cross-request batching ($B_{\text{users}} \ge 128\text{–}256$) or multi-token tree verification to fill $n \times n$ tiles; the implemented scheme already packs up to `T <= n = 512` tokens per ciphertext.
5. **No TPU run.** Everything in §4 and §5 above the RX 6750 XT row is priced, not run. The measured path
   is the RX 6750 XT; the next device measurement is whatever int8 matrix unit we can run Vulkan or Pallas
   on, compared against the same CPU and the same earlier versions as §0.1.

---

## 7. Primary references

- **CROSS (`HPCA 2026`):** J. Tong et al., *"Leveraging ASIC AI Chips for Homomorphic Encryption,"* IEEE HPCA 2026 (`ePrint 2026/160`).
- **MORPH (`DAC 2026`):** J. Tong et al., *"MORPH: Enabling AI ASICs for Zero Knowledge Proof,"* ACM/IEEE DAC 2026 (`arXiv:2604.17808`).
- **Gentry-Lee (`2025`):** C. Gentry and Y. Lee, *"Fully Homomorphic Encryption for Matrix Arithmetic,"* IACR `ePrint 2025/1935`, Oct 2025.
- **Low-Depth GL Bootstrapping (`2026`):** R. Shokri and N. G. Tsoutsos, *"Low-Depth Bootstrapping for Matrix-Native FHE,"* IACR `ePrint 2026/811`.
- **Matrix-Ring BGV/BFV/CKKS (`2025`):** B. Mali, *"Generalized BGV, BFV, and CKKS for Homomorphic Encryption over Matrix Rings,"* IACR `ePrint 2025/972`.
- **Sub-Cubic SDNB Matmul (`2026`):** E. Izbudak, K. Kaytanci, F. Ozbudak, and E. Savas, *"Sub-Cubic Homomorphic Matrix Multiplication via Self-Dual Normal Bases,"* IACR `ePrint 2026/1592`.
- **Adaptive HKS/KLSS (`2026`):** Z. Xu, J. Adivarahan, R. Kannan, and V. K. Prasanna, *"FPGA Acceleration of Fully Homomorphic Encryption with Adaptive Key Switching,"* `arXiv:2609.09423`.
- **TensorZKP (`2026`):** *"TensorZKP,"* IACR `ePrint 2026/1250` (`INT8` limb-GEMM sumcheck + `BAT` linear folds).
