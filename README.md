# hfhss

**Fully homomorphic encryption, matrix homomorphic secret sharing and multi-custodian protocols
for private AI, with end-to-end verification as the target.**

`hfhss` runs model inference and adaptation on data that no single party sees: activations
encrypted under lattice keys held by three custodians, matrix products mined on ciphertext, and
nonlinear layers on secret shares, with Lean proofs of the algebra and the protocol checks. The
target is FHE at datapath rate on int8 matrix units (GPU integer dot products today), with every
step from the encrypted input to the settled output covered by a machine-checked statement.

Figures carry one of three tags: `[Measured]` (a result file under `validation/results/`),
`[Modeled]` (a `spikes/` script or a roofline; nothing ran), or `[Mechanized]` (a Lean statement
in `lean/Hfhss/` or `lean-real/`).

---

## 1. What is built and measured

- **Dark inference of `Ternary Bonsai 2.5 27B` on a GPU.** Every ternary matmul of all 64 layers
  and the LM head runs under Dark-PoUW (activations encrypted under a three-custodian compact
  Matrix-LWE key, products mined on ciphertext residues by a Vulkan kernel on an RX 6750 XT),
  with MTP speculative decoding, in a llama.cpp hook checked against vectors this crate writes.
  All parties in one process. `[Measured]`
  [`notes/bonsai27b-mtp-dark-gpu.md`](notes/bonsai27b-mtp-dark-gpu.md),
  [`notes/vulkan-dark-pouw-rx6750xt.md`](notes/vulkan-dark-pouw-rx6750xt.md).
- **Three custodian processes, malicious security.** The Bonsai 27B layer-0 path as three OS
  processes with MAC'd `Fp61` wires, sacrifice-checked triples, and verified truncation and range
  gates (security with abort against one malicious custodian; the truncation has an open
  selective-failure leak). Separate configurations, each with its own measured suite: dealer-free
  correlations and custodian-local key shares (`--dealer-free`, opt-in; the default still uses a
  rotating dealer), and the actively secure threshold Matrix-LWE side (Mode B, and the standalone
  `crates/dark-fhe-active`). `[Measured]` suites plus `[Mechanized]` bounds.
  [`notes/bonsai27b-3proc-malicious.md`](notes/bonsai27b-3proc-malicious.md),
  [`notes/dealer-free-3custodian.md`](notes/dealer-free-3custodian.md),
  [`notes/fhe-active-3custodian.md`](notes/fhe-active-3custodian.md).
- **C127 `ct x ct` and private LoRA.** Gentry–Lee style encrypted matrix products over the
  Gaussian-period subring `C_127^(7)`, with hybrid key switching and a Galois trace, used for a
  client's encrypted rank-32 LoRA adapter during `Qwen3.5-0.8B-Base` generation; the server side
  runs on the RX 6750 XT bit-identical to the CPU. `[Measured]`
  [`notes/c127-ctct-private-lora.md`](notes/c127-ctct-private-lora.md),
  [`notes/gpu-fhe-rx6750xt.md`](notes/gpu-fhe-rx6750xt.md),
  [`notes/tier2-private-lora-protocol.md`](notes/tier2-private-lora-protocol.md).
- **Real-model Dark-PoUW, one layer.** The layer-0 SwiGLU MLP of `Qwen3.5-0.8B-Base` (40 real
  tokens) and of `Bonsai 27B` under Dark-PoUW with public Freivalds settlement and weight binding,
  as a single-process simulation of three semi-honest custodians with a trusted dealer; every
  other layer runs in cleartext `f32`, and the Bonsai run does not execute the layer-0 mixer.
  `[Measured]`
  [`notes/dark-pouw-real-qwen35-e2e.md`](notes/dark-pouw-real-qwen35-e2e.md),
  [`notes/bonsai27b-ternary-dark-pouw-benchmark.md`](notes/bonsai27b-ternary-dark-pouw-benchmark.md),
  [`notes/stacked-cheater-weight-binding.md`](notes/stacked-cheater-weight-binding.md).

Which review gates are closed, by which commit and which negative check, is in
[`notes/gate-closure-audit.md`](notes/gate-closure-audit.md); how the Lean statements compose
with dsig-v2's is in [`notes/theorem-chain.md`](notes/theorem-chain.md).

## 1a. Designs not yet built

These are modeled, and each names what would make it real.

- **Gentry–Lee matrix FHE on matrix units at datapath rate.** The int8 dot-product GEMM of the
  C127 pass already runs on the RX 6750 XT (section 1). What has not run: the `Tr_Z`-packed
  diagonal schedule with Ozaki-II CRT and hoisted key switching, and any TPU-class matrix unit;
  those are a roofline. Target: that schedule on our GPU, measured against our own CPU and earlier
  versions.
  [`notes/tpu-mxu-matrix-fhe-datapath.md`](notes/tpu-mxu-matrix-fhe-datapath.md)
- **Traced-axis bivariate matrix HSS (`TM-HSS`) and the Dark-GDN epoch.** `C_{127}^{(7)}` at
  `N_sec = 4,608`, the reversed-column `M1` readout, carry-extracted rounding (2026/1058). Target:
  the epoch running as three processes with an archived result, and a Symphony/WHIR epoch proof
  from Lean-authored constraints.
  [`notes/high-speed-hss-ahmac-and-hybrid-fhe.md`](notes/high-speed-hss-ahmac-and-hybrid-fhe.md),
  [`notes/crosspollinated-dark-matrix-hss-vfhe.md`](notes/crosspollinated-dark-matrix-hss-vfhe.md)
- **Epoch-folded Symphony.** Commit-and-open Ajtai folding (2025/1905) over inert `Φ_81 mod p61`,
  epoch-wide `D1b` LogUp, `B61Ext5`. The algebra is mechanized; the prover is not built.
  [`notes/algebraic-substrates-and-vfhe-folding.md`](notes/algebraic-substrates-and-vfhe-folding.md)
- **Routing-first systolic hardware.** A zero-multiplier 122-bit wire-concatenation `p61` reducer
  on a nearest-neighbour PE torus, with RTL, a Yosys structural check and a mutation check of the lazy-MAC guard
  in `rtl/`, and the manuscript in `paper2/`.
  [`notes/routing-first-asic-fpga-architecture.md`](notes/routing-first-asic-fpga-architecture.md)

---

## 2. Core Algebraic Unlocks

### A. The $p_{61} = 2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1$ Triple Alignment
A single 61-bit Riesel prime simultaneously aligns hardware wire reduction, Gentry–Lee Matrix-FHE, and a quintic challenge field for WHIR/sumcheck:
1. **Zero-Multiplier Hardware Wire Reduction**: Using $127 \cdot 2^{54} \equiv -1 \pmod{p_{61}}$ (and $2^{61} \equiv 2^{54} - 1$), a 122-bit product reduces modulo $p_{61}$ via two non-overlapping wire concatenations over 11-bit suffix sums (`0` `$mul` cells, asserted by `rtl/synth_check.ys`; `68`-bit accumulator guard band = `128` lazy MACs before reduction).
2. **Native Gaussian + 127th Cyclotomic Splitting for Matrix-FHE**: Because $4 \mid 2^{54}$ and $127 \mid (p_{61} - 1)$, $\mathbb{F}_{p_{61}}$ natively contains both $I = \sqrt{-1}$ (`0x1f3c9519fc8bc162`) and a primitive 127th root of unity $\eta_{127}$ (`0x1215bd67366f1ee6`). Restricting $W$ to the index-7 **Gaussian-period fixed subring** $\mathcal{O}_M = \mathbb{Z}[\zeta_{127}]^H$ (`deg = 18`) yields `36` integer $256\times 256$ matrix lanes at $N_{\mathrm{RLWE}} = 9{,}216$ (`[Modeled]` parameter set; no code instantiates it. The implemented rings are `18` lanes at $N = 4{,}608$ in `crates/dark-pouw/src/ring_fhe.rs` and $N = 2{,}304$ in `crates/dark-pouw/src/subring_ct_pt.rs`), replacing prime-127 Rader FFTs with a tiny `18×18` circulant/BAT matrix.
3. **Zero-Extra-Mul Quintic Challenge Field `B61Ext5` + Inert $\Phi_{81}$ Folding**: Because $p_{61} \equiv 4 \pmod 5$ and $p_{61} \equiv 2 \pmod 9$, *both* $x \mapsto x^3$ and $x \mapsto x^5$ are invertible permutations across $\mathbb{F}_{p_{61}}$ and $\mathbb{F}_{p_{61}^5}$, irreducible trinomial **`B61Ext5 = GF(p61)[X]/(X^5 - X - 5)`** (`|E| ≈ 2^304.94`) reduces via shifts/adds (`X^5 = X + 5`, `0` extra `mul` instructions), and $\Phi_{81}(X) = X^{54} + X^{27} + 1$ stays an **irreducible field** over $\mathbb{F}_{p_{61}}$ for 1-shot `Symphony` folding. *(Alternative all-in-one pure-binomial prime discovered: **`p_R46_inert3 = 17665 · 2^46 + 1`**, which simultaneously has $X^5 - 2$ irreducible, 4-mul diagonal Frobenius, full 3-adic inertia, and invertible $x^3$ Poseidon2!)*

### B. Traced-Axis Bivariate Matrix-HSS (`TM-HSS`) & Reversed-Column Dual-Readout (`M1`)
- Over $R'_q = \mathcal{O}_{W,q}[X, Y]/(X^n+1, Y^{n_Y}+1)$ ($\gcd(2n_Y, \mathrm{cond}(\mathcal{O}_W)) = 1$, e.g. $C_{127}^{(7)}$ at $N_{\mathrm{sec}} = 4,608$) with trace contraction $(u \circledast v)(X, Y) = \frac{1}{n_Y}\operatorname{Tr}_Z(u(X, Z)\,v(Y^{-1}, Z^{-1}))$ (= plain $\mathbb{Z}_q$ matrix product $UV^\top$), placing the RLWE secret on the first axis $s(X)$ fails due to $s(X)$ vs. $s(Y^{-1})$ mismatch. Placing the secret on the **traced second axis** $\sigma' = s(Y, W)$ puts $s(Z, W)$ inside $\operatorname{Tr}_Z$ on *both* sides:
  $$((s(Y)\,u) \circledast v) \;=\; u \circledast (s(Y^{-1})\,v) \quad \text{identically in } R'_q,$$
  (`[Mechanized]` `traced_axis_hss_commutes`; the first-axis placement fails, `first_axis_hss_counterexample`), giving non-interactive 2-party/multi-party Matrix-HSS with **standard ternary secrets, 0 NTTs, 0 `Switch_big` keys, and 0-op pointer-swap transpose** $\tau: X \leftrightarrow Y$.
- In univariate $R_q = \mathbb{Z}_q[X]/(X^N+1)$, encoding $W \in \mathbb{Z}^{d\times d}$ in **reversed-column layout** $\widehat{E}_W(X) = \sum_{i,j} W_{i,j} X^{(i+1)d - j}$ lets **both** forward readout $Wx$ and transpose readout $W^\top q$ read off the identical secret share in 1 `HSS.Mult`, while rank-1 updates $P_{\beta k}(X) P_u(X) = \widehat{E}_{\beta k u^\top}(X)$ land directly on grid with zero garbage coefficients.

### C. Reverse-Time Adjoint Projected-State Epoch Verification (`128×` Witness Compression)
For linear fast-weight recurrences $S_t = \alpha_t S_{t-1} + \beta_t k_t u_t^\top$ (`d × d` state per head), committing only boundary matrices $(S_0, S_T)$ plus per-step $d$-vectors $(k_t, u_t, q_t, y_t)$ reduces all $T$ readout and transition checks $\sum_{t=1}^T \langle S_t, M_t \rangle$ via a **backward $O(T d)$ vector adjoint scan** $A_{t-1} = \alpha_t A_t + M_t$ to $\langle S_0, A_0 \rangle + \sum_{t=1}^T \beta_t (k_t^\top A_{t-1}) u_t$—eliminating **100% of intermediate $d\times d$ matrices** from the ZK witness (`128×` fewer secret multiplications at $d = 128$ `[Modeled]`).

---

## 3. Cryptanalytic Refutations & Literature Bugs Caught

We treat published papers as untrusted specifications and verify the steps listed below in Python and/or Lean 4:

| Target Scheme / Paper | Flaw / Attack Discovered & Verified | Resolution in `hfhss` | Backing |
|---|---|---|---|
| **3-Custodian Dishonest-Majority Local Rounding** (`BKS` / `2026/485` lift) | **Irwin–Hall `25.0%` Cliff (`Falsifier R1`)**: Even as $\Delta/B \to \infty$, 3-party local rounding fails on exact fraction **`1/4`** of coefficients (`100%` ring failure at $n=8192$) due to uniform mod-$q$ share wrap. | Divisible modulus **`q = Δ · t` + 1-round `Po2` carry extraction** (`Damgård et al. 2026/1058`, `c ∈ {0,1,2}`): no rounding-cliff failure mode at `85–89` bits. | `[Simulated]` `spikes/matrix_hss_rounding_proto.py` (Falsifier R1); `[Mechanized]` `damgard_divisible_modulus_carry_rounding` |
| **Static-`evk` Distributed Rounding (`IND-CPA-D`)** (`2026/485`) | **Zero-Error Half-Space Key Recovery (`Falsifier R2`)**: A corrupted custodian knows its own share remainder $r_{0,j} = t_{0,j} \bmod_{\pm} \Delta$; even **zero-error** steps near $\pm \Delta/2$ leak linear half-spaces on `evk` noise (`661` passive steps recover exact noise; `88` active queries recover secret key; `[Simulated]`). Plus **4 primary-source errata** we believe are present in `2026/485` (`OKDM` sign flip, $2^S$ vs $S$ divisor, `SIMDMultTag` typo, pre-rounding entropy deficit). | Exact carry extraction (`2026/1058`) eliminates remainder-boundary conditioning; `OKDM` sign & trace-divisor formulas corrected. | `[Mechanized]` `zero_error_halfspace_leakage`, `okdm_2026_485_sign_erratum`; step/query counts `[Simulated]` `spikes/matrix_hss_rounding_proto.py` (Falsifier R2b) |
| **Galois-Ring Foldable PCS (`2025/1767`) + $\mathbb{Z}_{2^{64}}$ Subrings (`2025/1760`, `2026/927`)** | **Characteristic-2 Zero-Divisor Bug**: `2025/1767` Def. 10 sets $T'_i = -T_i \implies T_i - T'_i = 2T_i \in (2)$ (**never invertible** in $\mathrm{GR}(2^{64}, d)$!). Furthermore, wrapping `u64` breaks BFV `ct×ct` rescaling (`a=2^33, b=2^32` falsifier), and even after Teichmüller repair + `GR(2^64, 24)` subrings + prefix-$b=9$ sumcheck + $2^4$-ary WHIR, $\mathrm{GR}(2^{64})$ loses to `p61 + B61Ext5` by **`64.6×–193.7×` in prover `u64` muls** and **`16.4×–32.4×` in proof size** `[Modeled]`. | Teichmüller butterfly twist $T'_i = \zeta T_i$ fixes `2025/1767` for char 2; `p61 + B61Ext5` selected for `vFHE`, reserving $\mathbb{Z}_{2^{64}}$ strictly for non-LDE LWR (`ct×pt`) + VOLE-ZK. | `[Mechanized]` `wu2025_char2_bug_and_teichmuller_fix`, `hole_b_u64_wrap_counterexample`; cost ratios `[Modeled]` `spikes/subring_and_epoch_vfhe_pricing.py::analyze_char2_subring_parameters` |
| **`Symphony` (`2025/1905`) Approximate Range Proof $\Pi_{\mathrm{rg}}$ on BFV Rescaling** | **`Hole B` Quotient Forgery (`Falsifier E-ApproxSlack`)**: $\Pi_{\mathrm{rg}}$'s extracted norm bound $B' \approx 27.7\sqrt{\ell_h} 2^{w-1} \gg 2^w$ lets a cheating prover forge $y' = y - 1, \tilde{s}' = \tilde{s} + Q$ by absorbing $+Q$ into slack digits. | **Epoch-Wide Aggregated Multiplicity `D1b` LogUp** (`2^20` shared table independent of epoch length $T$) enforces exact zero-slack digits inside `Symphony`'s folded sumcheck. | `[Mechanized]` `symphony_approx_slack_forgery` (the forgery) |
| **Power-of-Two $\Phi_{2^k}(W)$ in Gentry–Lee Matrix-FHE** | **Public RLWE Subring-Splitting Attack**: $\gcd(4n, 2^k) \ne 1$ factors $W^{2^{k-1}} + 1$ publicly via $W \mapsto X^{(2n/2^{k-1})(2r+1)}$, collapsing degree-$2n\varphi(2^k)$ RLWE into $\varphi(2^k)$ independent `<15`-bit RLWE instances. | Enforce $\gcd(4n, p) = 1$ via odd primes/composites ($p=17$, $p=51=3\times 17$ for $N=8192$ at $n=128$, or $p=127$ Gaussian-period subring for $p_{61}$). | `[Mechanized]` `gl_pow2_phi_rlwe_projection`, `gl8_pow2_cyclotomic_four_public_roots` |
| **Ultraflat Real Littlewood Polynomials (`F076`) as NTRU Secrets** | **Gentry–Szydlo Autocorrelation Key Leak**: $\|f(e^{i\theta})\| = (1\pm\varepsilon)\sqrt{N} \implies f(X)f(X^{-1}) = N + o(N)$, so NTRU public key $h = g/f \pmod q$ leaks $N \cdot h(X)h(X^{-1}) \approx g(X)g(X^{-1}) \pmod q$ directly. | Never use ultraflat polynomials as NTRU secrets; safe only as **public $\{\pm 1\}^N$ blinding/preconditioning multipliers** ($\kappa \to 1$). | `[Mechanized]` `f076_ultraflat_ntru_autocorrelation_leak`; `spikes/ozaki_subring_matrix_boot_spike.py` (Suite 4) |

---

## 4. Repository structure

- `crates/dark-pouw/`: Dark-PoUW (seeded subring-RLWE at `N = 2,304` with 6 RNS planes, `p61` RLWE at
  `N = 4,608`, compact Matrix-LWE with custodian weight hints, prime-plane Ozaki-II mining with tile
  tickets, winning-tile proofs, public Freivalds settlement), C127 `ct x ct` and its Vulkan datapath,
  the Vulkan miner, the three-process Bonsai layer-0 binary and the custodian daemon.
- `crates/dark-nonlin/`: 3-custodian `RMSNorm`, DPF/DCF spline `SiLU`, Beaver products and rescaling on
  additive `Fp61` shares. The in-process layer the Qwen driver measures is semi-honest with a
  trusted dealer (`vec_spline3pc`); `dpf_dkg3` is the dealer-free spline path.
- `crates/dark-fhe-active/`: the actively secure threshold Matrix-LWE harness and bench.
- `crates/dark-pcg-custody/`: silent sparse Ring-LPN / GGM correlation generation and revocable
  secret-shared template custody for three custodians.
- `benches/`: Rust kernel and Dark-GDN system benchmarks, and the Qwen3.5 continual-memory epoch.
- `validation/`: the Dark-GDN scaling and custody harness, the lattice estimators, and
  `validation/results/`, the archived measurements every `[Measured]` tag points at.
- `lean/`: Lean 4 (`leanprover/lean4:v4.36.0`) proofs of the algebra, rounding, Dark-PoUW arithmetic,
  authenticated shares, verified gates, active FHE, concrete lattice security and the cryptanalytic
  falsifiers, plus the RTL reducer: about 1,000 `theorem`/`lemma` declarations, 199 of them with their
  axiom footprint pinned by `#guard_msgs` in `AuditAxioms.lean`, no `sorry`.
- `lean-real/`: statements over the reals that need Mathlib (`HfhssReal`), built on `lean/`.
- `spikes/`: Python analytical models and falsifier suites (`python3 spikes/<script>.py`). Their figures are
  `[Modeled]`, except the lattice estimates, which are tied to the Rust samplers.
- `rtl/`: `p61` systolic RTL with a Verilator testbench, a Yosys structural check and a lazy-MAC guard
  mutation check; logs in `validation/results/` (`tb_p61_pe.log`, `rtl_synth_check.log`,
  `rtl_tile_fanout.log`, `rtl_guard_mutants.log`).
- `paper/`, `paper2/`, `paper-dark-pouw/`: Typst manuscripts (TM-HSS / Dark-GDN custody; Gaussian-period
  Ozaki-II matrix FHE and Riesel-61 systolic silicon; Dark-PoUW).
- `docs/`: a static page with test vectors and a JavaScript verifier.
- `notes/`: one note per construction or measurement. Section 1 links the measured ones and section 1a
  the modeled designs. The rest: [`gate-closure-audit.md`](notes/gate-closure-audit.md),
  [`theorem-chain.md`](notes/theorem-chain.md),
  [`qwen35-real-continual-benchmark.md`](notes/qwen35-real-continual-benchmark.md),
  [`scaling-and-custody-validation.md`](notes/scaling-and-custody-validation.md),
  [`benchmarks-and-rtl-synthesis.md`](notes/benchmarks-and-rtl-synthesis.md),
  [`crosspollinated-ozaki-subring-matrix-fhe.md`](notes/crosspollinated-ozaki-subring-matrix-fhe.md),
  [`openai-math-frontier-evaluation.md`](notes/openai-math-frontier-evaluation.md) (falsifiers of
  results from the 2026 `openai/math` papers).
