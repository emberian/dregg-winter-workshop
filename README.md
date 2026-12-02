# hfhss

**Fully homomorphic encryption, matrix homomorphic secret sharing and three-custodian protocols
for private AI. The target is end-to-end verification.**

`hfhss` runs model inference and adaptation on data that no single party sees. Activations are
encrypted under lattice keys held by three custodians, matrix products are mined on ciphertext,
and nonlinear layers run on secret shares. Lean proves the algebra and the protocol checks. The
target is FHE at datapath rate on int8 matrix units (GPU integer dot products today), with every
step from encrypted input to settled output covered by a machine-checked statement.

Tags on figures: `[Measured]` is backed by a result file under `validation/results/`.
`[Modeled]` comes from a `spikes/` script or a roofline, with nothing run. `[Mechanized]` names a
Lean statement in `lean/Hfhss/` or `lean-real/`.

---

## 1. What is built and measured

- **Dark inference of `Ternary Bonsai 2.5 27B` on a GPU.** Every ternary matmul of all 64 layers
  and the LM head runs under Dark-PoUW. Activations are encrypted under a three-custodian compact
  Matrix-LWE key, and a Vulkan kernel on an RX 6750 XT mines the products on ciphertext residues.
  Decoding uses MTP speculation, in a llama.cpp hook checked against vectors this crate writes.
  All parties run in one process. `[Measured]`
  [`notes/bonsai27b-mtp-dark-gpu.md`](notes/bonsai27b-mtp-dark-gpu.md),
  [`notes/vulkan-dark-pouw-rx6750xt.md`](notes/vulkan-dark-pouw-rx6750xt.md).
- **Bonsai 27B layer 0 on three custodian processes, malicious security.** Security is with abort
  against one actively malicious custodian. In the default two-plane (`Zm = F_p61 x F_m61`) path,
  wires are MAC'd in both planes (`RHOS` pair-seeded masked client input, zero-`Delta`-leak `MAC2`
  output authentication), truncations use wrap-free pair-seeded `trunc_rns` (`80 B/elem`, no
  dealer), splines use guard-bucket-verified `spline_v2` (aborting out-of-window inputs in zero
  extra rounds, test `spline_v2_aborts_on_out_of_window_inputs_tooth`), wide-range `rsqrt` uses a
  two-stage dual-output `spline_v2` exponent seed + 2 Newton steps (`rsqrt_exp_zm`), `mul`/`square`
  fold the dealer handover into one online round, and `gdn_forward_sub` solves `(I + L) Delta = bv`
  by divide-and-conquer parallel-prefix block inversion (`21` rounds at `T = 48` vs `99`
  sequential). `[Measured]` on a 32-core AMD EPYC-Milan host (`-C target-cpu=native`), 48 tokens,
  8 threads per custodian (`bonsai27b_3proc_rns_lowround_epyc_milan.json`):
  - Rotating dealer: `64.8 s` loopback wall (`64.3 s` online), `3.19 GB` online / `2.60 GB`
    offline across all custodians, **`179` rounds** (`8.95 s` WAN RTT at `50 ms/round`, down from
    `464` rounds in earlier batched RNS and `1,349` rounds in `--trunc-bits`), `cos = 0.9999992`.
  - `--dealer-free` (two-plane `trunc_rns` + PCG `pcg_corr_r` / `poly_check2` / `batch_zero2` with
    rotating `spline_v2` key helper): `91.3 s` loopback wall (`90.8 s` online, down from `312 s`
    in `--trunc-bits --dealer-free`), `3.96 GB` online, `203` rounds (`10.15 s` at `50 ms/round`),
    `cos = 0.9999992`.
  - Private LoRA (`--lora-bench`, cached static adapter shares `cache_right_r` + 1-round
    `matmul_cached_right_r`, `RHOS` + `MAC2`): `20.4 ms` online (`0.49 MB`, `5` rounds / `250 ms`
    at `50 ms/round`) at `T = 1, K = 3584, r = 32, N = 1024`, and `62.2 ms` online (`2.36 MB`, `5`
    rounds, `0` adapter bytes moved online) at Bonsai MLP width `T = 1, K = 17408, r = 32, N = 5120`.
  - `--trunc-bits` retains the single-plane `Fp61` bit-dealt path (Rust test
    `selective_failure_tooth`; Lean `bit_check_residual`, `bit_check_bit_independent` in
    `lean/Hfhss/BitTruncation.lean`). Still open: `--trunc-bits --dealer-free` splines use the old
    dual check and keep that leak; Mode B can leak about one bit through a data-dependent abort;
    and on a value in a range check's slack zone a corrupt dealer can still move the threshold
    ([`notes/bonsai27b-3proc-malicious.md`](notes/bonsai27b-3proc-malicious.md)).
  - Other modes: Mode B outsources `out_proj` to an actively secure threshold Matrix-LWE side
    (`crates/dark-fhe-active`), and `--mode s` keeps the weights secret as 2-of-3 replicated shares
    with one batched Freivalds check (only 96 gate scalars stay public).
  - Companion nonlinear daemon (`dark_custodiand`, `DNL4` two-plane `Zm` default): `rms_norm` in
    `28` rounds (`1.40 s` WAN@50ms, down from `581` rounds), `rms_scale` in `26` rounds, and
    `soft_max` in `26` rounds (down from `406` rounds), passing 7/7 ops and 14/14 tamper teeth.

  [`notes/bonsai27b-3proc-malicious.md`](notes/bonsai27b-3proc-malicious.md),
  [`notes/dealer-free-3custodian.md`](notes/dealer-free-3custodian.md),
  [`notes/fhe-active-3custodian.md`](notes/fhe-active-3custodian.md),
  [`notes/rss-weights.md`](notes/rss-weights.md).
- **LPN-masked delegation** (`crates/dark-pouw/src/lpn_mask.rs`). The matmul mask uses LPN with
  exact sparse-noise cancellation instead of Matrix-LWE. On the same box, weights and threads as
  the five-plane Matrix-LWE path (EPYC-Milan, 16 threads, `701764d`), the miner's work is
  4.7-6.4x smaller, online latency excluding settlement is 6-10x smaller, and the output is exact `[Measured]` (`lpn_delegate_bench_epyc_milan.json`,
  [`notes/explore-dark-inference.md`](notes/explore-dark-inference.md)).
- **Attention and Gated-DeltaNet decode on three custodians** (`dark_attention_3proc`). Attention
  over a replicated KV cache, with each row's maximum taken by verified ReLU splines, and chunked
  Gated-DeltaNet decode whose traffic does not grow with context, running on two-plane `Zm`
  (`trunc_rns` + `spline_v2` + 2-step `rsqrt_exp_zm`) with malicious security with abort.
  `[Measured]` on a 32-core AMD EPYC-Milan host (`bonsai27b_3proc_rns_lowround_epyc_milan.json`):
  attention at 8,192 cached keys in `8.19 s` (down from `37 s` in `Fp61`), with at most `19.4 MB`
  of online sends per custodian (down from `306 MB`), `109` rounds (`5.45 s` WAN@50ms), max error
  `6.08e-6`; Gated-DeltaNet at Qwen3.5's shape (`H = 16, d = 128, C = 64`), `1.57 MB` of online
  sends per token per layer amortized over 96 tokens (`42.0 MB` chunk end, down from `29.6 MB`/tok
  and `0.8 GB` chunk end in `Fp61`), `92.2 ms/tok`, `42.3` rounds/tok, max error `3.90e-5`. Lean
  proves the exp and gate table-input bounds given norm and RoPE-coefficient bounds it does not
  prove (`score_in_table`, `projection_in_table`), and that the chunked formulas equal the
  recurrence in exact ring arithmetic (`state_unrolled`, `u_unrolled`); fixed-point rounding is
  outside both.
  [`notes/dark-attention.md`](notes/dark-attention.md).
- **C127 `ct x ct` and private LoRA.** Gentry–Lee style encrypted matrix products over the
  Gaussian-period subring `C_127^(7)`, with hybrid key switching and a Galois trace. They carry a
  client's encrypted rank-32 LoRA adapter during `Qwen3.5-0.8B-Base` generation. The server side
  runs on the RX 6750 XT, bit-identical to the CPU. `[Measured]`
  [`notes/c127-ctct-private-lora.md`](notes/c127-ctct-private-lora.md),
  [`notes/gpu-fhe-rx6750xt.md`](notes/gpu-fhe-rx6750xt.md),
  [`notes/tier2-private-lora-protocol.md`](notes/tier2-private-lora-protocol.md).
- **Real-model Dark-PoUW, one layer.** The layer-0 SwiGLU MLP of `Qwen3.5-0.8B-Base` (40 real
  tokens) and of `Bonsai 27B`, with public Freivalds settlement and weight binding. This is a
  single-process simulation of three semi-honest custodians with a trusted dealer. Every other
  layer runs in cleartext `f32`, and the Bonsai run does not execute the layer-0 mixer.
  `[Measured]`
  [`notes/dark-pouw-real-qwen35-e2e.md`](notes/dark-pouw-real-qwen35-e2e.md),
  [`notes/bonsai27b-ternary-dark-pouw-benchmark.md`](notes/bonsai27b-ternary-dark-pouw-benchmark.md),
  [`notes/stacked-cheater-weight-binding.md`](notes/stacked-cheater-weight-binding.md).

[`notes/gate-closure-audit.md`](notes/gate-closure-audit.md) records which review gates are closed,
by which commit and negative test. [`notes/theorem-chain.md`](notes/theorem-chain.md) records how
the Lean statements compose with dsig-v2's.

## 1a. Designs not yet built

These are modeled. Each names what would make it real.

- **Gentry–Lee matrix FHE at datapath rate.** The int8 dot-product GEMM of the C127 pass already
  runs on the RX 6750 XT (section 1). Not run: the `Tr_Z`-packed diagonal schedule with Ozaki-II
  CRT and hoisted key switching, and any TPU-class matrix unit; those are a roofline. Target: that
  schedule on our GPU, measured against our own CPU and earlier versions.
  [`notes/tpu-mxu-matrix-fhe-datapath.md`](notes/tpu-mxu-matrix-fhe-datapath.md)
- **Traced-axis bivariate matrix HSS (`TM-HSS`) and the Dark-GDN epoch.** `C_{127}^{(7)}` at
  `N_sec = 4,608`, the reversed-column `M1` readout, carry-extracted rounding (2026/1058). The
  Gated-DeltaNet decode now runs on three processes with archived results (section 1), on secret
  shares rather than TM-HSS. Target: a Symphony/WHIR epoch proof from Lean-authored constraints.
  [`notes/high-speed-hss-ahmac-and-hybrid-fhe.md`](notes/high-speed-hss-ahmac-and-hybrid-fhe.md),
  [`notes/crosspollinated-dark-matrix-hss-vfhe.md`](notes/crosspollinated-dark-matrix-hss-vfhe.md)
- **Epoch-folded Symphony.** Commit-and-open Ajtai folding (2025/1905) over `Φ_81 mod p61`,
  epoch-wide `D1b` LogUp, `B61Ext5`. Lean has pieces: the `Φ_81` monomial lookup,
  `B61Ext5` irreducibility (`x5_x_5_irreducible_fp61`) and the forgery it must exclude. The
  LogUp's bound, `Φ_81` irreducibility and the prover are spike or note only.
  [`notes/algebraic-substrates-and-vfhe-folding.md`](notes/algebraic-substrates-and-vfhe-folding.md)
- **Routing-first systolic hardware.** A 122-bit wire-concatenation `p61` reducer with no
  multipliers, on a nearest-neighbour PE torus. `rtl/` has the RTL, a Yosys structural check and
  a mutation check of the lazy-MAC guard; `paper2/` has the manuscript.
  [`notes/routing-first-asic-fpga-architecture.md`](notes/routing-first-asic-fpga-architecture.md)

---

## 2. The algebra

### A. One prime, three uses: $p_{61} = 2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1$

1. **Wire reduction without multipliers.** Since $127 \cdot 2^{54} \equiv -1 \pmod{p_{61}}$ and
   $2^{61} \equiv 2^{54} - 1$, a 122-bit product reduces by two non-overlapping wire
   concatenations over 11-bit suffix sums. `rtl/synth_check.ys` asserts `0` `$mul` cells. A
   `68`-bit accumulator guard band allows `128` lazy MACs before reduction.
2. **A Gaussian-period subring for matrix FHE.** Since $4 \mid 2^{54}$ and $127 \mid p_{61} - 1$,
   $\mathbb{F}_{p_{61}}$ contains $I = \sqrt{-1}$ (`0x1f3c9519fc8bc162`) and a primitive 127th root
   of unity (`0x1215bd67366f1ee6`). The index-7 fixed subring $\mathbb{Z}[\zeta_{127}]^H$ has degree
   18. At $N_{\mathrm{RLWE}} = 9{,}216$ it gives `36` integer $256\times 256$ matrix lanes
   `[Modeled]`; no code instantiates that parameter set. The implemented rings are `18` lanes at
   $N = 4{,}608$ (`crates/dark-pouw/src/ring_fhe.rs`) and $N = 2{,}304$
   (`crates/dark-pouw/src/subring_ct_pt.rs`). An `18×18` circulant replaces the prime-127 Rader
   FFT.
3. **A quintic challenge field.** Since $p_{61} \equiv 4 \pmod 5$ and $p_{61} \equiv 2 \pmod 9$,
   $x \mapsto x^3$ and $x \mapsto x^5$ are permutations of $\mathbb{F}_{p_{61}}$ and
   $\mathbb{F}_{p_{61}^5}$. `B61Ext5 = GF(p61)[X]/(X^5 - X - 5)` is irreducible
   (`|E| ≈ 2^304.94`) and reduces by shifts and adds (`X^5 = X + 5`).
   $\Phi_{81}(X) = X^{54} + X^{27} + 1$ is irreducible over $\mathbb{F}_{p_{61}}$, which one-shot
   Symphony folding uses; a spike script checks this, and a Lean statement is open. Another prime,
   `17665 · 2^46 + 1`, has $X^5 - 2$ irreducible, a 4-multiplication diagonal Frobenius, full
   3-adic inertia and invertible $x^3$ `[Modeled]`.

### B. Traced-axis bivariate matrix HSS (`TM-HSS`) and the reversed-column readout (`M1`)

- Over $R'_q = \mathcal{O}_{W,q}[X, Y]/(X^n+1, Y^{n_Y}+1)$ with
  $\gcd(2n_Y, \mathrm{cond}(\mathcal{O}_W)) = 1$ (e.g. $C_{127}^{(7)}$ at $N_{\mathrm{sec}} = 4,608$),
  the trace contraction
  $(u \circledast v)(X, Y) = \frac{1}{n_Y}\operatorname{Tr}_Z(u(X, Z)\,v(Y^{-1}, Z^{-1}))$ is the
  plain $\mathbb{Z}_q$ product $UV^\top$. A secret on the first axis fails: $s(X)$ and $s(Y^{-1})$
  do not match (`first_axis_hss_counterexample`). A secret on the traced second axis works:
  $$((s(Y)\,u) \circledast v) \;=\; u \circledast (s(Y^{-1})\,v)$$
  in $R'_q$. `[Mechanized]` `traced_axis_hss_commutes` states the integer form of this trace identity
  for `n × n` matrices; the counterexample is at `n = 2`. This gives non-interactive
  matrix HSS with ternary secrets, no NTTs and no `Switch_big` keys; the transpose
  $X \leftrightarrow Y$ is a pointer swap.
- In $R_q = \mathbb{Z}_q[X]/(X^N+1)$, the reversed-column layout
  $\widehat{E}_W(X) = \sum_{i,j} W_{i,j} X^{(i+1)d - j}$ lets the forward readout $Wx$ and the
  transpose readout $W^\top q$ read the same secret share in one `HSS.Mult`. Rank-1 updates
  $P_{\beta k}(X) P_u(X) = \widehat{E}_{\beta k u^\top}(X)$ land on the grid with no garbage
  coefficients.

### C. Reverse-time adjoint epoch verification

For linear fast-weight recurrences $S_t = \alpha_t S_{t-1} + \beta_t k_t u_t^\top$ (a `d × d`
state per head), commit only the boundary matrices $(S_0, S_T)$ and the per-step $d$-vectors
$(k_t, u_t, q_t, y_t)$. A backward $O(T d)$ adjoint scan $A_{t-1} = \alpha_t A_t + M_t$ reduces all
$T$ readout and transition checks $\sum_{t=1}^T \langle S_t, M_t \rangle$ to
$\langle S_0, A_0 \rangle + \sum_{t=1}^T \beta_t (k_t^\top A_{t-1}) u_t$. No intermediate
$d\times d$ matrix enters the witness; the witness is $2d^2 + 4Td$ scalars instead of $T$ matrices of $d^2$ `[Modeled]`.

---

## 3. Falsifiers of published constructions

We read published constructions as specifications to test. Each row is checked in Python, Lean or both. `[Simulated]` means a spike script ran the attack on toy or stated parameters.

| Construction | What fails | What `hfhss` does instead | Backing |
|---|---|---|---|
| 3-custodian local rounding (`BKS` / `2026/485` lift) | Falsifier R1: 3-party local rounding fails on about `1/4` of coefficients however large $\Delta/B$ is, from the uniform mod-$q$ wrap of shares; a whole ring of $n = 8192$ fails with probability $1 - 2^{-3400}$. | A divisible modulus `q = Δ · t` with one-round carry extraction (`2026/1058`): when each share is below `Δ · t`, the carry is at most 2 and the opened value is $\lfloor x/\Delta \rfloor$ mod `t`. | `[Simulated]` `spikes/matrix_hss_rounding_proto.py` (rate in `[0.22, 0.28]`); `[Mechanized]` `damgard_divisible_modulus_carry_rounding` (carry `≤ 2`, exact quotient mod `t`) |
| Static-`evk` distributed rounding (`2026/485`) | Falsifier R2: a corrupt custodian knows its share remainder, and even zero-error steps near $\pm\Delta/2$ reveal half-spaces on the `evk` noise (toy simulation: `661` observations recover one bounded noise scalar at $\Delta = 256$; `88` chosen queries recover a constructed 16-dimensional ternary secret, assuming outputs are seen without a MAC or proof check first). Four apparent errata in `2026/485`. | Exact carry extraction removes the conditioning on the remainder. | `[Mechanized]` `zero_error_halfspace_leakage` (the zero-error condition), `okdm_2026_485_sign_erratum` (one erratum); step and query counts `[Simulated]`; the other errata are in the note |
| Galois-ring foldable PCS (`2025/1767`) with $\mathbb{Z}_{2^{64}}$ subrings | Def. 10 sets $T'_i = -T_i$, so $T_i - T'_i = 2T_i$ is not invertible mod $2^{64}$. Wrapping `u64` breaks BFV `ct×ct` rescaling (`a = 2^33`, `b = 2^32`). After a Teichmüller repair and `2^4`-ary WHIR, the model prices the Galois ring at `64.6×` more prover `u64` multiplications (`193.7×` on the `u128` row) and `16.4×–32.4×` larger proofs than our `p61 + B61Ext5`, at $n = 2^{20}$ `[Modeled]`. | Twist $T'_i = \zeta T_i$; `p61 + B61Ext5` for `vFHE`; $\mathbb{Z}_{2^{64}}$ kept for LWR `ct×pt` and VOLE-ZK. | `[Mechanized]` `wu2025_char2_bug_and_teichmuller_fix` (non-invertibility mod $2^{64}$ and one degree-2 unit), `hole_b_u64_wrap_counterexample`; ratios `[Modeled]` `price_gr_subring_vs_p61(20)` in `spikes/subring_and_epoch_vfhe_pricing.py` |
| Symphony (`2025/1905`) approximate range proof on BFV rescaling | Hole B: the extracted norm bound exceeds $2^w$ enough that a prover forges $y' = y - 1$ by absorbing $+Q$ into slack digits. | An epoch-wide `D1b` LogUp with exact digits (designed, not built). | `[Mechanized]` `symphony_approx_slack_forgery` (a three-digit witness that keeps the rescale identity, for $w$-bit digits, $Q < 2^{3w}$ and $B' \ge 2 \cdot 2^w$; not an acceptance proof against a verifier); the LogUp's parameters are in the note |
| Power-of-two $\Phi_{2^k}(W)$ in Gentry–Lee matrix FHE | $\gcd(4n, 2^k) \ne 1$ factors $W^{2^{k-1}} + 1$ publicly, splitting the RLWE instance into smaller independent ones (`<15`-bit each at the note's parameters). | Odd conductors: $p = 17$, $51$, or the $p = 127$ Gaussian-period subring. | `[Mechanized]` `gl8_pow2_cyclotomic_four_public_roots`, `gl_pow2_phi_rlwe_projection` (the projection in the toy ring `R_8`); bit sizes in `notes/tpu-mxu-matrix-fhe-datapath.md` |
| Ultraflat Littlewood polynomials (`F076`) as NTRU secrets | If $f f(X^{-1}) = N + \delta$, then $N h h(X^{-1}) \equiv g g(X^{-1}) - \delta h h(X^{-1})$; for an exactly flat $f$ ($\delta = 0$) this discloses $g g(X^{-1})$, a Gentry–Szydlo leak. For $\delta \ne 0$ only a toy experiment with low-defect $f$ and $g$ recovers it. | Use them only as public blinding multipliers. | `[Mechanized]` `f076_ultraflat_ntru_autocorrelation_leak` (the congruence, given $f f(X^{-1}) = N + \delta$); `spikes/ozaki_subring_matrix_boot_spike.py` (Suite 4) |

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
  falsifiers, plus the RTL reducer: about 1,750 theorems and over 200 `#guard_msgs` axiom-footprint pins
  in `AuditAxioms.lean`.
- `lean-real/`: statements over the reals that need Mathlib (`HfhssReal`), built on `lean/`.
- `spikes/`: Python analytical models and falsifier suites (`python3 spikes/<script>.py`), and one
  Rust package (`spikes/fhe_native/xorand_ddlgn`). Their figures are
  `[Modeled]`, except the lattice estimates, which are tied to the Rust samplers.
- `rtl/`: `p61` systolic RTL with a Verilator testbench, a Yosys structural check and a lazy-MAC guard
  mutation check; logs in `validation/results/` (`tb_p61_pe.log`, `rtl_synth_check.log`,
  `rtl_tile_fanout.log`, `rtl_guard_mutants.log`).
- `paper/`, `paper2/`, `paper-dark-pouw/`: Typst manuscripts (TM-HSS / Dark-GDN custody; Gaussian-period
  Ozaki-II matrix FHE and Riesel-61 systolic silicon; Dark-PoUW).
- `docs/`: a static page with test vectors and a JavaScript verifier, plus
  [`docs/SECURITY_MODEL.md`](docs/SECURITY_MODEL.md) (`IND-CPA^D` / active CCA defenses,
  `Standard128` vs. `Everyday80`, sequence-length metadata padding recommendations, and the
  honest 3-custodian `ErasureReceipt` & `BonsaiAuditReceipt` threat models).
- `notes/`: one note per construction or measurement. Section 1 links the measured ones and section 1a
  the modeled designs. The rest: [`gate-closure-audit.md`](notes/gate-closure-audit.md),
  [`theorem-chain.md`](notes/theorem-chain.md),
  [`qwen35-real-continual-benchmark.md`](notes/qwen35-real-continual-benchmark.md),
  [`scaling-and-custody-validation.md`](notes/scaling-and-custody-validation.md),
  [`benchmarks-and-rtl-synthesis.md`](notes/benchmarks-and-rtl-synthesis.md),
  [`crosspollinated-ozaki-subring-matrix-fhe.md`](notes/crosspollinated-ozaki-subring-matrix-fhe.md),
  [`openai-math-frontier-evaluation.md`](notes/openai-math-frontier-evaluation.md) (falsifiers of
  results from the 2026 `openai/math` papers).
