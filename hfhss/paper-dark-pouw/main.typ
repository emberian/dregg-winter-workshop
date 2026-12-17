#set page(paper: "us-letter", margin: (x: 0.65in, y: 0.68in), columns: 2, numbering: "1")
#set text(font: "New Computer Modern", size: 9.3pt)
#set par(justify: true, leading: 0.44em)
#set heading(numbering: "1.1")
#set math.equation(numbering: none)
#show heading: set text(hyphenate: false)
#show heading: set par(justify: false)
#show heading: it => { show raw: set text(size: 0.92em); it }
#show math.equation: set text(size: 8.5pt)
#set figure(gap: 6pt)
#show heading: set block(above: 0.96em, below: 0.44em)
#show raw: it => {
  let s = it.text.replace("_", "_\u{200b}")
  let s2 = if it.text.len() > 20 {
    s.replace(regex("([a-z0-9])([A-Z])"), m => m.captures.at(0) + "\u{200b}" + m.captures.at(1))
  } else {
    s
  }
  let s3 = s2.replace(regex("([a-f0-9]{16})"), m => m.captures.at(0) + "\u{200b}")
  text(font: ("DejaVu Sans Mono", "Menlo"), size: 7.1pt, hyphenate: false, s3)
}

#let tbl(cols, ..cells) = {
  set par(justify: false)
  text(size: 7.2pt, table(
    columns: cols,
    inset: (x: 2.7pt, y: 2.8pt),
    stroke: none,
    table.hline(stroke: 0.6pt),
    ..cells.pos(),
    table.hline(stroke: 0.6pt),
  ))
}
#let panel(body) = rect(width: 100%, inset: 5.8pt, stroke: 0.5pt + luma(110), radius: 2pt, body)

#let stmt(kind, name, body, src: none, accent: luma(70), bg: luma(246)) = block(
  width: 100%, inset: (x: 6.2pt, y: 4.6pt), above: 0.72em, below: 0.72em,
  stroke: (left: 1.5pt + accent), fill: bg, breakable: true,
)[
  *#kind#if name != none [ (#name)].* #body
  #if src != none {
    v(-0.20em)
    align(right, text(size: 6.7pt, fill: luma(55))[#src])
  }
]
#let theorem(name, body, src: none) = stmt("Theorem", name, body, src: src)
#let lemma(name, body, src: none) = stmt("Lemma", name, body, src: src)
#let definition(name, body, src: none) = stmt("Definition", name, body, src: src)
#let invariant_box(name, body, src: none) = stmt("Invariant", name, body, src: src, accent: rgb("#0f766e"), bg: rgb("#f2fbf9"))
#let counterexample(name, body, src: none) = stmt("Counterexample", name, body, src: src, accent: rgb("#991b1b"), bg: rgb("#fdf4f4"))

#let GL = math.op("GL")
#let GF = math.op("GF")
#let CRT = math.op("CRT")
#let Pr = math.op("Pr")

#place(top + center, float: true, scope: "parent", clearance: 11pt)[
  #align(center)[
    #set par(justify: false)
    #set text(hyphenate: false)
    #text(size: 14.4pt, weight: "bold")[Dark Proofs of Useful Work: Full-Width Encrypted `PTQ1_0` GPU Mining, Single-Plane `M31` `LPN-PoUW`, MPC Rounding, and Solana Dispute Receipts]
    #v(5pt)
    #text(size: 10.5pt)[Ember Arlynx]
    #v(2pt)
    #text(size: 8.2pt, fill: luma(60))[`ember@lunar.town`]
  ]
  #v(6pt)
  #block(inset: (x: 10pt))[
    #set par(justify: true, leading: 0.42em)
    *Abstract.* Permissionless Proof-of-Useful-Work (`PoUW`) faces an acute usefulness-and-privacy barrier. Empirically, Basu's 2026 audit of Pearl's `24 EH/s` (`~320,000` GPU) `cuPOW` mainnet measured *`0%` real AI inference* (`Value Destruction Ratio = 1.0`) because `10–30%` serving friction pushed rational miners to self-mine synthetic Gaussian seeds [Bas26]. Theoretically, Pass's duplex game (`Bitconia` / `Fortessia` / `Duplexia`) [Pas26] proves useful mining survives iff external fees exceed miner overhead, while Komargodski and Weinstein (`KW25`) [KW25] reduce fine-grained PoUW to noisy tiled matrix multiplication over finite fields—leaving inputs in cleartext, omitting per-tile hash costs, and exposing a cache-asymmetric zero-weight attack ($M_(i,ell,j) = H_(i,ell) F_(R,j)$). We present the Dec 2 *`Dark-PoUW`* architecture across `Ternary Bonsai 2.5 27B` (`5120 × 34816` `gate|up`, `17408 × 5120` `down`, 64 layers + LM head), implemented in Rust (`crates/dark-pouw`, `crates/dark-pcg-custody`), Vulkan/Metal compute (`dpw_mine.comp`, `lpn_pouw.comp`, 30-bit FHE shaders), a `llama.cpp` hook (`llama-dark-pouw`), and a zero-dependency browser verifier (`docs/verifier.js`), with kernel-checked Lean 4 core modules and a Mathlib companion. Every figure carries a provenance tag: `[Measured: <file>]`, `[AOT Compiled: <file>]`, `[Reported]`, `[Mechanized]`, or `[Modeled]`. First, *`PTQ1_0`-native weight binding* (`f423387`, `c4a6de745`) opens one plane-independent `128×128` `PTQ1_0` block (`4,160 B` at `5120×34816`, `0 B` dense randomizer bloat) and enforces full rank `>= 127`, all `12` off-diagonal `32×32` ranks `>= 24`, and `16×16` Kronecker unfolding rank `>= 12`. A miner-chosen signed Hadamard transform can pass these rank screens, so the registered model root must be attested by governance. Second, branchless aligned Keccak absorb, 2-half CPU/GPU overlap, GPU quotient lifting (`dpw_lift.comp`), scalarized zero-spill settlement probes (`dpw_settle_probe.comp`), GPU-native hint precomputation (`20.65 ms` on a `512×256` M2 Max test tensor `[Reported]`), deterministic Cauchy–Schwarz activation bounds (retiring the `bern_m` heuristic), and opt-in `Everyday80` (`DPW_SECURITY=80`: `4pl D=1216`, `5pl D=1536`, `6pl D=1792`; Lean-certified `>= 90.2b` cl / `>= 80.5b` qu at quantum sieving exponent `0.265`, and at `0.257` `>= 80.9b` for `5pl` only) push single-plane RX 6750 XT mining to `11.80 TOPS` (`61.87 ms` vs. stock `ggml` Vulkan `66.26 ms` at `T=2048`) and cut full 64-layer `Standard128` MTP (`DPW_SETTLE=1`, `3,627/3,627` matmuls settled pre-decrypt) `2.08×` from `27.44` to *`13.19 s/tok`* (`85308ff2f`, `e69f5a23f`). Third, *single-plane exact `M31` `LPN-PoUW`* (`8f1db90`, `e4b66d2`) fuses sparse-LPN masking with `GL_128(GF(M_31))` GPU mining (`9.92×` online speedup on RX 6750 XT, `max c_eff = 1.0031`, deterministic 1-pass `(job_id, miner_pk)` + HRW sharding + EIP-1559 burned `f_base` wash-dominance, `[Measured: dark_pouw_gpu_chain_and_lpn.json]`). Fourth, the default two-plane extension MACs protect a 64-layer Bonsai run across three custodian processes. The one-token output matched the independent greedy reference and passed the client MAC check (`[Measured: docs/vectors/bonsai_full64_ext2.json]`). Fifth, hybrid open-base `Dark-PoUW` + encrypted Private LoRA (`59012f3`, `bf8cf46`) accelerates zero-trust 30-bit Matrix-FHE LoRA `3.02×`/`5.21×` at `Everyday80` (`n=256`, Lean-certified `>= 95.0b/83.2b`) (`[Measured: dark_bonsai_80b_and_finetune.json]`). Cached LoRA separately uses the two-plane Beaver protocol over three in-process socket roles. Finally, `BonsaiAuditReceipt` (`pouw_receipt.rs`) bridges session commitments into byte-exact `dreggference` Solana SBF dispute and attestation artifacts (`9,189 B` `DPWT`, `PTJ1` `198 B` job + `1,205 B` `PTC1` cache holding the `1,160 B` `K=5120` single-column `PTQ1_0` opening, and `1,072 B` 3-custodian strict Ed25519-attested `prev_commits`-chained `ErasureReceipt` / `688 B` algebraic core), paired with a three-process Q5 terminal decryption service (`threshold_decrypt.rs`, [ZZLP25]) atop `rns_trunc` + `Ext2(p61) × Ext2(m61)` and a candid threat model (`docs/SECURITY_MODEL.md`).
  ]
]

= Introduction

Converting Nakamoto Proof-of-Work (`PoW`) from useless SHA-256 preimage grinding into dense AI matrix multiplication (`GEMM`) has long promised to turn consensus expenditure into productive compute [BRSV17, KW25]. Four results from 2025–2026 explain why naive PoUW designs fail in both deployment and theory:

1. *Empirical `0%` usefulness collapse (`Pearl` / `cuPOW`, `24 EH/s`).* Basu's 2026 audit of Pearl's `cuPOW` mainnet (`~320,000` GPUs, `8,012` pool workers) measured a *Value Destruction Ratio of `1.00`*—`0%` real AI inference [Bas26]. Because ingesting external customer matrices adds `10–30%` I/O and latency overhead while consensus pays any valid tensor seed equally, miners self-generated clipped Gaussian dummy weights.
2. *Economic phase transitions (`Bitconia` / `Fortessia` / `Duplexia`).* Pass [Pas26] formalizes PoUW as a duplex game: when useful-work overhead exceeds external fee density, rational miners collapse to self-mining (`Bitconia`); Hull and Sattath [HS26] prove PoUW increases total energy use iff compute demand elasticity satisfies $gamma > 1 + R$.
3. *Planted-trapdoor matrices defeat statistical auditing.* Vaikuntanathan and Zamir [VZ25] construct LPN-indistinguishable matrices carrying hidden trapdoors admitting $tilde(O)(n)$ evaluation. Hardness therefore requires post-commitment random masks $(E, F)$ derived after $(A, B)$ are Merkle-committed, paired with structural weight binding.
4. *Confidentiality and `IND-CPA^D` / reaction-oracle barriers.* Enterprise prompt owners cannot hand cleartext activations to anonymous miners, while exposing noisy approximate decryptions (`IND-CPA^D` [LMSS22, CKS26]) or decrypting unverified ciphertexts exposes secret-key recovery oracles.

=== Architecture Overview and Evidence Discipline

We build and evaluate *`Dark-PoUW`* end-to-end on real `Ternary Bonsai 2.5 27B` weights (`5120 × 34816` `gate|up`, `17408 × 5120` `down`, 64 layers + `5120 × 248320` LM head), spanning six integrated subsystems (`hfhss`, `llama-dark-pouw`, and the `dreggference` receipt bridge), with strict provenance tags on every number: `[Measured: <file>]` (archived JSON under `validation/results/`), `[AOT Compiled: <file>]` (deviceless Google `libtpu` compiler output, not physical TPU wall-clock), `[Reported]` (logged hardware run without archived JSON), `[Mechanized]` (Lean `4.36.0`, zero custom axioms / zero `sorryAx`), and `[Modeled]`.

#figure(
  tbl(
    (1.26fr, 0.62fr, 0.74fr, 0.76fr, 0.80fr, 0.92fr),
    [*System / Paradigm*], [*Private Inputs*], [*Native `PTQ1_0` GPU*], [*Trapdoor & Stk-$H$ Safe*], [*`IND-CPA^D` Safe*], [*Nonlinear Layers*], table.hline(),
    [Ball et al. (`Worst->Avg`) [BRSV17]], [No], [No], [Yes], [N/A], [Cleartext],
    [`Pearl` / `cuPOW` Mainnet [Bas26]], [No], [No], [No (self-seed)], [N/A], [None (`0%` AI)],
    [Cleartext `KW25` [KW25]], [No], [No], [No (Stk-$H$)], [N/A], [Cleartext],
    [1D-Slot RLWE + Complaint], [Yes], [No], [Post-commit], [*Broken* (`SK` bit)], [Client ping-pong],
    [*`Dark-PoUW` + `LPN-PoUW`*], [*Yes (`Std128` / `Ev80` / `M31`)*], [*Yes (`11.80 TOPS`)*], [*Yes (`PTQ1_0` + rank, governance-attested root)*], [*Yes (`v2` + CS)*], [*Malicious `Ext2` 3PC*],
  ),
  placement: top,
  caption: [Comparison of Dec 2 `Dark-PoUW` / `LPN-PoUW` against prior PoUW constructions and naive encrypted-inference hybrids.],
) <reltbl>

#figure(
  kind: image, supplement: [Figure],
  placement: top, scope: "parent",
  {
    set text(size: 7.1pt)
    set par(justify: false, leading: 0.36em)
    grid(
      columns: (1.18fr, 1.34fr, 1.26fr),
      gutter: 5pt,
      panel[
        *1. Three Custodians (LWE / LPN & `Ext2` 3PC)* \
        #line(length: 100%, stroke: 0.35pt + luma(150))
        #v(2pt)
        - *Compact-MLWE (`Standard128` & `Everyday80`):* Per-weight 2b packed keys, deterministic Cauchy–Schwarz row bounds, GPU mod-$Q$ hints $U_p = S_p W$. \
        - *Single-Plane Exact `M31` `LPN-PoUW`:* $M_c = H_c L^T + S_c$, zero lattice noise/rounding, pair-coheld probes `<= 2^-123`, `9.92×` online speedup. \
        - *Malicious `Ext2(p61) × Ext2(m61)` 3PC:* `< 2^-121.97` MACs at `16 B/elem`, `RHOS` + `MAC2`, 64-layer Bonsai-27B (one matching token, output MAC passed).
      ],
      panel[
        *2. Permissionless Miner (`dpw_mine` / `lpn_pouw`)* \
        #line(length: 100%, stroke: 0.35pt + luma(150))
        #v(2pt)
        - *`PTQ1_0`-Native Fused K-Loop:* Branchless aligned Keccak absorb hits `11.80 TOPS` (`61.87 ms` vs. stock `ggml` `66.26 ms` at `T=2048` on RX 6750 XT). \
        - *Batched GPU Overlap + Lift + Probes:* `dpw_lift.comp` + zero-spill `dpw_settle_probe.comp` cut full 64L `Standard128` `DPW_SETTLE=1` MTP to `13.19 s/tok` (`2.08×`). \
        - *Anti-Wash Economics:* 1-pass `(job_id, miner_pk)` `sigma` (`eta=0`), HRW sharding, EIP-1559 burned `f_base`, GPU `max c_eff = 1.0031`.
      ],
      panel[
        *3. Settlement & Solana SBF Dispute Bridge* \
        #line(length: 100%, stroke: 0.35pt + luma(150))
        #v(2pt)
        - *Verify-Before-Decrypt & MPC Rounding:* Dual-prime `p61^5 × M61^3` (`<= 2^-183`) issues `Settled`; `threshold_decrypt.rs` implements local socket rounding with `rns_trunc` + `Ext2` (`0` noise residual, [ZZLP25]). \
        - *`BonsaiAuditReceipt` (`pouw_receipt.rs`):* `9,189 B` `DPWT` + `PTJ1` (`198 B`) / `PTC1` (`1,160 B` `K=5120` col) dispute + `1,072 B` Ed25519-attested `ErasureReceipt`. \
        - *Zero Wrapper Theater:* Direct SBF verification of `DPWT`, `PTJ1`/`PTC1` fraud slashing, and `ErasureReceipt` anchored by `Settled` + `Ext2` `MAC2`.
      ],
    )
  },
  caption: [Dec 2 `Dark-PoUW` architecture uniting `PTQ1_0`-native GPU mining (`Standard128` / `Everyday80`), single-plane exact `M31` `LPN-PoUW`, three-process Q5 terminal decryption, hybrid Private LoRA, and Solana SBF dispute receipts.],
) <archfig>

= Cryptographic Substrates: `Standard128` / `Everyday80`, Exact `M31` `LPN-PoUW`, and Private LoRA

A practical confidential PoUW stack separates open-weight workloads (where public `PTQ1_0` weights incur `0 B` upload and block rewards subsidize blind mining) from private-weight/LoRA workloads (where neither party sees both activations and adapters).

== Tier-1 Compact-MLWE: `Standard128` vs. `Everyday80` & Deterministic Cauchy–Schwarz Bounds

For `Ternary Bonsai 2.5 27B`, each projection stores ternary codes $t in {-1, 0, 1}$ in a blockwise $H_1024$ Hadamard basis with FP16 scales per `128`-input group. Each custodian applies the linear rotation $x |-> H_1024 ("signs" dot.o x)$ locally on its share (`signed_fwht_fp61`, zero communication). Integerizing group ratios (`L = 1` pure ternary, `L = 16` 5-plane `Everyday80`, or `L = 127` full 7-bit) yields exact integer weights $W_"int" in [-127, 127]^(K times N)$ with per-column float scales applied post-decryption.

*Dual security tables (`Standard128` default vs. opt-in `Everyday80`, `85308ff2f`).* Under one corrupt custodian ($sigma_s = sqrt(2 slash 3)$, $sigma_e = sqrt(1 slash 2)$, `<= 2^16` rows per independent per-weight 2-bit packed key, minimum over primal uSVP, dual, primal hybrid where certified, and ePrint 2026/2117 probability-ordered dual hybrid; every figure is the lower bound proved in Lean under `lean/Hfhss/ConcreteSecurity/Shipped/`, not the higher point estimate of `spikes/compact_mlwe_lwe_estimate.py`), `Standard128` (`DPW_SECURITY=128`, default) enforces `>= 132.2b` quantum / `>= 148.3b` classical Core-SVP, while opt-in `Everyday80` (`DPW_SECURITY=80`) is sized to `>= 90.2b` classical and `>= 80.5b` quantum at quantum sieving exponent `0.265`. At the tighter `0.257` only the 5-plane row (`D = 1536`; at `D = 1472` its bound was `78.4b` at `0.265`) stays above `80b`, with `>= 80.9b`; the 4- and 6-plane rows are certified at `78.3b` and `78.8b` there:

#figure(
  tbl(
    (0.54fr, 0.62fr, 0.62fr, 0.96fr, 0.62fr, 0.96fr, 0.96fr),
    [*Planes*], [*`log2 Q`*], [*`Std128` `D`*], [*`128b` cl / qu*], [*`Ev80` `D`*], [*`80b` cl / qu / qu `0.257`*], [*`Ev80` Hints/cust*], table.hline(),
    [`4` (`Q_4`)], [`31.65`], [`2560`], [`241.7 / 212.7`], [*`1216`*], [*`90.2 / 80.5 / 78.3`*], [`9.89 GiB` (`L=1`)],
    [`5` (`Q_5`)], [`39.49`], [`2560`], [`186.0 / 164.8`], [*`1536`*], [*`93.1 / 83.2 / 80.9`*], [*`11.86 GiB`* (`L=16`)],
    [`6` (`Q_6`)], [`47.32`], [`2560`], [`148.3 / 132.2`], [*`1792`*], [*`90.5 / 81.0 / 78.8`*], [`13.84 GiB` (`L=127`)],
    [`7` (`Q_7`)], [`55.12`], [`3072`], [`155.9 / 139.1`], [—], [not certified], [—],
  ),
  placement: top,
  caption: [Lean-certified Compact-MLWE Core-SVP lower bounds in bits (rows `planes4`–`planes7`, `ev80Planes4`–`ev80Planes6` of `lean/Hfhss/ConcreteSecurity/Shipped/`; 1 corrupt custodian, `m <= 2^16` rows/key; classical `0.292 beta`, quantum `0.265 beta`, and for `Everyday80` also `0.257 beta`) and 401-weight Bonsai-27B compact `int16` hint RAM per custodian (`Standard128` `L=127` requires `19.78 GiB/cust`; the 5-plane `Everyday80` figure is the `11.37 GiB` measured at `D = 1472` scaled to `D = 1536`). The point estimates of `spikes/compact_mlwe_lwe_estimate.py` are higher; `validation/results/lean_concrete_security_diff.json` lists both.],
) <sec80tbl>

*Deterministic Cauchy–Schwarz sizing (zero `bern_m` heuristic, `e69f5a23f` & `bf8cf46`).* Earlier prototypes applied a probabilistic sub-Gaussian Bernstein bound to activations `X`, which fails when deep-layer activations correlate with weight columns (observed live on `blk.59.ffn_down`). Both `llama-dark-pouw` (`choose_params_3pc_weight`, `cmlwe_row_admissible`) and `crates/dark-pouw/src/private_finetune.rs` (`BaseRoundPlan`) now apply Bernstein tails *strictly to the i.i.d. zero-mean LWE noise `E W`* (`<= 2^-80` per entry / `<= 2^-64` union for `Standard128`; `<= 2^-52` / `<= 2^-36` union for `Everyday80`, mechanized in `HfhssReal/Bernstein.lean`), while enforcing `|X_t dot W_j| <= min(||X_t||_2 ||W_j||_2, ||X_t||_inf ||W_j||_1) <= m_bias` *deterministically* on every row before encryption.

*Per-weight 2-bit keys, GPU-native hints, & verify-before-decrypt settlement.* Each of Bonsai's `401` routed weights owns an independent 2-bit packed ternary key (`4` trits/byte, `8×` smaller than `s + st`, independent `65,536`-row cap). Offline mod-$Q$ custodian hints $U_p = S_p W$ (`int16` + sparse `int32` overflow) are computed directly on VRAM-resident `PTQ1_0` buffers via `gpu_int8_gemm` (`dpw_lift` in `<= 64 MiB` slabs, verified bit-exact against CPU; `20.65 ms` on a `512×256` `Everyday80` `D=1472` Apple M2 Max Metal test tensor `[Reported: llama-dark-pouw-test-cmlwe]`). Before custodians touch any secret share, public `v2` settlement checks $B_c W = Y_c + Q Z_"wrap"$ over $ZZ$ via hard range checks plus Freivalds probes modulo `p61^5 × M61^3` (`<= 2^-182`, `Standard128`) or `2` independent `p61` probes (`<= 2^-121.9`, `Everyday80`) whenever `2 * total_bound < p61`—automatically activating dual-prime `M61` when `2 * total_bound >= p61` (verified against the exact `Q_6 K=17408 L=127` single-prime `p61` overflow witness `Y_c=42918314169254, Z_wrap=13065`). Passing settlement issues a type-level `Settled` / `settled_ct` token, defeating `IND-CPA^D` / active CCA reaction-oracle attacks (`docs/SECURITY_MODEL.md`).

== Single-Plane Exact `M31` `LPN-PoUW`, 1-Pass `sigma`, HRW & Burned `f_base` (`8f1db90`, `e4b66d2`)

Fusing three-custodian sparse-LPN masking over $FF_(M_31)$ ($M_31 = 2^31 - 1$, $n_1 = 1024$, dual floor `<= 2^-130`: $t = 437$ at $K = 5120$, $t = 1681$ at $K = 17408$) with K-slab `GL_128(GF(M_31))` PoUW mining (`crates/dark-pouw/src/lpn_pouw.rs`, `shaders/lpn_pouw.comp`) runs on *one exact prime plane*: eliminating the `5×–7×` Ozaki-II residue multiplier, Garner CRT, quotient lift, 3-party rounding (`0` decryption failure budget, zero lattice noise for `IND-CPA^D`), and per-key sample caps. In Vulkan, Half 1 (`A'_l W_l`) splits `31`-bit residues into `5` unsigned `u7` limbs (`5` signed `v_dot4`s against `PTQ1_0` trits), and Half 2 (`P_l F_(R,j)`) splits both operands into `4` `u8` limbs across `7` Mersenne-wrapped diagonals (`2^31 equiv 1 mod M_31`). Pair-coheld secret probes reject forged outputs before unmasking with error `<= M_31^-4 < 2^-123`, the reference settlement key holds all pair secrets in one process, and `LpnSettleKey` retires on first rejection (`[Mechanized]` `LpnPouw.lean`).

To prevent duplicate-work waste and wash-mining across permissionless GPU pools, commit `e4b66d2` adds: (i) *1-pass deterministic `(job_id, miner_pk)` seed derivation* (`derive_job_miner_sigma`, enforcing `eta = 0`), (ii) *HRW rendezvous sharding* assigning each job a unique primary miner with timeout failover, and (iii) *EIP-1559 burned `f_base` + tip split* with discounted idle fallback, proving strict dominance of honest user jobs over wash-mining (`[Mechanized]` `LpnPouw.lean`, tested by the live consensus-chain integration tests).

== Hybrid Open-Base `Dark-PoUW` + Tier-2 Encrypted Private LoRA (`59012f3`, `a409f31`)

For privately finetuned models $Y = X W_"base" + "scale" dot (X A B)$, `99.2%` of FLOPs lie in public `PTQ1_0` base weights (`Dark-PoUW` or `LPN-PoUW`, settled before decryption) while only `0.8%` lie in the creator's encrypted rank-`32` adapter $(A, B)$ (`crates/dark-pouw/src/private_finetune.rs`):
- *Mode A (Zero-Trust Non-Interactive Matrix-FHE):* Bivariate Gaussian-period RLWE over $C_127^((7))[Y] slash (Y^n + 1)$ (`Chain::rns30`, `30`-bit RNS with unsigned `u7 × i8` `v_dot4` and single-prime `ModDown`, `0` client round-trips). Moving from `Standard128` (`n = 512`, `N = 9,216`, Lean-certified `>= 247.0b cl / 215.6b qu`) to `Everyday80` (`n = 256`, `N = 4,608`, `>= 95.0b cl / 83.2b qu`, three `15`-bit CRT plaintext primes, `26+` bits noise headroom) cuts LWE rows `2×` so `ffn_down` (`K = 17,408`) fits in *1 key* under `C127_SAMPLE_CAP = 2^25` (whereas 54-bit `n = 256` drops to `61.0b` and is rejected).
- *Mode B (Cached-Share 3-Custodian RSS/Beaver LoRA):* Three in-process roles cache authenticated shares of both matrices and use fresh Beaver openings per call. Unix sockets carry the messages. Output shares pass a two-plane extension MAC check before release.

== Zero-Custodian Open-Weight Mode (`zero_custodian_pouw.rs`)

For public weights the committee can be removed. The matrix $A$ and the hint $H = A W mod Q_5$ are public per registered weight; the client's secret $S in {-1, 0, 1}^(M times D)$ is ephemeral and independent of an RLWE key. Each $S_(m,d)$ is sent as the _constant_ polynomial $Delta_R 2^(8k) S_(m,d) + e$ of $Z_q[X] slash (X^n + 1)$, $Delta_R Q_5 = q - 1$, $q = 1 + 8192 dot 333 dot Q_5$. A constant times $h(X)$ has no negacyclic wrap, so $sum_(d,k) c_(d,k) h_(d,k)$ has the $n$ wanted inner products $(S H)_u$ as its coefficients and the miner evaluates it as one slotwise NTT-domain product, with no automorphisms or key-switching keys. The client settles $Y = B W$ and the mask relation by Freivalds checks _before_ the RLWE key is used (the order required by ePrint 2026/3039) and then rounds to the exact $X W$. Lean (`ZeroCustodianRlwe.lean`): `mulNegacyclic_const`, `mask_phase_coeff`, `evalAt_mulNegacyclic`, `gadget_reconstruct`, `zero_custodian_decrypt_exact`, `mask_wrong_answer_accept_count`. The `Standard128` profile uses $D = 2560$, $n = 4096$ and `Everyday80` uses $D = 1536$, $n = 2048$; the RLWE layer is a point estimate, not a Lean certificate. On real layer-0 weights the miner serves `16`–`20` (`Standard128`) and `36` (`Everyday80`) rows/s on `gate_proj` ($5120 times 17408$) with exact outputs; the price is a per-row session upload of `381` / `114` MiB, and mask settlement reads the hint.

= All-Prime `Ozaki-II` Planes, $GL_r$ Conditioning, and `KW25` Falsifiers

Standard _Ozaki Scheme II_ [OUI25, OOY24] places composite moduli `256` and `255` in leading slots, breaking PoUW security three ways: $ZZ_256$ has only `28.88%` $GL_r$ density (non-injective tile map), byte products mod `256` have `3/4` zero LSB bias, and `[[128]]` escapes mod-`256` Freivalds w.p. `1/2` (all mechanized as refutation witnesses in `DarkPouw.lean`). Restricting planes to odd 8-bit primes $cal(P)_18 = (251, 241, dots, 157)$ restores exact field structure on signed `INT8` MACs, while rejection-sampled $E_(R,ell), F_(L,ell) <- GL_r (GF(p_t))$ preserve exact tile bijection (`marginal_tile_uniform_bijection_mat`) and exact `4 n^2 r` associative skinny denoising (`skinny_denoise_exact`).

#counterexample([Identity Units & `KW25` App. A Self-Canceling $R = H D$], src: [`[Mechanized]` `DarkPouw.lean` (identity-unit & aligned self-cancel counterexamples)])[
  Setting $E_(R,ell) = F_(L,ell) = I_r$ collapses every $ell$ to $E_(L,i) F_(R,j)$ at $A = B = 0$, giving $(n slash r)^3$ tickets in $(n slash r)^2$ work. Separately, in `KW25` App. A's $(A H D)(D^(-1) H^(-1) B)$, whenever projector $P$ commutes with diagonal $D$, $(A H D) P (D^(-1) H^(-1) B) = (A H) P (H^(-1) B)$ is completely independent of the block seed $D$.
]

= Hardware-Symmetry Cryptanalysis & Unified `PTQ1_0`-Native Weight Binding

On unbound jobs, a cheater committing $A = B = 0$ factors $M_(i,ell,j) = H_(i,ell) F_(R,j)$, cutting `PackedB` by $K slash r times$ to stay L1/L2-resident (`1.16–1.85×` wall-clock advantage). Simultaneously, absorbing 1 tile byte at cost $rho$ MAC-equivalents imposes a universal floor:

#theorem([Universal AM-GM Floor], src: [`[Mechanized]` `overhead_amgm`])[
  For all $r, n, rho in NN$, $(6 r^2 + rho n)^2 >= 24 rho n r^2$, i.e. $"Overhead"(r) >= 2 sqrt(6 rho slash n)$.
]#footnote[An entrywise polynomial S-box of degree $d$ is exposed to a symmetric-feature kernel trick when the monomial count $binom(64 + d - 1, d)$ is below $64^3 = "262,144"$: $"45,760"$ at $d = 3$ and $"766,480"$ at $d = 4$. Lean checks this arithmetic (`kernel_trick_threshold_r64`). The attack and the rank of the monomial space are not mechanized.]

`Dark-PoUW` commits plane-independent `128×128` `PTQ1_0` blocks (`Ptq1WeightTree`: `3,584 B` trits + `128 B` scales, `4,160 B` opening at `5120×34816`, `0 B` dense randomizer bloat) and enforces three `block_admissible` rank invariants over $GF(p_t)$: (1) full `128×128` rank `>= 127`, (2) all `12` off-diagonal `32×32` sub-blocks rank `>= 24`, and (3) each full-block Fiat–Shamir right projection and its two disjoint halves have rank `>= 12`. All 10,880 registered layer-0 gate and up blocks passed over the five settlement primes and M31 (65,280 checks, reproducible with `export_web_proof_vector --check-admissibility`). The browser verifier uses the same projection while rejecting stacked-$H$, $J_128 - I_128$, $H_128$, 1-trit flips, and `Y5[0,0]+1` forgeries. A miner-chosen signed Hadamard transform can pass these screens. The verifier relies on a governance-attested model root.

= Evaluation: GPU Mining, `LPN-PoUW`, 64-Layer `Ext2` 3PC, Private LoRA, & Solana Dispute Receipts

== Tightened RX 6750 XT Vulkan & Apple M2 Max Metal Mining (`85308ff2f`, `e69f5a23f`)

Replacing per-byte loops with branchless aligned `uint64_t` Keccak loads in `dpw_mine.comp` and `dark-pouw.metal` accelerates single-plane `T = 1..16` mining `1.70×–2.05×` on RX 6750 XT (Mesa RADV) and beats stock `ggml` Vulkan at `T = 2048` (`61.87 ms` / `11.80 TOPS` vs. `66.26 ms` on `ffn_gate`; `62.80 ms` / `11.63 TOPS` vs. `78.26 ms` on `ffn_down`, @vktbl). Batching multi-plane mining + full GPU denoise + GPU quotient lift (`dpw_lift.comp`) across two CPU/GPU overlapped command buffers and moving `W^T v mod {p61, M61}` onto zero-spill `dpw_settle_probe.comp` cuts `DPW_SETTLE=1` settlement `5.99×` (`84.63 -> 14.14 ms/call` `Standard128`, `9.01 ms/call` `Everyday80`).

#figure(
  tbl(
    (1.18fr, 0.42fr, 0.92fr, 0.72fr, 0.66fr, 0.80fr),
    [*Tensor (`K×N`, 1 pl)*], [*`T`*], [*RADV Mine*], [*GPU Den*], [*TOPS*], [*Stock `ggml`*], table.hline(),
    [`ffn_gate` (`5120×17408`)], [`1..16`], [*`3.56–3.59 ms`*], [`1.41–1.55`], [`1.60`], [`0.35–3.12 ms`],
    [`ffn_gate` (`5120×17408`)], [`64`], [*`4.14 ms`*], [`2.23`], [`5.51`], [`2.82 ms`],
    [`ffn_gate` (`5120×17408`)], [`512`], [*`15.65 ms`*], [`8.34`], [`11.66`], [`13.52 ms`],
    [`ffn_gate` (`5120×17408`)], [`2048`], [*`61.87 ms`*], [`33.24`], [*`11.80`*], [`66.26 ms`],
    [`ffn_down` (`17408×5120`)], [`1..16`], [*`3.91–3.97 ms`*], [`1.71–1.95`], [`1.46`], [`0.37–2.85 ms`],
    [`ffn_down` (`17408×5120`)], [`2048`], [*`62.80 ms`*], [`36.43`], [*`11.63`*], [`78.26 ms`],
  ),
  placement: top,
  caption: [`[Measured: llama-dark-pouw @ 85308ff2f]` RX 6750 XT Mesa RADV (`--pad 16`, 100% bit-exact vs. CPU) single-plane fused `dpw_mine.comp` beating stock `ggml` Vulkan at `T = 2048` (`11.63–11.80 TOPS`).],
) <vktbl>

*Full 64-layer Bonsai-27B `Standard128` MTP (`13.19 s/tok`, `2.08×` speedup).* On RX 6750 XT RADV (`DPW_SECURITY=128`, `DPW_VERIFY_TILES=1`, `DPW_SETTLE=1`, settling every single one of `3,627/3,627` matmuls before decryption), full-model dark MTP drops `2.08×` from `27.44 s/tok` (`0.036 tok/s`) to *`13.19 s/tok`* (`0.076 tok/s`, `20` tokens in `263.704 s`, `68.4%` MTP accept, `0.800%` mean / `1.209%` max `rel_err`, exact greedy `def fibonacci(n):`, `T=4` mean `85.02 ms/call` vs. `184.53 ms/call`)—beating even the prior `DPW_SETTLE=64` baseline (`15.29 s/tok`). On Layer-0 RX 6750 XT (load `0.76`), `Everyday80` cuts `T=4` per-call latency from `77.13 ms` (`Standard128`) to `63.82 ms` (`-17.3%`, `L=16`, measured at the former `D=1472`) and `59.12 ms` (`-23.4%`, `L=1`, `D=1216`). On Apple M2 Max Metal (`96 GiB`), full 64-layer `Everyday80` (`L=16`, `5` planes, measured at the former `D=1472`, *`100%` `401/401` weights cached* in `11.65 GiB/cust`) passes `2,416/2,416` calls with `0` failures, `1.848%` mean `rel_err`, and exact `def fibonacci(n):` generation (`[Measured: notes/everyday-80bit-and-private-finetunes.md]`).

== Single-Plane `M31` `LPN-PoUW` vs. 5-Plane MLWE5 & Live GPU Chain (`8f1db90`)

@lpntbl compares 5-plane MLWE5 against single-plane exact `M31` `LPN-PoUW` on real Bonsai-27B layer-0 weights on RX 6750 XT (Mesa RADV, `100%` GPU/CPU bit-exact, `0` integer errors). At MTP decode batches (`T in {4, 16}`), `LPN-PoUW` delivers *`5.97×–9.92×` online speedup* (`99.8 ms` vs. `989.8 ms` at `gate_up T=4`; `8.48×–11.22×` on 32-core EPYC CPU) and `1.72×–3.40×` at prefill `T in {128, 512}`. Across all 8 GPU parity benchmarks, legal `A = 0` self-mining achieves *`max c_eff = 1.0031`* (`<= 1.02`) while `100%` of stacked-$H$, $H_128$, permutation, low-rank, and zero weights are rejected. A live 20-block RX 6750 XT GPU chain (`ASERT` + `BountyPool`) settles 20/20 jobs in `8.74 s` and slashes `4/4` injected attacks before decryption.

#figure(
  tbl(
    (1.24fr, 0.34fr, 0.66fr, 0.66fr, 0.64fr, 0.68fr, 0.66fr),
    [*Weight (`K×N`)*], [*`T`*], [*MLWE5 Onl*], [*LPN Onl*], [*LPN Off*], [*Speedup*], [*`c_eff` GPU*], table.hline(),
    [`gate|up` (`5120×34816`)], [`4`], [`989.8 ms`], [*`99.8 ms`*], [`12.3 ms`], [*`9.92×`*], [`1.0005`],
    [`gate|up` (`5120×34816`)], [`16`], [`867.1 ms`], [*`109.1 ms`*], [`25.8 ms`], [*`7.95×`*], [`0.9957`],
    [`gate|up` (`5120×34816`)], [`128`], [`1798.9 ms`], [*`529.7 ms`*], [`288.8 ms`], [*`3.40×`*], [`1.0002`],
    [`down` (`17408×5120`)], [`4`], [`437.4 ms`], [*`66.7 ms`*], [`7.0 ms`], [*`6.56×`*], [`0.9901`],
    [`down` (`17408×5120`)], [`16`], [`455.8 ms`], [*`76.3 ms`*], [`13.9 ms`], [*`5.97×`*], [`0.9973`],
    [`down` (`17408×5120`)], [`128`], [`795.1 ms`], [*`281.5 ms`*], [`93.9 ms`], [*`2.83×`*], [*`1.0031`*],
  ),
  placement: top,
  caption: [`[Measured: validation/results/dark_pouw_gpu_chain_and_lpn.json]` RX 6750 XT Mesa RADV single-plane exact `M31` `LPN-PoUW` vs. 5-plane MLWE5 (`lq = 12`, exact integer recovery; `max c_eff = 1.0031`).],
) <lpntbl>

== Full 64-Layer Bonsai-27B Three-Process Evaluation

For inter-layer nonlinearities (`RMSNorm`, `SiLU`, Gated-DeltaNet, Full-Attention), three separate OS custodian processes maintain two-plane shares modulo $M = p_61 dot M_61 approx 2^121.99$ using dealer-free wrap-free `rns_trunc` (`80.1 B/elem`, 1 round, `< 2^-70` statistical privacy), guard-bucket `spline_v2`, 2-step exponent-seeded `rsqrt_exp_zm`, parallel-prefix `gdn_forward_sub` (`21` rounds at `T = 48`), `RHOS` input masking, and zero-$Delta$-leak `MAC2` output authentication (`a49f487`). The default evaluator uses 16-byte values and 32-byte extension tags. For an independent MAC-key guess in one affected plane, the bound is `1/min(p61,m61)^2 < 2^-121.97`.

- *Current extension-field run.* The 64-layer model and vocabulary head processed input ID `248045`. Both MPC and the floating-point reference returned ID `6253`. The client verified its output MAC. Prefill took `477.85 s` with four threads per custodian. This run has one prefill step and no decode-step timing. A separate Layer-0 run gave output cosine `0.999999`. The daemon rejected 14 of 14 injected faults, with all 14 weakened controls accepting (`[Measured: docs/vectors/]`).
- *Historical scalar-MAC benchmark.* The older four-token result (`cos = 0.9999688`, `72.73×` prefill, `116.69×` decode) used scalar tags in each residue plane (`[Measured: bonsai27b_full64l_3pc_ratio_epyc_milan.json]`).

== Hybrid Private-LoRA Finetunes & 30-Bit GPU / `libtpu` Matrix-FHE (`59012f3`, `a409f31`)

The timings in @fhetbl precede the private-coin tensor verifier and evaluation-key sample accounting. The historical encrypted runs exclude verifier latency. The current key generator refuses any key family exceeding the sample cap before encryption. The table combines our hybrid Private-LoRA head-to-head (`[Measured: validation/results/dark_bonsai_80b_and_finetune.json]`, `T = 4, r = 32`, `0` combined mismatches on real Bonsai-27B Layer-0 `gate_proj` and `down_proj`) with our RX 6750 XT synthetic 30-bit modular-GEMM kernel (`15.04 TOP/s`, `0 B` spills) and deviceless Google `libtpu` AOT (`0 B` HBM spills on `v5e`/`v6e`) datapaths (`a409f31`). At `Everyday80` (`n = 256`), zero-trust 30-bit FHE LoRA runs *`3.02×` faster on `gate_proj`* and *`5.21×` faster on `down_proj`* (fitting in 1 key!) than 30-bit `Standard128` (`n = 512`). The cached Beaver row uses random INT8 operands of the same shapes in independent custodian processes (`[Measured: cached_lora_ext2_3proc.json]`).

#figure(
  tbl(
    (1.42fr, 0.86fr, 0.76fr, 0.72fr, 1.04fr),
    [*Workload / Mode*], [*Target / Profile*], [*Latency*], [*Exact / Noise*], [*Provenance & Gain*], table.hline(),
    [30b FHE LoRA (`gate`/`down`)], [`Ev80` `n=256` (12T)], [*`3.56 / 3.60 s`*], [`0` mism / `62b`], [`[Measured]` *`3.02× / 5.21×`* vs `Std128`],
    [30b FHE LoRA (`gate`/`down`)], [`Std128` `n=512` (12T)], [`10.76 / 18.74 s`], [`0` mism / `62b`], [`[Measured]` `>= 247.0b / 215.6b` Core-SVP],
    [Synthetic modular GEMM `gemm_pt32` (`5120^2 × 9216`)], [RX 6750 XT AMDVLK], [*`160.66 ms`*], [`0 B` / exact], [`[Measured]` `15.04 TOP/s` (`3.21×` RADV)],
    [`lora_forward` (54b, `r=8`)], [RX 6750 XT AMDVLK], [*`53.57 ms`*], [`0` mis / `644M`], [`[Measured]` `27.3×` over `24T` CPU],
    [`gemm_pt30` Pallas / XLA], [TPU `v5e` / `v6e` AOT], [`6.88 / 1.63 ms`], [*`0 B` HBM*], [`[AOT Compiled]` `89.1% / 80.8%` MXU],
    [Cached Beaver (gate / down)], [3 processes, Ext2 tags], [238.7 / 230.0 ms online], [Exact on both shapes], [4 rows, rank 32],
  ),
  placement: top,
  caption: [Hybrid Private-LoRA (`[Measured: dark_bonsai_80b_and_finetune.json]`) and 30-bit Matrix-FHE GPU/TPU datapaths (`[Measured: rx6750xt_fhe30_bench.json]`, `[AOT Compiled: tpu_matrix_fhe_30bit.json]`).],
) <fhetbl>

== `hfhss -> dreggference` Audit Receipt Bridge, Three-Custodian MPC Rounding & Erasure Model

For the Bonsai audit bridge, `crates/dark-pouw/src/pouw_receipt.rs` binds a session's eight commitments (`model_ptq1_root`, `prompt_commitment`, `response_commitment`, `winning_tile_digest`, `settled_digest`, `mac2_root`, `erasure_receipt_digest`, `col_dispute_job_digest`) into a directly-verified `BonsaiAuditReceipt` cross-verified byte-exact against `dreggference-wire` and `dreggference-col-dispute`:
- *`DPWT` tile bundle (`9,189 B` at `K=5120, N=256, M=16`):* exact `WinningTileProof` + `Ptq1WeightOpening`.
- *Single-column `PTQ1_0` dispute (`PTJ1` `198 B` job, `136 B` ix-0 `root||n||m||row_tree_root||claimant||source_job`, `32 B` ix-1 `output_tree_root`, `1,205 B` `PTC1` cache holding the `40`-tile `1,160 B = 1.13 KiB` column opening):* authenticates one full `K = 5120` column against `Ptq1WeightTree`, verifies `SHA-256` `Bc-i40` row-tree and `Yq5` output-tree paths, and checks exact `dot(B_c[row_t], W[:, j]) mod Q5` (slashing on mismatch: `status=2, verdict=3`).
- *Three-custodian erasure receipt:* All three custodians sign the live-state transition. The MPC challenge and transcript tags bind the prior heads. Episode factors and masks are 3-of-3 additively shared with an independent MAC key share per custodian and no replicated pair seed, so two colluding custodians, even with their pre-erasure snapshots, cannot reconstruct an erased episode once the third has erased its share.
- *Settled terminal decryption (`threshold_decrypt.rs`, [ZZLP25]).* Three local custodian processes verify the owner's Q5 job, ciphertext and weight operands before authenticated MPC rounding. Each role holds two pair secrets. The roles derive fresh tapes through a three-way OS coin toss and persist consumed nonces. An interrupted role retires its key epoch. Two-plane extension MACs protect the openings. For messages within the supported window and $|e| <= Delta / 4$, an honest run recovers the exact integer. The worst truncation opening per element has statistical distance bounded by $2^(-67)$ for Q5 and $2^(-60)$ for the PT6 test parameters. The socket service handles Q5 terminal outputs. The separate single-process rounding implementation assumes trusted preprocessing. A UC proof for these implementations remains open.

= Mechanized Verification (`Lean 4.36.0`), Limitations, and Conclusion

The base Lean library and Mathlib companion use Lean 4.36. The audit imports all base modules and pins selected theorem dependencies. @leantbl lists the claims and assumptions of individual modules.

#figure(
  tbl(
    (1.16fr, 2.02fr, 2.24fr),
    [*Lean Module*], [*Key `[Mechanized]` Theorems*], [*Mathematical Guarantee*], table.hline(),
    [`DarkPouw.lean` & `WeightRandomizer.lean`], [`skinny_denoise_ring`, `prime_ozaki18_crt_injective`, `overhead_amgm`, `pigeonhole_12_offdiag_perm`, Kronecker rank-1 counterexample], [Exact `4n^2 r` denoise; `18`-prime CRT; AM-GM floor; `PTQ1_0` rank screens reject $S_128$ perms, $D + u v^T$, and $H_128$. Signed Hadamard weights require registry governance],
    [`BernsteinAndEveryday80.lean` & `HfhssReal/Bernstein.lean`], [Two-sided Bernstein over `Real.exp`, deployed `Standard128` & `Everyday80` rows, `Q_6 K=17408` `P61` overflow falsifier, lossless `int16` hints], [Certified rational/real Bernstein enclosures for `K in {5120,6144,17408}`, single-prime `p61` settlement threshold, exact mod-$Q$ hint linearity],
    [`SettlementSoundness.lean` & `ActiveFhe.lean`], [`m61_is_prime`, `settle_q5_lift_sound`, `settle_integer_gemm_error_lt_2pow_neg182`, `shiftMass_eq_l1_half_of_supported`], [Dual-prime `p61^5 × M61^3` (`<= 2^-182`); exact TVD smudging bounds for `RnsTruncation` (`K=119`) and `40`-bit `Q_PT6` flooding],
    [`LpnMask.lean` & `LpnPouw.lean`], [`m31_is_prime`, `m31_slab_bijection_left`, `u7_five_limb_recompose`, `lpn_pouw_pair_coheld_sound`, HRW & burned `f_base` dominance], [Exact `M31` LPN-PoUW bijection, 5-limb `u7` / 4-limb `u8` Mersenne folding, `< 2^-123` pair-coheld soundness, 1-pass HRW + wash-mining dominance],
    [`RnsTruncation.lean` & `TwoPlane3pcSound.lean`], [`trunc_sound`, `opening_stat_dist_deployed`, MAC residual algebra, parallel-prefix GDN associativity, 2-step Newton `rsqrt`], [Wrap-free truncation (`< 2^-70` privacy); extension-field implementation in Rust; $O(log T)$ GDN depth],
    [`C127LeveledChain30.lean` & `ReceiverRerandomisation.lean`], [`rns30_add_fits_i32`, `ckks_rescale_phase_identity`, 10 Lucas-certified 30b primes, hoisted hybrid KS, general bilinear re-randomisation], [Inductive `L`-level 30-bit RNS-CKKS phase/error invariants; exact `u7 × i8` dot4 bounds; bilinear receiver re-randomisation for TM-HSS],
    [`SilentPcgAndRevocation.lean`], [`x5_x_5_irreducible_fp61`, polynomial PCG model linearity, twin-world revocation exactness], [Rabin irreducibility of $X^5 - X - 5$ over $FF_(p_61)$; polynomial expansion model; counterfactual unlearning exactness],
  ),
  placement: top, scope: "parent",
  caption: [Selected kernel-checked results in the base Lean library and Mathlib companion.],
) <leantbl>

== Remaining Boundaries and Conclusion

Five engineering and cryptographic boundaries remain (documented in full in `docs/SECURITY_MODEL.md`):

1. *Weight provenance:* Rank tests screen naive block shortcuts. Signed Hadamard transforms can pass. Cross-tile checks reject repeated effective blocks, and governance must attest the registered weights. The measured zero-activation cost ratio is `1.0031` for the evaluated models.
2. *Sequence-length & token-count metadata leakage:* Encryption and 3PC hide token *values*, not prompt length `T_prompt`, generated length `T_gen`, or stop-token timing. Production deployments needing length hiding must pad prompts and responses to fixed buckets (e.g. `{64, 256, 1024, 4096}`).
3. *Physical erasure:* Episode factors and masks are 3-of-3 additively shared. Two pre-erasure snapshots reveal nothing about an erased episode once the third custodian has erased its share. All three pre-erasure snapshots reconstruct it. The receipt authenticates the live-state transition.
4. *Audit receipt scope.* The on-chain verifier checks the session commitments, dispute opening and custodian signatures. Matmul settlement and nonlinear output authentication take place off-chain.
5. *Physical TPU silicon & colocated 3PC bandwidth:* TPU `v5e`/`v6e` Matrix-FHE figures are real deviceless `libtpu` AOT compilations (`tpu_matrix_fhe_30bit.json`), and full 64-layer 3PC targets datacenter-colocated 3-custodian enclaves (`100–400 GbE` LAN) rather than 64-layer WAN ping-pong.

Together, `PTQ1_0`-native weight binding, `11.80 TOPS` Vulkan mining (`13.19 s/tok` full 64-layer `Standard128` MTP), `Everyday80` + deterministic Cauchy–Schwarz sizing, single-plane exact `M31` `LPN-PoUW`, full 64-layer malicious `Ext2` 3PC, a three-process Q5 terminal decryption service, hybrid Private LoRA, and byte-exact Solana SBF dispute receipts establish an end-to-end, machine-checked foundation for confidential proof-of-useful-work at 27B scale.

== References

#set par(hanging-indent: 1.4em, justify: false)
#text(size: 8.0pt)[
[Bas26] S. Basu. *The Usefulness Gap in Proof-of-Useful-Work: Empirical Evidence from Pearl's `24 EH/s` `cuPOW` Mainnet.* arXiv:2606.04819, Jun 2026.

[BRSV17] M. Ball, A. Rosen, M. Sabin, P. N. Vasudevan. *Proofs of Useful Work.* IACR ePrint 2017/203, 2017.

[CKS26] H. Choe, H. Kang, D. Stehlé. *On `IND-CPA-D` Security of Exact and Approximate Homomorphic Encryption.* ACM CCS, ePrint 2026/2546, 2026.

[HS26] G. Hull, O. Sattath. *Useful Work Can Increase Energy Use.* arXiv:2611.13131, Nov 2026.

[KW25] I. Komargodski, O. Weinstein. *Proofs of Useful Work from Arbitrary Matrix Multiplication.* arXiv:2504.09971v4, Nov 2025 (versions 1 to 3, Apr 2025, also list I. Schen).

[LMSS22] B. Li, D. Micciancio, M. Schultz, J. Sorrell. *Securing Approximate Homomorphic Encryption Using Differential Privacy (`IND-CPA-D`).* CRYPTO 2022.

[OOY24] H. Ootomo, K. Ozaki, R. Yokota. *DGEMM on Integer Matrix Multiplication Unit.* IJHPCA, 2024 (arXiv:2306.11975).

[OUI25] K. Ozaki, Y. Uchino, T. Imamura. *Ozaki Scheme II: A GEMM-Oriented Emulation of Floating-Point Matrix Multiplication Using an Integer Modular Technique.* arXiv:2504.08009, 2025.

[Pas26] R. Pass. *The Economics of Proof-of-Useful-Work (`Bitconia`, `Fortessia`, and `Duplexia`).* arXiv:2606.06700, Jun 2026.

[PVW08] C. Peikert, V. Vaikuntanathan, B. Waters. *A Framework for Efficient and Composable Oblivious Transfer.* CRYPTO 2008.

[VZ25] V. Vaikuntanathan, O. Zamir. *Improving Algorithmic Efficiency via Planted Trapdoored Matrices.* ACM-SIAM SODA 2026 (arXiv:2502.13065).

[ZZLP25] G. Zyskind, D. Zarchy, M. Leibovich, C. Peikert. *High-Throughput Universally Composable Threshold FHE Decryption.* IACR ePrint 2025/1781, 2025.
]
