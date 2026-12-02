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
  text(size: 7.3pt, table(
    columns: cols,
    inset: (x: 2.9pt, y: 3.0pt),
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
#let falsifier(name, body, src: none) = stmt("Falsifier", name, body, src: src, accent: rgb("#991b1b"), bg: rgb("#fdf4f4"))

#let GL = math.op("GL")
#let GF = math.op("GF")
#let CRT = math.op("CRT")
#let Pr = math.op("Pr")

#place(top + center, float: true, scope: "parent", clearance: 11pt)[
  #align(center)[
    #set par(justify: false)
    #set text(hyphenate: false)
    #text(size: 14.6pt, weight: "bold")[Dark Proofs of Useful Work: Full-Width Encrypted PTQ1\_0 GPU Mining, Exact M31 Delegation, and Malicious Two-Plane 3PC]
    #v(5pt)
    #text(size: 10.5pt)[Ember Arlynx]
    #v(2pt)
    #text(size: 8.2pt, fill: luma(60))[`ember@lunar.town`]
  ]
  #v(6pt)
  #block(inset: (x: 10pt))[
    #set par(justify: true, leading: 0.42em)
    *Abstract.* Permissionless Proof-of-Useful-Work (`PoUW`) faces an acute usefulness-and-privacy barrier. Empirically, Basu's 2026 audit of Pearl's `24 EH/s` (`~320,000` GPU) `cuPOW` mainnet measured *`0%` real AI inference* (`Value Destruction Ratio = 1.0`) because `10–30%` serving friction pushed rational miners to self-mine synthetic Gaussian seeds [Bas26]. Theoretically, Pass's duplex game (`Bitconia` / `Fortessia` / `Duplexia`) [Pas26] proves useful mining survives iff external fees exceed miner overhead, while Komargodski, Schen, and Weinstein (`KW25`) [KSW25] reduce fine-grained PoUW to noisy tiled matrix multiplication over finite fields—leaving inputs in cleartext, omitting per-tile hash costs, and exposing a cache-asymmetric zero-weight attack ($M_(i,ell,j) = H_(i,ell) F_(R,j)$). We present the complete *`Dark-PoUW`* architecture across `Ternary Bonsai 2.5 27B` (`5120 × 34816` `gate|up`, `17408 × 5120` `down`, 64 layers + LM head), implemented in zero-dependency Rust (`crates/dark-pouw`), Vulkan compute (`dpw_mine.comp`, 30-bit FHE shaders), a `llama.cpp` hook (`llama-dark-pouw`), and a zero-dependency browser verifier (`docs/verifier.js`), backed by `1,984` Lean `4.36.0` theorems (`254` `#guard_msgs` axiom-audited pins in `AuditAxioms.lean`). Every figure is tagged `[Measured: <file>]`, `[AOT Compiled: <file>]`, `[Reported]`, `[Mechanized]`, or `[Modeled]`. First, we unify *`PTQ1_0`-native weight binding* across Rust, Vulkan, C++, JS, and Lean (`47ed0c5`, `c4a6de745`): opening one plane-independent `128×128` `PTQ1_0` block (`3,584 B` trits + `128 B` scales + Merkle path = `4,160 B` at `5120×34816`, preserving the `5.9 GB` model with `0 B` dense randomizer bloat) and enforcing full `128×128` rank `>= 127`, all `12` off-diagonal `32×32` sub-block ranks `>= 24` (pigeonhole-eliminating all `128!` permutations and `D + u v^T` shifts), and `16×16` Kronecker unfolding rank `>= 12` (eliminating Walsh-Hadamard $H_128$). Second, a fused RDNA2 Vulkan miner (`dpw_mine.comp`, `24.25 KB` LDS, `v_dot4`, batch-aware `TM in {16, 32, 64, 128}` MTP tiles) matches CPU bit-for-bit across all five prime planes at `30–60M` tickets/s (`3.8–3.9 TMAC/s` NH at $M = 512$) on an RX 6750 XT (`[Measured: vulkan_dark_pouw_gate_m{128,512}.json]`), running all 64 layers + head of Bonsai 27B at `15.7 s/tok` with MTP speculative drafting (`2.09×` over `32.8 s/tok` plain; `[Measured: bonsai27b_mtp_dark_gpu.json]`). Third, we pair quantum-safe `d = 2560` Matrix-LWE (`187.6b` classical / `168.6b` quantum Core-SVP for `Q5`, `149.5b / 134.8b` for `Q_PT6`), exact mod-$Q$ custodian hints $U_p = S_p W$, and verify-before-decrypt `v2` dual-prime (`p61^5 × M61^3`, per-probe error `<= 2^-183`) ciphertext settlement with exact `M31` `lpn_mask` delegation (`4.7–6.4×` less miner work, `6–10×` lower online latency, pair-coheld probes `<= 2^-123`, `[Measured: lpn_delegate_bench_epyc_milan.json]`). Fourth, for nonlinear layers across three separate OS custodian processes with malicious security with abort, dealer-free two-plane `rns_trunc` (`80.1 B/elem`, 1 opening round, `< 2^-70` privacy over $p_61 dot M_61$) plus zero-$Delta$-leak `MAC2` output authentication and `RHOS` input masking (`2e7707a`) cut 48-token Bonsai 27B layer-0 (Gated-DeltaNet + SwiGLU) traffic by `16.8×` (`96.3 -> 5.74 GB`) and wall time by `7.3×` (`497 -> 68.4 s`, cosine `0.9999992` vs. `f64`, `[Measured: bonsai27b_3proc_rns_overhead_t48_spline_batched.json]`). Finally, for Tier-2 private-weight inference, a 30-bit Vulkan RNS-CKKS datapath (`1ddb707`) sustains `15.04 TOP/s` (`160.66 ms` on `5120×5120×9216` tok, `0 B` spills, `[Measured: rx6750xt_fhe30_bench.json]`), paired with a deviceless Google `libtpu` Pallas/Mosaic AOT audit achieving `0 B` HBM temp spills on `v5e`/`v6e` (`89.1%`/`80.8%` unfused XLA MXU peak, `[AOT Compiled: tpu_matrix_fhe_30bit.json]`).
  ]
]

= Introduction

Converting Nakamoto Proof-of-Work (`PoW`) from useless SHA-256 preimage grinding into dense AI matrix multiplication (`GEMM`) has long promised to turn consensus expenditure into productive compute [BRSV17, KSW25]. Four results from 2025–2026 explain why naive PoUW designs fail in both deployment and theory:

1. *Empirical `0%` usefulness collapse (`Pearl` / `cuPOW`, `24 EH/s`).* Basu's 2026 audit of Pearl's `cuPOW` mainnet (`~320,000` GPUs, `8,012` pool workers) measured a *Value Destruction Ratio of `1.00`*—`0%` real AI inference [Bas26]. Because ingesting external customer matrices adds `10–30%` I/O and latency overhead while consensus pays any valid tensor seed equally, miners self-generated clipped Gaussian dummy weights.
2. *Economic phase transitions (`Bitconia` / `Fortessia` / `Duplexia`).* Pass [Pas26] formalizes PoUW as a duplex game: when useful-work overhead exceeds external fee density, rational miners collapse to self-mining (`Bitconia`); Hull and Sattath [HS26] prove PoUW increases total energy use iff compute demand elasticity satisfies $gamma > 1 + R$.
3. *Planted-trapdoor matrices defeat statistical auditing.* Vaikuntanathan and Zamir [VZ25] construct LPN-indistinguishable matrices carrying hidden trapdoors admitting $tilde(O)(n)$ evaluation. Hardness therefore requires post-commitment random masks $(E, F)$ derived after $(A, B)$ are Merkle-committed, paired with structural weight binding.
4. *Confidentiality and reaction-oracle barriers.* Enterprise prompt owners cannot hand cleartext activations to anonymous miners, while "decrypt-and-complain" settlement exposes an `IND-CPA-D` secret-key reaction oracle [LMSS22, CKS26].

=== Architecture Overview and Evidence Discipline

We build and evaluate *`Dark-PoUW`* end-to-end on real `Ternary Bonsai 2.5 27B` weights (`5120 × 34816` `gate|up`, `17408 × 5120` `down`, 64 layers + `5120 × 248320` LM head), spanning five integrated subsystems (`hfhss` + `llama-dark-pouw`), with strict provenance tags on every number: `[Measured: <file>]` (archived JSON under `validation/results/`), `[AOT Compiled: <file>]` (real deviceless Google `libtpu` compiler output, not physical TPU wall-clock), `[Reported]` (single run without archived JSON), `[Mechanized]` (Lean `4.36.0`, zero custom axioms / zero `sorryAx`), and `[Modeled]`.

#figure(
  tbl(
    (1.30fr, 0.62fr, 0.72fr, 0.76fr, 0.80fr, 0.90fr),
    [*System / Paradigm*], [*Private Inputs*], [*Native `PTQ1_0` GPU*], [*Trapdoor & Stk-$H$ Safe*], [*`IND-CPA-D` Safe*], [*Nonlinear Layers*], table.hline(),
    [Ball et al. (`Worst->Avg`) [BRSV17]], [No], [No], [Yes], [N/A], [Cleartext],
    [`Pearl` / `cuPOW` Mainnet [Bas26]], [No], [No], [No (self-seed)], [N/A], [None (`0%` AI)],
    [Cleartext `KW25` [KSW25]], [No], [No], [No (Stk-$H$)], [N/A], [Cleartext],
    [1D-Slot RLWE + Complaint], [Yes], [No], [Post-commit], [*Broken* (`SK` bit)], [Client ping-pong],
    [*`Dark-PoUW` (This Work)*], [*Yes (`d=2560`)*], [*Yes (`24.25 KB` LDS)*], [*Yes (`PTQ1_0` + rank)*], [*Yes (`v2` lift)*], [*Malicious 2-plane 3PC*],
  ),
  placement: top,
  caption: [Comparison of `Dark-PoUW` against prior PoUW constructions and naive encrypted-inference hybrids.],
) <reltbl>

#figure(
  kind: image, supplement: [Figure],
  placement: top, scope: "parent",
  {
    set text(size: 7.2pt)
    set par(justify: false, leading: 0.36em)
    grid(
      columns: (1.16fr, 1.38fr, 1.24fr),
      gutter: 5pt,
      panel[
        *1. Three Custodians (Encryption & 3PC)* \
        #line(length: 100%, stroke: 0.35pt + luma(150))
        #v(2pt)
        - *Tier-1 Matrix-LWE (`d = 2560`):* `Q5` (`187.6b` cl / `168.6b` qu) or `Q_PT6` (`149.5b / 134.8b`), `<= 2^16` rows/key, local $H_1024$ on shares, exact mod-$Q$ offline hints $U_p = S_p W$. \
        - *Exact `M31` LPN Delegation:* $M_c = H_c L^T + S_c$, exact cancellation $C_c = H_c (L^T W) + S_c W$, pair-coheld probes `<= 2^-123`. \
        - *Two-Plane Malicious 3PC:* `rns_trunc` (`80.1 B/elem`, 1 round) over $p_61 dot M_61$, zero-$Delta$-leak `MAC2` outputs, `RHOS` masked inputs (`2e7707a`).
      ],
      panel[
        *2. Permissionless Miner (`dpw_mine.comp`)* \
        #line(length: 100%, stroke: 0.35pt + luma(150))
        #v(2pt)
        - *`PTQ1_0`-Native Fused K-Loop:* $[A'_ell | P_ell] [W_ell ; F_(R,j)] mod p_t$ (`24.25 KB` LDS, `v_dot4`), decoding `28 B` ternary blocks on the fly (`0 B` dense randomizer). \
        - *Batch-Aware `TM in {16,32,64,128}`:* Short row tiles eliminate the `128`-row decode tax; MTP drafts (`T = 4`) amortize call overhead `2.09×`. \
        - *L1 Tickets:* `16×16` sub-tiles hashed from `136 B` midstate (`TurboSHAKE256` default; `Toeplitz-NH` fast mode: `58–60M` tickets/s on RX 6750 XT).
      ],
      panel[
        *3. Registered Verification & Settlement* \
        #line(length: 100%, stroke: 0.35pt + luma(150))
        #v(2pt)
        - *Compact Proof (`9.8 KB` @ `5120×34816`):* `5,612 B` dCBOR v2 + `4,160 B` `Ptq1WeightOpening` (verifies in `0.6–2 ms` Rust, `4.5 ms` in-browser JS). \
        - *Structural Admissibility:* Full `128×128` rank `>= 127`, all `12` off-diag `32×32 >= 24`, `16×16` Kronecker `>= 12`. \
        - *Verify-Before-Decrypt `v2`:* Range check + dual-prime `p61^5 × M61^3` Freivalds (`<= 2^-183`) issues a `Settled` token before custodians decrypt.
      ],
    )
  },
  caption: [Dec 1 `Dark-PoUW` architecture uniting `PTQ1_0`-native GPU mining, structural block admissibility, verify-before-decrypt `v2` settlement, `M31` LPN delegation, and two-plane malicious 3PC.],
) <archfig>

= Cryptographic Substrates: Tier-1 Blind Mining, `M31` LPN Delegation, and Tier-2 30-Bit Matrix-FHE

A practical confidential PoUW stack separates open-weight workloads (where public weights $W$ incur `0 B` upload and block rewards subsidize blind mining) from private-weight workloads (where neither party may see both $X$ and $W$).

== Tier-1 Open-Weight Matrix-LWE (`d = 2560`), Exact Mod-$Q$ Hints, & Verify-Before-Decrypt Settlement

For `Ternary Bonsai 2.5 27B`, each projection stores ternary codes $t in {-1, 0, 1}$ in a blockwise $H_1024$ Hadamard basis with FP16 scales per `128`-input group. Because activation-side rotation $x |-> H_1024 ("signs" dot.o x)$ is linear, each custodian applies it locally to its additive share (`signed_fwht_fp61`: zero communication). Integerizing group ratios $q = "round"(s_(n,g) slash macron(s)_n dot ell_q)$ (`lq = 12` gives `|W| <= 16..19`; `L = 127` gives full 7-bit precision) produces exact integer weights $W_"int" in [-127, 127]^(K times N)$ with per-column post-decryption float scales.

*Quantum-safe `d = 2560` parameterization & Bernstein plane sizing (`c4a6de745`).* Activations $X in ZZ^(T times K)$ are additively shared across three custodians and encrypted as $B = A S + Delta X + E mod Q$, where $A in ZZ_Q^(T times d_"LWE")$ expands from a fresh OS-entropy `(seed_a, batch)`, $S = S_0 + S_1 + S_2$ has independent ternary custodian shares ($Pr[plus.minus 1] = 1 slash 6$), and each custodian adds independent centered noise ($|e_p| <= 1$, total $|e| <= 3$, $sigma_e^2 = 3 slash 4$). Earlier `d = 2048` prototypes fell to `125.9` bits quantum Core-SVP against one corrupt custodian; both `compact_mlwe.rs` and `llama-dark-pouw @ c4a6de745` now enforce `d >= 2560` across all `<= 6`-plane jobs (with a hard per-key sample cap `<= 2^16` rows, `spikes/compact_mlwe_lwe_estimate.py`, min over primal uSVP, dual, and ePrint 2026/2117 probability-ordered dual hybrid):

- *5 planes ($Q_5 = 251 dot 241 dot 239 dot 233 dot 229 approx 2^39.49$, $d = 2560$):* *`187.6` bits classical / `168.6` bits quantum* Core-SVP against one corrupt custodian (`lq = 12`, Bonsai `gate|up` and `down`).
- *6 planes ($Q_"PT6" = Q_5 dot 227 approx 2^47.32$, $d = 2560$):* *`149.5` bits classical / `134.8` bits quantum* Core-SVP against one corrupt custodian (`L = 127` via Bernstein tail `<= 2^-64` per batch).
- *7 planes ($log_2 Q approx 55.12$, $d = 3072$):* *`157.0` bits classical / `141.6` bits quantum* Core-SVP (worst-case 3-party window $Delta > 12 K L$).

*Exact mod-$Q$ custodian hints (`U_p = S_p W`).* Rather than recomputing per-plane partials `G_p W` on every call, each custodian precomputes the exact integer matrix $U_p = S_p W_"int" in ZZ^(d_"LWE" times N)$ once when the model loads (`Hint5` / `cmlwe_hints`), reducing online partial decryption to one small $T times d_"LWE" times N$ product $A U_p mod Q$ followed by rotating-dealer joint rounding (`JointRoundParams`) into $FF_(p_61)$ shares without opening any plaintext phase (`[Mechanized]` `ThreeCustodianNoise.joint_round_exact`).

*Verify-before-decrypt `v2` dual-prime settlement.* A winning tile proves one `16×16` sub-tile, not that the miner's full output $Y_5$ is honest. Decrypting an unverified $Y_5$ and broadcasting a complaint leaks secret-key half-spaces (`[Mechanized]` `tooth_reaction_bit_distinguishes_keys`). Both `crates/dark-pouw` (`settle_q5_lift`) and `llama-dark-pouw @ c4a6de745` (`settle_ct_lift`) therefore enforce *verify-before-decrypt*: the miner outputs $Y_5$ and the integer quotient lift $Z$ satisfying $B_c W = Y_5 + Q_5 Z$ over $ZZ$; any public verifier checks $|B_c|, |Y_5| <= (Q_5 - 1) slash 2$, $|Z| <= z_"max" = floor(H_5 (norm(W)_1 + 1) slash Q_5) + 1$, and $2 dot "bound" < p_61 M_61$, then derives probes $v in (GF(p_61^5))^N$ and $u in (GF(M_61)^N)^3$ from `TurboSHAKE256("dark-pouw/q5-lift-settlement/v2" || root || H(B_c) || H(W) || dims || Q_5 || z_max || (Y_5, Z))` and verifies $B_c (W v) equiv (Y_5 + Q_5 Z) v (mod p_61)$ and modulo $M_61 = 2^61 - 1$. Passing both congruences inside $p_61 M_61 slash 2$ pins the exact integer identity and issues a type-level `Settled` token (`distributed_decrypt5` refuses foreign ciphertexts, weights, or shapes; `[Mechanized]` `m61_is_prime`, `settle_q5_lift_sound`, `settle_integer_gemm_error_lt_2pow_neg182`, per-probe error `<= 1/M_61^3 < 2^-182`).

== Exact `M31` LPN-Masked Delegation (`lpn_mask`, `2ae7332`)

When custodians want fast confidential delegation of open-weight matmuls without 5-plane Matrix-LWE decryption overhead, `lpn_mask.rs` + `epoch_pouw.rs` (`2ae7332`) instantiate Braverman–Newman Protocol 1 over $FF_(M_31)$ ($M_31 = 2^31 - 1$). With public $L^T in FF_(M_31)^(n_1 times K)$ ($n_1 = 1024$) and public weight hint $L^T W$, each custodian precomputes per-row masks $M_c = H_c L^T + S_c$ (exact sparse noise weight $t$ sized so dual words miss with probability `<= 2^-130`: $t = 437$ for $K = 5120$, $t = 1681$ for $K = 17408$) and *exact* cancellation corrections $C_c = H_c (L^T W) + S_c W$ (costing only $t N$ ops, zero rounding error!). Commit `2ae7332` closes four active-adversary gaps:
1. *Pair-coheld Freivalds probes:* Each custodian pair $S_p = {p, (p+1) mod 3}$ co-holds `4` secret probes unseen by party $(p+2) mod 3$, bounding Miner + 1 corrupt custodian forgery by $M_31^(-4) < 2^(-123)$ (`[Mechanized]` `lpn_settlement_sound`, `lpn_honest_pair_sound`).
2. *Sealed `Epoch` shares & key retirement on `Drop`:* Shares remain sealed until `Epoch::finish` verifies an unforgeable `epoch_tag`; any rejected settlement or early drop retires the key.
3. *Pair-`{1,2}` output masking (`Y + m_12 mod M_31`):* Prevents Custodian 0 from right-inverting $W$ on full-row-rank $N >= K$ projections (`gate|up`) (`[Mechanized]` `lpn_masked_y_exact`).
4. *Monotone counter in `share_input`:* Prevents share/mask reuse under fixed seeds.

Measured on 16-thread AMD EPYC-Milan (`[Measured: validation/results/lpn_delegate_bench_epyc_milan.json]`, @lpntbl), `lpn_mask` cuts miner compute `4.7–6.4×` and total online latency `8.0–34.3×` vs. 5-plane Matrix-LWE (`6–10×` excluding settlement) with exact integer recovery on every run.

== Tier-2 Private-Weight `30`-Bit Leveled Matrix-FHE (`1ddb707`)

When weights or LoRA adapters are themselves confidential, `Dark-PoUW` switches to bivariate Gaussian-period RLWE over $C_127^((7))[Y] slash (Y^n + 1)$ (`[Mechanized]` `tooth_pvw2_overflows_int8_k5120` refutes unstructured 2-plane PVW; `gl_pow2_phi_rlwe_projection` refutes power-of-two cyclotomic second axes). Commit `93781cc` + `1ddb707` replace the old `54`-bit CPU LoRA path (`10.1 s` over two primes) and dead degree-$2 times 10^6$ Hermite bootstrapping with *30-bit leveled RNS-CKKS* (`Chain::rns30`, $p_j < 2^30$, single-prime `ModDown` rescaling with `0` client round-trips, exact $C_127^((7))$ canonical embedding packing $9 n$ real slots, zero-`TMod` channel-scalar causal conv, and durable `RowLedger` `<= 2^24` sample caps).

Crucially, decomposing 30-bit residues into unsigned 7-bit limbs $c_u in [0, 127]$ lets signed `u7 × i8` packed `dot4` multiply directly against `int8` weights `[-128, 127]` without `+128` offset or `colsum()` passes (`[Mechanized]` `C127Rescale30.u7_recompose_5`, `signed_u7_i8_fits_i32_until_fold`, `rns30_add_fits_i32`). Coupled with 2D Infinity Cache workgroup swizzling (`SWIZZLE_R = 8`) and hazard-tracked Vulkan dispatch (`c127_gpu.rs`), this saturates RDNA2 GPU dot4 throughput with `0 B` scratch spills (§5.4).

= All-Prime `Ozaki-II` Planes, $GL_r$ Conditioning, and `KW25` Falsifiers

Standard _Ozaki Scheme II_ [OUI25, OOY24] places composite moduli $256$ and $255$ in leading slots, which breaks PoUW security three ways: (i) $ZZ_256$ has only `28.88%` $GL_r$ density, collapsing singular tiles onto strict cosets (`[Mechanized]` `tooth_z256_tile_not_injective`), (ii) byte products mod `256` have `3/4` zero LSB parity (`tooth_composite256_lsb_bias`), and (iii) `[[128]]` escapes mod-`256` Freivalds with probability `1/2` (`tooth_freivalds_z256_half_error`).

Restricting planes to the largest odd 8-bit primes $cal(P)_18 = (251, 241, dots, 157)$ ($M_18 approx 2^138.30$) restores exact field structure on native signed `INT8` MACs ($[-125, 125] subset [-127, 127]$): `5–7` native RNS planes cover Tier-1 `ct × pub W` (`[Mechanized]` `native_rns_int4_5planes_and_int8_7planes`), while `18` primes cover full mod-$p_61$ inner products up to $K = 8192$ (`prime_ozaki18_crt_injective`, `tooth_prime_ozaki17_insufficient`).

Over each prime field $GF(p_t)$, post-commitment low-rank noise masks $(A' = A + E_L E_R, B' = W + F_L F_R)$ require rejection-sampled invertible blocks $E_(R,ell), F_(L,ell) <- GL_r (GF(p_t))$ (`> 99.2%` acceptance for $p_t >= 157$) so that $U |-> A_(i,ell) + U E_(R,ell)$ is an exact bijection (`[Mechanized]` `marginal_tile_uniform_bijection_mat`) and exact associative skinny denoising recovers $C_t = C'_t - A'_t (F_L F_R) - E_L (E_R B'_t + (E_R F_L) F_R)$ in $4 n^2 r$ MACs (`skinny_denoise_ring`, `skinny_denoise_exact`). Our mechanization simultaneously refutes two shortcuts in the PoUW literature:

#falsifier([Identity Units & `KW25` App. A Self-Canceling $R = H D$], src: [`[Mechanized]` `tooth_identity_units_collapse`, `tooth_selfcancel_aligned_seed_independent`])[
  Setting $E_(R,ell) = F_(L,ell) = I_r$ preserves per-tile marginal uniformity yet makes every $ell$ emit the identical tile $E_(L,i) F_(R,j)$ at $A = B = 0$, giving $(n slash r)^3$ tickets in $(n slash r)^2$ work. Separately, in `KW25` Appendix A's denoising-free $(A H D)(D^(-1) H^(-1) B)$, whenever the tile projector $P$ aligns with block-diagonal $D$ ($D P = P D$), $(A H D) P (D^(-1) H^(-1) B) = (A H) P (H^(-1) B)$ is *completely independent of the block seed $D$*, allowing $O(1)$-GEMM nonce grinding.
]

= Hardware-Symmetry Cryptanalysis & Unified `PTQ1_0`-Native Weight Binding

Paper-level RAM complexity hides two physical asymmetries when `KW25` meets real caches and sponges: our cache-pinned stacked-$H$ zero-weight attack, and the universal AM-GM hash floor.

== Stacked-$H_(i,ell)$ (`Prefix-G`) Attack & the `overhead_amgm` Floor

On unbound jobs, a cheater committing $A = B = 0$ factors every product tile as $M_(i,ell,j) = (E_(L,i) (E_(R,ell) F_(L,ell))) F_(R,j) = H_(i,ell) F_(R,j)$ (and running sums via `Prefix-G`: $C'^((ell))_(i,j) = (E_(L,i) sum_(ell' <= ell) G_(ell')) F_(R,j)$). This eliminates $F_L F_R$ (`K N r` MACs) and denoising (`[Mechanized]` `stacked_cheater_strictly_beats_naive_zero`) while shrinking `PackedB` by $K slash r times$ (`2 r N` vs. `2 K N`) so it stays L1/L2-resident—giving `1.16–1.85×` unbound wall-clock advantage (`1.7–3.0×` single-core unhashed) on skinny shapes.

Simultaneously, absorbing 1 tile byte into the ticket function at cost $rho$ `INT8` MAC-equivalents imposes a universal overhead floor:

#theorem([Universal AM-GM Floor & Degree >= 4 S-Box Bound], src: [`[Mechanized]` `overhead_amgm`, `kernel_trick_threshold_r64`])[
  For all $r, n, rho in NN$, $(6 r^2 + rho n)^2 >= 24 rho n r^2$, i.e. $"Overhead"(r) = 6 r slash n + rho slash r >= 2 sqrt(6 rho slash n)$ (exceeding `24.2%` at $n = 4096, rho = 10$ for every $r$). Any entrywise polynomial S-box of degree $d <= 3$ collapses via a symmetric-feature kernel trick ($binom(64 + 3 - 1, 3) = "45,760" < 64^3 = "262,144"$), whereas $d >= 4$ requires $"766,480" > 64^3$ features.
]

To keep verification hardware-neutral and eliminate $(n slash r)^3$ HBM tile spills, `Dark-PoUW` hashes L1-resident `16×16` sub-tiles (`266 B < 2 × 136 B` rate, `2` `Keccak-p[1600,12]` permutations from a reused `136 B` header midstate) via `TurboSHAKE256` (consensus default), alongside a domain-separated `Toeplitz-NH` (`4 × 64`-bit universal compressor + `1` sponge call) fast mode.

== Unified `PTQ1_0`-Native Weight Binding & Structural Admissibility (`47ed0c5`, `c4a6de745`)

Why does the stacked-$H$ attack work? Only because an unbound verifier accepts $B = 0$ (or low-rank blocks). An earlier prototype multiplied weights by dense per-plane `GL_128` randomizers $W S$, which would inflate a `5.9 GB` `PTQ1_0` model into `~189 GB` of dense per-plane bytes and destroy direct GPU ternary decoding.

Commits `47ed0c5` (`hfhss`) and `c4a6de745` (`llama-dark-pouw`) unify *`PTQ1_0`-native weight binding* across Rust (`weight_binding.rs`), Vulkan (`dpw_mine.comp`), C++ (`dark-pouw.cpp`), browser JS (`docs/verifier.js`), and Lean (`WeightRandomizer.lean`) with *`0 B` dense randomizer bloat* and *`0` extra miner MACs*:

1. *Plane-independent `PTQ1_0` Merkle tree (`Ptq1WeightTree`):* Each leaf hashes one `128 × 128` `PTQ1_0` block (`128 × 28 B = 3,584 B` packed trits + `128 B` integer group scales `q`, domain `'P'`). At full `5120 × 34816` (`gate|up`, `10,880` leaves, depth `14`), `Ptq1WeightOpening` is just *`4,160 B`* (`5×–7×` smaller tree than per-plane strips!).
2. *Three structural rank invariants (`block_admissible`) over $GF(p_t)$:* After opening block `(l, j)` against `registered_ptq1.root` and verifying that decoded strip `sv` equals `pf.b_strip`, the verifier computes three exact ranks directly on the decoded `128 × 128` block:
   - *Full block rank `>= 127` of `128`:* kills zero and low-rank blocks (eliminating stacked-$H$).
   - *All `12` off-diagonal `32 × 32` sub-blocks rank `>= 24`:* mathematically rejects *every* permutation in $S_128$, all diagonal/banded matrices, and all low-rank shifts $D + u v^T$.
   - *`16 × 16` Kronecker unfolding $K[4a+b, 4c+d] = W[32a+c, 32b+d]$ rank `>= 12`:* rejects Walsh-Hadamard $H_128$ (`rank = 1`), all $A_4 times.o B_32$ (`rank = 1`), and all $A_2 times.o B_64$ (`rank <= 4`).

#theorem([Structural Admissibility Teeth (`WeightRandomizer.lean`)], src: [`[Mechanized]` `pigeonhole_12_offdiag_perm`, `perm_total_offdiag_nnz_le_128`, `tooth_diag_plus_rank1_offdiag`, `tooth_kronecker_unfolding_rank_one`])[
  (i) Any permutation $pi in S_128$ places at most `128` total nonzeros across the `12` off-diagonal `32 × 32` blocks, so by pigeonhole at least one off-diagonal block has `<= 10 < 24` nonzeros (hence rank `<= 10 < 24`). (ii) Every off-diagonal block of $D + u v^T$ equals the rank-`<= 1` outer product $u_i v_j$ (`1 < 24`). (iii) The `16 × 16` unfolding of any $A_4 times.o B_32$ factors as $"vec"(A) "vec"(B)^T$ (rank `<= 1 < 12`).
]

Every block of real `Ternary Bonsai 2.5 27B` layer 0 passes with wide margin (`full >= 127`, `min_off32 >= 31`, `kron16 >= 15`; `[Measured: validation/results/bonsai27b_layer0_registry_ranks.json]`). Our full-width `5120 × 34816` `docs/vectors/real_bonsai27b_proof.json` verifies a `5,612 B` CBOR v2 proof + `4,160 B` `Ptq1WeightOpening` (winning block `128/128`, `32/32`, `16/16`) in `0.6–2.0 ms` in Rust and `4.5 ms` live in headless Chromium (`docs/verifier.js`), while rejecting stacked-$H$, $J_128 - I_128$ (`128/128` full, `1/32` off-diag), $H_128$ (`128/128` full, `32/32` off-diag, `1/16` Kronecker), 1-trit `PTQ1_0` flips, and `Y5[0,0] + 1` settlement forgeries. On a 32-core EPYC-Milan host (`[Measured: validation/results/stacked_cheater_binding_*_c440cd7.json]`), stacked-$H$ proofs are 100% rejected while a registry-valid zero-activation miner runs at `0.96–1.06×` honest speed—giving parity with honest mining. By Theorem `honest_dominates_iff_fee_exceeds_overhead`, honest useful mining strictly dominates self-mining whenever $kappa_"fee" > (c_"eff" - 1) E_"blk"$.

= Evaluation: Full-Width GPU Mining, Exact LPN, Two-Plane Malicious 3PC, & 30-Bit Matrix-FHE

== Fused RDNA2 Vulkan Miner (`dpw_mine.comp`) & Full 64-Layer Bonsai 27B MTP Decode

One Vulkan workgroup (`256` invocations, `24.25 KB` LDS: `4.1 KB` `sa` + `4.1 KB` `sb` + `16 KB` reduced byte tile) computes each K-slab $[A'_ell | P_ell] [W_ell ; F_(R,j)] mod p_t$ using packed `v_dot4` (`dotPacked4x8AccSatEXT`), decoding `28 B` `PTQ1_0` blocks in LDS and multiplying by scale `q` once per slab without ever materializing $B'$ or spilling tiles to VRAM. @vktbl reports median submit-to-fence times on an AMD Radeon RX 6750 XT (Mesa RADV, Vulkan 1.3.289) on real Bonsai 27B layer-0 `gate_proj` (`5120 × 17408`, 5 planes), matching the CPU miner bit-for-bit on `5/5` planes across every row.

#figure(
  tbl(
    (0.42fr, 1.18fr, 0.78fr, 0.72fr, 0.78fr, 0.74fr, 0.50fr),
    [*`M`*], [*Ticket Mode*], [*GPU ms/pl*], [*TMAC/s*], [*M tix/s*], [*CPU ms*], [*Exact*], table.hline(),
    [`128`], [Full `TurboSHAKE256`], [`13.1–14.0`], [`1.6–1.7`], [`25–27`], [`57–65`], [`5/5`],
    [`128`], [`Toeplitz-NH` + TS], [`11.1–11.7`], [`2.0–2.1`], [`30–32`], [`85–211`], [`5/5`],
    [`512`], [Full `TurboSHAKE256`], [`30.3–30.8`], [`3.0`], [`45–46`], [`241–375`], [`5/5`],
    [`512`], [*`Toeplitz-NH` + TS*], [*`23.3–24.0`*], [*`3.8–3.9`*], [*`58–60`*], [`356–484`], [*`5/5`*],
  ),
  placement: top,
  caption: [`[Measured: validation/results/vulkan_dark_pouw_gate_m{128,512}.json]` RX 6750 XT (Mesa RADV, `v_dot4`) fused `dpw_mine.comp` on real Bonsai 27B layer-0 `gate_proj` (`5120 × 17408`, 5 planes, `lq = 12`).],
) <vktbl>

*Batch-aware `TM in {16, 32, 64, 128}` & full 64-layer MTP decode (`bonsai27b_mtp_dark_gpu.json`).* Padding `T = 1..4` decode steps to `M = 128` imposed a `3.5–3.9×` padding tax (`168.4 s/tok` plain, `71.5 s/tok` MTP). Short row tiles `M = ceil(T / 16) * 16` (`Dims::rows_in_tile`, kernel variants `TM in {16, 32, 64, 128}`, GPU denoise on `A' - A`) drop full 64-layer + `248,320`-wide LM-head dark generation of `Ternary Bonsai 2.5 27B` on RX 6750 XT to *`32.8 s/tok` plain* and *`15.7 s/tok` with MTP speculative drafting* (`2.09×` speedup, `68.0%` acceptance, `T = 4` verify calls at `106.9 ms` vs. `83.4 ms` at `T = 1`, exact greedy token parity; all 70/70 sampled calls pass dual-prime settlement).

== Exact `M31` `lpn_mask` Delegation vs. 5-Plane Matrix-LWE

@lpntbl compares 5-plane `Q5` Matrix-LWE (`d = 2048` baseline) against exact `M31` `lpn_mask` delegation (`n_1 = 1024`, dual floor `<= 2^-130`, `4` pair-coheld secret probes) on real Bonsai 27B layer-0 weights (`16` threads on AMD EPYC-Milan, median of 3 reps, exact integer recovery on every entry).

#figure(
  tbl(
    (1.30fr, 0.32fr, 0.56fr, 0.56fr, 0.62fr, 0.56fr, 0.58fr, 0.56fr),
    [*Projection*], [*`T`*], [*LWE Min*], [*LPN Min*], [*LWE Onl*], [*LPN Onl*], [*LPN Off*], [*Speedup*], table.hline(),
    [`gate|up` (`5120×34816`)], [`1`], [`47.7`], [`8.8`], [`314.3`], [*`9.2`*], [`13.4`], [*`34.3×`*],
    [`gate|up` (`5120×34816`)], [`4`], [`77.9`], [`12.3`], [`347.1`], [*`13.7`*], [`26.7`], [*`25.4×`*],
    [`gate|up` (`5120×34816`)], [`16`], [`187.5`], [`31.1`], [`544.2`], [*`34.5`*], [`74.5`], [*`15.8×`*],
    [`gate|up` (`5120×34816`)], [`48`], [`502.6`], [`79.0`], [`1080.9`], [*`87.4`*], [`198.8`], [*`12.4×`*],
    [`down` (`17408×5120`)], [`1`], [`32.7`], [`6.0`], [`162.6`], [*`6.5`*], [`11.2`], [*`25.0×`*],
    [`down` (`17408×5120`)], [`16`], [`98.2`], [`20.2`], [`281.7`], [*`27.1`*], [`43.2`], [*`10.4×`*],
    [`down` (`17408×5120`)], [`48`], [`232.3`], [`48.9`], [`546.8`], [*`68.2`*], [`117.0`], [*`8.0×`*],
  ),
  placement: top,
  caption: [`[Measured: validation/results/lpn_delegate_bench_epyc_milan.json]` Real Bonsai 27B layer-0 delegation (`16T` EPYC-Milan, `lq = 12`, all timings in `ms`). `LWE Min` = 5-plane GEMM + CRT + lift; `Onl` includes settlement; `100%` exact integer match.],
) <lpntbl>

== Multi-Process Malicious Two-Plane `rns_trunc` 3PC (`80 B/elem`, `2e7707a`)

To execute inter-layer nonlinearities (`RMSNorm`, `SiLU`, Gated-DeltaNet) without a trusted dealer or single-process simulation, `bonsai27b_full_layer0_3proc` runs *three separate OS custodian processes* with malicious security with abort against one corrupt custodian. Previously, bit-dealt `trunc_v` consumed `9,976 B/elem` across `6` rounds (`96.3 GB` over 48 tokens).

Our dealer-free two-plane truncation `rns_trunc` (`crates/dark-nonlin/src/rns_trunc.rs`, `rnsgates.rs`) maintains authenticated shares modulo $M = p_61 dot M_61 approx 2^121.99$. Each custodian pair expands a `K = 119`-bit mask $w$, sets $r_(a b) = w - 2^(s-1)$ and $q_(a b) = floor(w slash 2^s)$, opens $hat(x) = x + r_01 + r_12 + r_20$ in both planes in *1 opening round* (`80.1 B/elem` measured—`124×` smaller than `trunc_v`; `320.2 B` for `mul + trunc`, `31.5×` smaller), lifts via centered CRT inside $(-M slash 2, M slash 2)$ with statistical privacy `< 2^-70` (`vb <= 48`), and outputs $floor((hat(x) + 2^(s-1)) slash 2^s) - sum q_(a b)$ (`[Mechanized]` `RnsTruncation.trunc_sound`, `opening_stat_dist_deployed`). Commit `2e7707a` further eliminates global MAC-key leakage (`MAC2`: pair-masked output openings verified under secret $Delta$ so $(Delta_0, Delta_1, Delta_2)$ never leave custodians across multi-step runs) and replaces raw-share client inputs with zero-custodian-round pair-seeded `RHOS` masks (`84–92 B/msg`). On a 32-core EPYC-Milan host (`48` tokens, full Bonsai 27B layer-0 Gated-DeltaNet + SwiGLU, 3 OS processes × 8 threads, `[Measured: validation/results/bonsai27b_3proc_rns_overhead_t48_spline_batched.json]`):

- *Total traffic:* drops *`16.77×`* from `96.31 GB` (bit-dealt) to *`5.74 GB`* (two-plane `rns_trunc` + batched `spline_v2`).
- *Wall-clock time:* drops *`7.27×`* from `496.96 s` to *`68.35 s`*, with output cosine *`0.9999992`* vs. `f64` (`max |err| = 0.0528`, client `MAC2` verified).

== Tier-2 `30`-Bit Leveled Matrix-FHE: RX 6750 XT Vulkan & Deviceless `libtpu` Pallas/Mosaic (`1ddb707`)

@fhetbl summarizes the landed 30-bit $C_127^((7))$ Matrix-FHE GPU measurements and deviceless Google `libtpu` (`jax 0.12.1`) AOT compiler audit (`1ddb707`, `notes/fhe-30bit-gpu-tpu.md`). On RX 6750 XT, all `9/9` 30-bit GPU kernels (`1,477,158 / 1,477,158` words) and all `199` 54-bit checks (`644,367,821` words, `11/11` fault mutations detected) pass bit-exact on both AMDVLK and Mesa RADV with `0 B` scratch spills across all 6 30-bit kernels (and all 15 kernels on RADV). On TPU `v5e:1x1` and `v6e:1x1`, all `8` Pallas/Mosaic AOT compilations achieve `0 B` HBM temp spills (`< 4.5 MiB` of `128 MiB` VMEM, `0` 64-bit ops, `7/7` `interpret=True` exact), eliminating `720 MiB` of intermediate HBM traffic on `gemm_pt30`.

#figure(
  tbl(
    (1.42fr, 0.88fr, 0.74fr, 0.72fr, 1.04fr),
    [*Kernel / Workload (`1ddb707`)*], [*Target / Driver*], [*Latency / Est.*], [*Spill / Exact*], [*Provenance & Gain*], table.hline(),
    [`gemm_pt32` (`5120^2 × 9216`, `swz=8`)], [RX 6750 XT AMDVLK], [*`160.66 ms`*], [`0 B` / exact], [`[Measured]` `15.04 TOP/s` (`2.64×` IC)],
    [`gemm_pt32` (`5120^2 × 9216`, `swz=8`)], [RX 6750 XT RADV], [`266.03 ms`], [`0 B` / exact], [`[Measured]` `3.21×` vs 54b `gemm_pt`],
    [`ntt32` / `slot32` (`4.72M` res.)], [RX 6750 XT AMDVLK], [*`0.293 / 0.149 ms`*], [`0 B` / exact], [`[Measured]` `3.38× / 5.23×` vs 54b],
    [`lora_forward` (54b, `K_1=8, r=8`)], [RX 6750 XT AMDVLK], [*`53.57 ms`*], [`0` mis / `644M`], [`[Measured]` `27.3×` over `24T` CPU],
    [`gemm_pt30_pallas` (`5120^2 × 9216`)], [TPU `v5e` / `v6e` AOT], [*(Mosaic)*], [*`0 B` HBM*], [`[AOT Compiled]` `-720 MiB` HBM spill],
    [`gemm_pt30_xla` (`5120^2 × 9216`)], [TPU `v5e` / `v6e` AOT], [`6.88 / 1.63 ms`], [`7/7` interp.], [`[AOT Compiled]` `89.1% / 80.8%` MXU],
  ),
  placement: top,
  caption: [Tier-2 30-bit Matrix-FHE benchmarks: `[Measured: validation/results/rx6750xt_fhe30_bench.json]` (idle RX 6750 XT) and `[AOT Compiled: validation/results/tpu_matrix_fhe_30bit.json]` (deviceless `libtpu` `jax 0.12.1`, not physical TPU wall-clock).],
) <fhetbl>

= Mechanized Verification (`Lean 4.36.0`), Limitations, and Conclusion

Across `123` files under `lean/Hfhss/`, the repository mechanizes *`1,984` theorems and lemmas* under `leanprover/lean4:v4.36.0`, with *`254` `#guard_msgs` axiom-footprint pins* in `AuditAxioms.lean` (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`). @leantbl summarizes the core theorems spanning `DarkPouw.lean`, `WeightRandomizer.lean`, `SettlementSoundness.lean`, `LpnMask.lean`, `RnsTruncation.lean`, `ActiveFhe.lean`, `C127Rescale30.lean`, and `SilentPcgAndRevocation.lean`.

#figure(
  tbl(
    (1.12fr, 2.05fr, 2.25fr),
    [*Lean Module*], [*Key `[Mechanized]` Theorems*], [*Mathematical Guarantee*], table.hline(),
    [`DarkPouw.lean` (`100` thms)], [`skinny_denoise_ring`, `prime_ozaki18_crt_injective`, `marginal_tile_uniform_bijection_mat`, `overhead_amgm`, `kernel_trick_threshold_r64`, `honest_dominates_iff_fee_exceeds_overhead`], [Exact $4 n^2 r$ denoise; `18`-prime CRT; $GL_r$ bijection; AM-GM floor; deg `>= 4` S-box; duplex fee dominance; $ZZ_256$, PVW-2, App. A & reaction-oracle teeth],
    [`WeightRandomizer.lean` (`20` thms)], [`pigeonhole_12_offdiag_perm`, `perm_total_offdiag_nnz_le_128`, `tooth_diag_plus_rank1_offdiag`, `tooth_kronecker_unfolding_rank_one`], [`PTQ1_0` block admissibility kills every permutation in $S_128$ (`<= 10 < 24` off-diag nnz), $D + u v^T$ (`rank <= 1`), and $A_4 times.o B_32$ / $H_128$ (`kron rank <= 1`)],
    [`SettlementSoundness.lean` (`26` thms)], [`m61_is_prime`, `two_prime_settlement_sound`, `settle_q5_lift_sound`, `settle_integer_gemm_error_lt_2pow_neg182`], [Lucas primality of $M_61$; dual-prime `p61^5 × M61^3` integer settlement soundness (`<= 2^-182`); range-check & single-prime teeth],
    [`LpnMask.lean` (`45` thms)], [`m31_is_prime`, `lpn_settlement_sound`, `lpn_output_exact`, `lpn_masked_y_exact`, `lpn_honest_pair_sound`, `deployed_dual_ok`], [Exact `M31` LPN sparse-noise cancellation; pair-coheld probe soundness (`<= M_31^-4 < 2^-123`); pair-`{1,2}` output masking; 8-block 64-bit witness-checked dual bounds (`<= 2^-130`, `12.7 MB` build peak)],
    [`RnsTruncation.lean` (`23` thms)], [`trunc_sound`, `opening_determines`, `xhat_wrap_free`, `opening_stat_dist_deployed`, `range_rns_sound`], [Wrap-free dealer-free truncation over $p_61 dot M_61$ (`K = 119`, `vb <= 58`); `(-2d, 2d)` error; `< 2^-70` privacy (`vb <= 48`); CRT gap & range soundness],
    [`ActiveFhe.lean` (`78` thms)], [`fingerprint_tau8_forgery_zq5`, `known_auth_forgery_fp61`, `wrap_decode_window_covers_plan`, `smudging_infeasible`], [Pre-decryption $ZZ_(Q_5)$ fingerprint soundness (`229^-8 < 2^-62`); zero-comm pair-known auth; wrap decoding; flooding smudging impossibility],
    [`C127Rescale30.lean` (`12` thms)], [`rns30_add_fits_i32`, `ckks_rescale_phase_identity`, `channel_scalar_conv_bound`, `signed_u7_i8_fits_i32_until_fold`], [30-bit `int32` add safety; exact `ModDown` phase/error; zero-$gamma_W$ channel conv; exact `u7 × i8` dot4 accumulator bound (`132,104` safe steps)],
    [`SilentPcgAndRevocation.lean` (`64` thms)], [`x5_x_5_irreducible_fp61`, silent PCG homomorphism, twin-world revocation exactness], [Rabin irreducibility of $X^5 - X - 5$ over $FF_(p_61)$; `O(len)` stream PCG linearity; counterfactual erasure exactness],
  ),
  placement: top, scope: "parent",
  caption: [Mechanized Lean `4.36.0` verification inventory across `Dark-PoUW` and its companion 3PC/FHE modules (`1,984` total theorems/lemmas in `lean/Hfhss/`, `254` `#guard_msgs` axiom pins in `AuditAxioms.lean`).],
) <leantbl>

== Remaining Boundaries and Conclusion

While the Dec 1 architecture retires earlier limitations (replacing dense `W S` bloat with `PTQ1_0`-native admissibility, single-process semi-honest simulation with 3-process malicious two-plane `rns_trunc` + `MAC2`/`RHOS`, `d = 2048` with quantum-safe `d = 2560`, and CPU-only mining/FHE with bit-exact RX 6750 XT Vulkan kernels), four genuine open boundaries remain:

1. *Average-case hardness & zero-activation parity:* As in [KSW25], fine-grained `1 + o(1)` hardness of noisy tiled GEMM over registered admissible weights remains an average-case hypothesis. While `PTQ1_0` admissibility blocks stacked-$H$, permutation, diagonal, banded, shift, and Kronecker shortcuts, zero-activation mining on a real registered weight matches honest MAC count (`0.96–1.06×`), so binding yields parity rather than a circuit lower bound, and weight registry governance sits outside the proof system.
2. *Physical TPU hardware execution:* All `v5e`/`v6e` Matrix-FHE figures come from real deviceless Google `libtpu` AOT compilation (`tpu_matrix_fhe_30bit.json`); measuring wall-clock throughput on physical TPU silicon remains future work.
3. *Non-colocated multi-layer WAN bandwidth:* Because untrusted miners hold no secret key to evaluate inter-layer `SiLU`/`RMSNorm` without 3PC custodians, multi-layer LLM prefill targets datacenter-colocated 3-custodian enclaves (`100–400 GbE` LAN) rather than 64-layer WAN client ping-pong (`~85 GB/query`), while 1-shot linear projections and Tier-2 leveled FHE run in one round over WAN.
4. *Non-succinct strip proofs:* `WinningTileProof` + `Ptq1WeightOpening` are `O(r)` bytes (`9.8 KB` combined at full `5120 × 34816`) and verify in $O(r^2)$ (`0.6–2 ms` Rust, `4.5 ms` JS), trading sublinear proof asymptotics for zero SNARK prover overhead inside the mining loop.

Together, `PTQ1_0`-native weight binding, fused `TM = 16` RDNA2 Vulkan mining, quantum-safe `d = 2560` Matrix-LWE with verify-before-decrypt `v2` settlement, exact `M31` `lpn_mask` delegation, malicious two-plane `rns_trunc` 3PC, and 30-bit GPU/TPU Matrix-FHE establish an end-to-end, machine-checked foundation for confidential proof-of-useful-work at 27B scale.

== References

#set par(hanging-indent: 1.4em, justify: false)
#text(size: 8.0pt)[
[Bas26] S. Basu. *The Usefulness Gap in Proof-of-Useful-Work: Empirical Evidence from Pearl's `24 EH/s` `cuPOW` Mainnet.* arXiv:2606.04819, Jun 2026.

[BRSV17] M. Ball, A. Rosen, M. Sabin, P. N. Vasudevan. *Proofs of Useful Work.* IACR ePrint 2017/203, 2017.

[CKS26] H. Choe, H. Kang, D. Stehlé. *On `IND-CPA-D` Security of Exact and Approximate Homomorphic Encryption.* ACM CCS, ePrint 2026/2546, 2026.

[HS26] G. Hull, O. Sattath. *Useful Work Can Increase Energy Use.* arXiv:2611.13131, Nov 2026.

[KSW25] I. Komargodski, R. Schen, O. Weinstein. *Proofs of Useful Work from Matrix Multiplication.* arXiv:2504.09971, Apr 2025.

[LMSS22] B. Li, D. Micciancio, M. Schultz, J. Sorrell. *Securing Approximate Homomorphic Encryption Using Differential Privacy (`IND-CPA-D`).* CRYPTO 2022.

[OOY24] H. Ootomo, K. Ozaki, R. Yokota. *DGEMM on Integer Matrix Multiplication Unit.* IJHPCA, 2024 (arXiv:2306.11975).

[OUI25] K. Ozaki, Y. Uchino, T. Imamura. *Ozaki Scheme II: A GEMM-Oriented Emulation of Floating-Point Matrix Multiplication Using an Integer Modular Technique.* arXiv:2504.08009, 2025.

[Pas26] R. Pass. *The Economics of Proof-of-Useful-Work (`Bitconia`, `Fortessia`, and `Duplexia`).* arXiv:2606.06700, Jun 2026.

[PVW08] C. Peikert, V. Vaikuntanathan, B. Waters. *A Framework for Efficient and Composable Oblivious Transfer.* CRYPTO 2008.

[VZ25] V. Vaikuntanathan, O. Zamir. *Improving Algorithmic Efficiency via Planted Trapdoored Matrices.* ACM-SIAM SODA 2026 (arXiv:2502.13065).
]
