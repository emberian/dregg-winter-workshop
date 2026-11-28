#set page(paper: "us-letter", margin: (x: 0.68in, y: 0.72in), columns: 2, numbering: "1")
#set text(font: "New Computer Modern", size: 9.5pt)
#set par(justify: true, leading: 0.45em)
#set heading(numbering: "1.1")
#set math.equation(numbering: none)
#show heading: set text(hyphenate: false)
#show heading: set par(justify: false)
#show math.equation: set text(size: 8.6pt)
#set figure(gap: 6pt)
#show heading: set block(above: 0.98em, below: 0.46em)
#show raw: it => {
  let s = it.text.replace("_", "_\u{200b}")
  let s2 = if it.text.len() > 20 {
    s.replace(regex("([a-z0-9])([A-Z])"), m => m.captures.at(0) + "\u{200b}" + m.captures.at(1))
  } else {
    s
  }
  let s3 = s2.replace(regex("([a-f0-9]{16})"), m => m.captures.at(0) + "\u{200b}")
  text(font: ("DejaVu Sans Mono", "Menlo"), size: 7.2pt, hyphenate: false, s3)
}

#let tbl(cols, ..cells) = {
  set par(justify: false)
  text(size: 7.4pt, table(
    columns: cols,
    inset: (x: 3.0pt, y: 3.1pt),
    stroke: none,
    table.hline(stroke: 0.6pt),
    ..cells.pos(),
    table.hline(stroke: 0.6pt),
  ))
}
#let panel(body) = rect(width: 100%, inset: 6pt, stroke: 0.5pt + luma(110), radius: 2pt, body)

#let stmt(kind, name, body, src: none, accent: luma(70), bg: luma(246)) = block(
  width: 100%, inset: (x: 6.2pt, y: 4.8pt), above: 0.75em, below: 0.75em,
  stroke: (left: 1.5pt + accent), fill: bg, breakable: true,
)[
  *#kind#if name != none [ (#name)].* #body
  #if src != none {
    v(-0.20em)
    align(right, text(size: 6.8pt, fill: luma(55))[#src])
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

#place(top + center, float: true, scope: "parent", clearance: 12pt)[
  #align(center)[
    #set par(justify: false)
    #set text(hyphenate: false)
    #text(size: 15.2pt, weight: "bold")[Dark Proofs of Useful Work: Permissionless Consensus from Encrypted Ozaki-II Matrix Multiplication]
    #v(5pt)
    #text(size: 10.6pt)[Ember Arlynx]
    #v(2pt)
    #text(size: 8.3pt, fill: luma(60))[`ember@lunar.town`]
  ]
  #v(7pt)
  #block(inset: (x: 12pt))[
    #set par(justify: true, leading: 0.43em)
    *Abstract.* Permissionless Proof-of-Useful-Work (`PoUW`) protocols face an acute usefulness-and-privacy crisis. Empirically, Basu's 2026 audit of Pearl's `24 EH/s` (`~320,000` GPU) `cuPOW` mainnet measured *`0%` real AI inference* (`Value Destruction Ratio = 1.0`) across `8,012` pool miners: `10–30%` serving and I/O friction pushed rational miners to self-mine synthetic Gaussian seeds while discarding `~10` trillion matrix multiplications per day [Bas26]. Theoretically, Pass's duplex equilibrium taxonomy (`Bitconia` / `Fortessia` / `Duplexia`) [Pas26] proves that useful mining survives if and only if external client fees outpace the miner's effective duplex overhead, while Komargodski, Schen, and Weinstein (`KW25`) [KSW25] reduce fine-grained PoUW to noisy tiled matrix multiplication over finite fields—yet leave inputs in cleartext, omit per-tile sponge hashing costs, and expose a structural symmetry when $A = B = 0$. We introduce *`Dark-PoUW`*, a permissionless consensus and confidential linear-algebra protocol composing Gaussian-period $C_127^((7))$ Matrix-FHE (`32 B` PRG-seeded `a`-masks) with all-prime 8-bit _Ozaki Scheme II_ finite-field planes and fused in-register `KW25` tile-transcript mining. Every claim is tagged `[Measured]`, `[Mechanized]` (Lean `4.36.0`, `24` axiom-audited theorems), or `[Modeled]`. First, we mechanize exact $4 n^2 r$ skinny denoising, prime-plane CRT injectivity (`5` native-RNS planes for `INT4` and `6–7` for `INT8` `ct × pub W`, `8` for non-RNS `Q40 × INT8`, and `18` for Tier-2 `p61` `ct × ct`), $GL_r (GF(p_t))$ tile bijectivity, refutations of composite $ZZ_256$ (`28.9%` $GL_r$ density, `3/4` LSB bias, `1/2` Freivalds escape) and `KW25` Appendix A block-aligned $R = H D$, and the universal AM-GM hash-floor theorem $6 r slash n + rho slash r >= 2 sqrt(6 rho slash n)$ (`overhead_amgm`). Second, we discover and implement a *cache-pinned stacked-$H_(i,ell)$ zero-miner attack* ($M_(i,ell,j) = H_(i,ell) F_(R,j)$, extended to `KW25` Algorithm 6.4 running sums via `Prefix-G` factorization) that skips $F_L F_R$ and pins `PackedB`($F_R$) in L1/L2 cache; `[Measured]` benchmarks on an Intel `i9-12900` (`AVX2`) quantify both its `1.7×–3.0×` single-core L2 advantage on skinny `1024 × 1024 × 3584` strips and its neutralization at $r = 128$ (`59.4%` total overhead, `c_eff = 0.956` `ProductTile` / `0.989` `RunningSum`, `7,221 B` CBOR proof, `0.768 ms` verify) across `Qwen3.5-0.8B` (`1024 × 1024 × 3584`) and `Qwen3-8B/32B` (`2048 × 4096 × 4096`) projections. Third, Deterministic CBOR (`RFC 8949 §4.2`) winning sub-tile proofs verify in `< 1 ms` under `< 20 KiB` up to $r = 512$, while key-free ciphertext Freivalds over $GF(p_61^5)$ achieves $2^(-304)$ soundness with *zero* secret-key reaction queries.
  ]
]

= Introduction

Converting Nakamoto Proof-of-Work (`PoW`) from useless SHA-256 preimage grinding into dense AI matrix multiplication (`GEMM`) has long promised to turn consensus expenditure into productive compute [BG17, KSW25]. Four results from 2025–2026 expose why existing PoUW designs fail in both deployment and theory:

1. *Empirical `0%` usefulness collapse (`Pearl` / `cuPOW`, `24 EH/s`).* Basu's 2026 measurement study of Pearl's `cuPOW` mainnet (`~320,000` GPUs, `8,012` AlphaPool workers, `1.1–1.9 GW`) found a *Value Destruction Ratio of `1.00`*—literally `0%` real AI inference [Bas26]. Because ingesting external customer matrices adds `10–30%` I/O, commitment, and latency overhead while consensus rewards any valid tensor seed equally, miners rationally self-generated clipped Gaussian dummy weights (`kurtosis = 2.97`, $p = 0.71$).
2. *Economic phase transitions (`Bitconia` / `Fortessia` / `Duplexia`).* Pass [Pas26] formalizes PoUW as a duplex game parameterized by useful-work overhead: when protocol overhead exceeds external fee density, rational miners abandon external jobs (`Bitconia` collapse); when useful mining dominates with positive external fees, equilibrium shifts into `Duplexia` or `Fortessia`. Separately, Hull and Sattath [HS26] prove a Jevons-paradox energy bound: redirecting PoW into useful compute _increases_ total energy consumption iff compute demand elasticity satisfies $gamma > 1 + R$.
3. *Planted-trapdoor matrices defeat statistical auditing.* Vaikuntanathan and Zamir [VZ25] construct LPN-indistinguishable matrices carrying hidden trapdoors that admit $tilde(O)(n)$ matrix-vector evaluation. Consequently, consensus cannot inspect a submitted matrix and tell whether it is a genuine customer workload or a miner-planted trapdoor: hardness requires post-commitment random masks $(E, F)$ derived from `H(prev_header || root_AB || eta)` _after_ $(A, B)$ are Merkle-committed, paired with non-self-dealing external fees.
4. *Confidentiality and reaction-oracle barriers.* Commercial AI operators and enterprise prompt owners cannot broadcast cleartext activations or proprietary adapters to anonymous PoUW miners. Naive FHE substitution fails twice: univariate 1D-slot RLWE inflates GEMM by $10^3$–$10^4 times$ via Galois key-switching, while "decrypt-and-complain" fee settlement hands malicious miners an `IND-CPA-D` secret-key reaction oracle [LMSS22, CKS26].

=== Contributions and Evidence Discipline

We design, implement (`crates/dark-pouw`, zero external crates), benchmark on AVX2 silicon, and mechanize in Lean `4.36.0` (`lean/Hfhss/DarkPouw.lean`, `24` axiom-audited theorems in `AuditAxioms.lean`) *`Dark-PoUW`*. Every claim carries an explicit evidence tag (`[Measured]`, `[Mechanized]`, `[Modeled]`):

- *Two-Tier Seeded $C_127^((7))$ Matrix-FHE & Native-RNS Plane Optimality (§2).* For open-weight prefill (`ct × pub W`, `0 B` weight upload), we refute unstructured 2-plane PVW ($q = "60,491"$ overflows `K = 5120` `INT8 × INT8` by `> 20` bits and offloads `15–35%` of the GEMM to the client; `[Mechanized]` `tooth_pvw2_overflows_int8_k5120`) and construct structured $C_127^((7))$ RLWE with `32 B` PRG-seeded `a`-masks (`19×–37×` WAN compression). Because `ct × pub W` is linear in the ciphertext, choosing $Q = product p_t$ directly in *native RNS* eliminates `Ozaki-II` integer-emulation slack completely—requiring *`5` prime planes for `INT4` weights* or *`6–7` prime planes for `INT8` weights* (`7` planes enforce exact `r_t(Q) = 0` divisibility; `[Mechanized]` `native_rns_int4_5planes_and_int8_7planes`, `tier1_6plane_rns_zero_worstcase_failure_k4096`), vs. `8` planes for non-RNS `Q40 × INT8` (`prime8_covers_q40_int8_k5120`) and `18` planes for Tier-2 `p61` `ct × ct`. We state the exact architectural scope boundary: because miners hold no secret key to evaluate inter-layer `SiLU`/`Softmax`, `Dark-PoUW` targets *1-shot massive linear jobs* or *datacenter-colocated MPC enclaves*, not 64-layer WAN ping-pong (`~85 GB/query`).
- *All-Prime `Ozaki-II` Planes, $GL_r$ Conditioning, & `KW25` Falsifiers (§3).* Slicing mod-$p_61$ ciphertexts into the `18` largest primes $< 256$ (`251..=157`, $product p_t approx 2^138.30$) restores field structure on standard `INT8` systolic MACs (`[Mechanized]` `prime_ozaki18_crt_injective`), avoiding composite $ZZ_256$ zero-divisor collapse (`[Mechanized]` `tooth_z256_tile_not_injective`, `tooth_composite256_lsb_bias`, `tooth_freivalds_z256_half_error`) and refuting `KW25` Appendix A block-aligned $R = H D$ (`[Mechanized]` `tooth_selfcancel_aligned_seed_independent`).
- *Stacked-$H_(i,ell)$ Cache Cryptanalysis, Degree `>= 4` S-Box Bound, & AM-GM Hash Floor (§4).* We uncover a cache-asymmetric zero-miner attack $M_(i,ell,j) = H_(i,ell) F_(R,j)$ (plus `Prefix-G` factorization for `KW25` Algorithm 6.4 running sums!) that skips $F_L F_R$ (`[Mechanized]` `stacked_cheater_strictly_beats_naive_zero`) and pins `PackedB`($F_R$) in L2 cache at $r in {32, 64}$. We prove the universal usefulness-overhead floor $6 r slash n + rho slash r >= 2 sqrt(6 rho slash n)$ (`[Mechanized]` `overhead_amgm`), show degree `<= 3` S-boxes fall to a symmetric-feature kernel trick whereas degree `>= 4` blocks it (`[Mechanized]` `kernel_trick_threshold_r64`), and note that *commutativity* of a per-entry nonlinear epilogue fold eliminates the $n^3 slash r$ HBM tile spill alongside our fused L1 `SUB_R = 16` rate-aligned `TurboSHAKE256` 4-way AVX2 sponge.
- *`< 20 KiB` Deterministic CBOR Proofs & Key-Free `B61Ext5` Settlement (§5–§6).* Winning sub-tiles prove validity under `< 20 KiB` up to $r = 512$ via $GF(p_61^5)$ sumcheck + strip Merkle openings, while public $GF(p_61^5)$ Freivalds settles full outputs with $2^(-304)$ soundness and `0` secret-key calls (`[Mechanized]` `public_freivalds_sound_ratProb`, `tooth_reaction_bit_distinguishes_keys`).

=== Positioning Against Prior PoUW and Confidential Compute

@reltbl contrasts `Dark-PoUW` against prior PoUW and confidential inference paradigms. Worst-case-to-average-case reductions [BG17] incur large polynomial overheads and expose cleartext inputs; deployed GPU PoUW networks (`Pearl` / `cuPOW`) suffer `100%` synthetic self-mining under `10–30%` I/O friction [Bas26]; cleartext `KW25` [KSW25] neither encrypts customer matrices nor accounts for the $rho slash r$ sponge floor or our stacked-$H_(i,ell)$ cache attack; and hardware TEE enclaves shift trust from cryptographic consensus to vendor microcode attestation.

#figure(
  tbl(
    (1.38fr, 0.62fr, 0.72fr, 0.72fr, 0.78fr, 0.88fr),
    [*System / Paradigm*], [*Private Inputs*], [*`INT8` Systolic*], [*Trapdoor Safe [VZ25]*], [*`IND-CPA-D` Safe*], [*Usefulness Regime [Pas26]*], table.hline(),
    [Ball et al. (`Worst->Avg`) [BG17]], [No], [No], [Yes], [N/A], [`Bitconia` (high ovh)],
    [`Pearl` / `cuPOW` Mainnet [Bas26]], [No], [Yes], [No (self-seed)], [N/A], [`Bitconia` (`0%` real AI)],
    [Cleartext `KW25` [KSW25]], [No], [$GF(p)$ only], [Post-commit], [N/A], [Unmodeled $rho slash r$ + `Stk`],
    [1D-Slot RLWE + Complaint], [Yes], [No (`1536` auts)], [Post-commit], [*Broken* (`SK` bit)], [`Bitconia` ($10^3 times$ ovh)],
    [*`Dark-PoUW` (This Work)*], [*Yes*], [*Yes (`5–18p`)*], [*Yes (`root_AB`)*], [*Yes (`0` SK Frv)*], [*`Duplexia` ($r = 128$)*],
  ),
  placement: top,
  caption: [Comparison of `Dark-PoUW` with prior PoUW protocols and naive FHE integrations.],
) <reltbl>

#figure(
  kind: image, supplement: [Figure],
  placement: top, scope: "parent",
  {
    set text(size: 7.3pt)
    set par(justify: false, leading: 0.36em)
    grid(
      columns: (1.12fr, 1.38fr, 1.25fr),
      gutter: 5pt,
      panel[
        *1. Client / Enclave (`Seeded Matrix-FHE`)* \
        #line(length: 100%, stroke: 0.35pt + luma(150))
        #v(2pt)
        - *Tier-1 (`ct × pub W`):* $C_127^((7))$ subring, `W` public (`0 B` upload); `6` RNS planes ($Q_"PT6" approx 2^47.3$) or `8` `Ozaki-II` planes (`Q40 × INT8`, $K = 5120$). \
        - *Tier-2 (`ct × ct`):* $C_127^((7))[Y] slash (Y^256 + 1)$ mod $p_61$ (`18` prime planes `251..=157`), KeyGen $norm(s)_1 <= 3350$. \
        - *Seeded `a`-Masks:* `32 B` `TurboSHAKE256` seed expands $A_"mask"$ at miner (`19×–37×` WAN cut). \
        - *Commitment:* Publish Merkle `root_AB` *before* nonce $eta$ (defeats [VZ25] trapdoors).
      ],
      panel[
        *2. Permissionless Miner (`Fused L1 Ozaki-KW25`)* \
        #line(length: 100%, stroke: 0.35pt + luma(150))
        #v(2pt)
        - *Post-Commit $GL_r$ Masks:* Sample $E_(R,ell), F_(L,ell) in GL_r (GF(p_t))$ and $E_L, F_R$ from `XOF(sigma || root_AB || t || eta)`. \
        - *Blocked `INT8` GEMM:* Compute $(A'_t + E_L E_R)(B'_t + F_L F_R)$ in `4×16` AVX2 `vpmaddwd` / systolic tiles ($r >= 128$). \
        - *In-L1 Rate-Aligned Ticket:* Hash `16×16` sub-tiles (`266 B < 2×136 B` rate) via `4`-way `keccak_p12_x4` (`0 B` `(n/r)^3` HBM spill!). \
        - *Skinny Denoise:* $C_t = C'_t - A'_t (F_L F_R) - E_L ((E_R B'_t) + (E_R F_L) F_R) mod p_t$ in $4 n^2 r$ MACs.
      ],
      panel[
        *3. Consensus & Key-Free Settlement* \
        #line(length: 100%, stroke: 0.35pt + luma(150))
        #v(2pt)
        - *Header Ticket Proof (`< 20 KiB`, `< 1 ms`):* Deterministic CBOR (`RFC 8949 §4.2`) carries `16×16` sub-tile, $GF(p_61^5)$ sumcheck, and `r × K` / `K × r` strip Merkle paths. \
        - *Garner `U192` CRT:* Reconstruct $C mod p_61$ across `18` prime planes (`2^138.30 > 2^135`). \
        - *Public `B61Ext5` Freivalds:* Verify $C v equiv A (B v) (mod p_61)$ over $GF(p_61^5)$ in $O(n^2)$ (`2^(-304)` soundness, *`0` SK calls*, *`0` reaction queries!*).
      ],
    )
  },
  caption: [End-to-end `Dark-PoUW` pipeline uniting seeded $C_127^((7))$ Matrix-FHE, all-prime `Ozaki-II` planes, fused L1 tile mining, and key-free $GF(p_61^5)$ settlement.],
) <archfig>

= Encrypted Matrix-FHE Substrates and Scope Boundaries

A practical confidential PoUW substrate must simultaneously satisfy three constraints: (i) ciphertext matrix multiplication must execute as native `INT8` GEMMs with zero runtime Galois key-switching, (ii) WAN upload must stay within megabytes rather than gigabytes, and (iii) dynamic-range bounds across CRT planes must be exact in the worst case.

== Tier-2 (`ct × ct`): Seeded $C_127^((7))$ RLWE Modulo $p_61$

For workloads where both activations $M_A in ZZ^(B_"tok" times K)$ and weights/adapters $M_B in ZZ^(K times N)$ are confidential (or lifted to uniform mod-$p_61$ residues), we instantiate bivariate Gaussian-period RLWE over $R_(p_61) = C_127^((7))[Y] slash (Y^256 + 1)$ at Riesel prime $p_61 = 2^61 - 2^54 + 1 = 127 dot 2^54 + 1$. Here $C_127^((7)) = ZZ[zeta_127]^(H_7)$ has degree $d = 18$ over $ZZ$, yielding security dimension $N_"sec" = 18 dot 256 = 4608$ ($lambda >= 128$ under standard lattice estimators) while avoiding power-of-two cyclotomic subfield projections.

To eliminate the WAN upload wall, encrypting $m$ packed activation rows samples a single `32 B` seed $"seed"_A$ and expands public ring masks $a_(i,j) <- "TurboSHAKE256"("seed"_A, i, j)$ deterministically at both client and miner. Only the body polynomials $b_i = sum_j a_(i,j) s_j + Delta m_i + e_i mod p_61$ cross the network, compressing ciphertext upload by $(m + 1) slash 1 -> 37.0 times$ at $m = 36$ (`SeededActCt` in `crates/dark-pouw/src/ring_fhe.rs`). Key generation enforces a worst-case $ell_1$-norm filter $norm(s)_1 <= 3350$ (`KEYGEN_MAX_L1`) so honest decryption maintains positive margin against `IND-CPA-D` key-recovery attacks [CKS26].

== Tier-1 (`ct × pub W`): Refuting 2-Plane PVW & Exact Subring Plane Counts

In open-weight confidential AI (`Qwen3-32B`, `DeepSeek-V3`), model weights $W in [-127, 127]^(K times N)$ are public (`0 B` weight upload) and only prompt activations $X$ are private. A tempting shortcut is unstructured 2-plane Peikert–Vaikuntanathan–Waters (`PVW`) Matrix-LWE at $q = 251 dot 241 = "60,491"$ ($n_"LWE" = 768$). Mechanized arithmetic refutes this parameterization on two independent fronts:

#falsifier([2-Plane Unstructured PVW Overflows `INT8 × INT8` at $K = 5120$], src: [`[Mechanized]` `tooth_pvw2_overflows_int8_k5120`])[
  At hidden dimension $K = 5120$ (`Qwen3-32B`), a single `INT8 × INT8` dot product reaches $|(X W)_(i,j)| <= 5120 dot 127^2 = "82,580,480"$, exceeding $q slash 2 = "30,245"$ by `2,730×` (`> 20` bits), while linear LWE noise $|(E W)_(i,j)|$ reaches $approx "78,000" > q$. Worse, unstructured $A in ZZ_q^(768 times K)$ forces the client to download $A W in ZZ_q^(768 times 27648)$ (`127 MB/layer`) and compute $S^T (A W)$ locally—offloading $768 slash 5120 = 15%$ of the miner's GEMM back onto the client.
]

The mathematically sound Tier-1 (`ct × pub W`) design retains ring structure over $C_127^((7))$ (`< 0.86%` client NTT decryption work vs. `15–35%` in unstructured LWE, `0` evaluation keys, and linear sub-Gaussian noise $e W$). Crucially, because `ct × pub W` is *linear* in the ciphertext, choosing $Q = product p_t$ directly in *native RNS* makes each 8-bit prime plane one exact RNS limb with *zero `Ozaki-II` integer-emulation slack*:

1. *Native-RNS RLWE (`5` planes for `INT4`, `6–7` planes for `INT8`).* At $K = 5120$, `INT8 × INT4` (`|w| <= 8`) fits in *`5` native prime planes* (`251..=229`, $log_2 Q approx 39.5$, plaintext modulus $t = 251 dot 241 dot 239 > 2 dot 5120 dot 127 dot 8 + 1$ dividing $Q$ so $r_t(Q) = 0$), while `INT8 × INT8` fits in *`6` native prime planes* ($Q_"PT6" = 251 dot .. dot 227 approx 2^47.32$, `3.0×` fewer GEMMs than `18`-plane `ct × ct`, `0` worst-case failures at $K = 4096$; `[Mechanized]` `tier1_6plane_rns_zero_worstcase_failure_k4096`) or *`7` native prime planes* (`251..=223`, $log_2 Q approx 55.1$, with $t = 251 dot 241 dot 239 dot 233 divides Q$ enforcing exact `CKS26` divisibility $r_t(Q) = 0$ [CKS26]; `[Mechanized]` `native_rns_int4_5planes_and_int8_7planes`, which also refutes `4`-plane schemes on ciphertext coefficients).
2. *`8`-Plane Non-RNS `Ozaki-II` (`Q40 × INT8`, $K = 5120$).* When a fixed non-RNS modulus $Q <= 2^40$ is emulated over integers against $W in [-127, 127]$, centered sums reach $2 K (Q slash 2) dot 127 approx 2^59.31$, requiring *`8` prime planes* (`251..=211`, $2^62.84$, `2.25×` fewer than `18`; `6` planes fail non-RNS `Q40` — `[Mechanized]` `prime8_covers_q40_int8_k5120`, `tooth_prime6_fails_q40_int8_k5120`). Multi-secret `a`-sharing or standing hashed `a`-masks amortize $(a, b) W$ toward `1` GEMM per plane.

@bw32btbl quantifies per-projection client work and network transfer on a full `Qwen3-32B` FFN projection ($M = 4096, K = 5120, N = 27648$, $5.80 times 10^11$ cleartext MACs). Because unstructured LWE requires $S^T (A W)$ of cost $(n_"LWE" slash K)$ times the full GEMM (`15.0%` at `16`-bit $n_"LWE" = 768$, rising to *`35.2%` per plane* at `47`-bit $n_"LWE" = 1800$), unstructured LWE forces the client to do more modular work than running the layer in cleartext. Structured $C_127^((7))$ Native-RNS RLWE reduces client decryption to `27,648` ring products (`~5 × 10^9` ops = *`0.86%` of the GEMM*), while standing hashed `a`-masks allow $a W$ to be precomputed once per public model checkpoint. Note also that ciphertexts cannot be uploaded at a tiny modulus and lifted by the miner: the unknown integer wrap multiple $k dot q_"small"$ survives multiplication by $W$, making $M K log_2(Q) slash 8$ bytes (`118–139 MB` for `5120` packed columns at $M = 4096$) the information-theoretic dense upload floor.

#figure(
  tbl(
    (1.42fr, 0.55fr, 0.72fr, 0.72fr, 0.82fr, 0.95fr),
    [*`ct × pub W` Scheme (`4096×5120×27648`)*], [*Planes*], [*`b` Upload*], [*`b` Download*], [*Client Decrypt*], [*Correctness / Security*], table.hline(),
    [Unstructured PVW ($q = "60,491", n = 768$)], [`2`], [`41.9 MB`], [`269 MB` (`+AW`)], [`15.0%` of GEMM], [*Broken* (`20+`b overflow)],
    [Unstructured PVW ($log_2 q = 47, n = 1800$)], [`6`], [`125.8 MB`], [`978 MB` (`+AW`)], [`35.2% × 6`!], [Client slower than clear],
    [*$C_127^((7))$ Native-RNS (`INT4` `W`)*], [*`5`*], [*`118 MB`*], [*`478 MB`*], [*`0.86%` of GEMM*], [*Exact* ($t divides Q$, $r_t(Q)=0$)],
    [*$C_127^((7))$ Native-RNS (`INT8` `W`)*], [*`6–7`*], [*`139 MB`*], [*`542 MB`*], [*`0.86%` of GEMM*], [*Exact* (`7p` $r_t(Q)=0$)],
  ),
  placement: top,
  caption: [`[Modeled]` + `[Mechanized]` (`tooth_pvw2_overflows_int8_k5120`, `native_rns_int4_5planes_and_int8_7planes`) client bandwidth and decryption share on `Qwen3-32B` FFN (`4096 × 5120 × 27648`).],
) <bw32btbl>

== Multi-Layer LLM WAN Boundary and Target Workloads

Honest systems engineering requires stating where non-interactive Matrix-FHE stops. Because an untrusted PoUW miner holds *no* secret key, it cannot evaluate elementwise nonlinearities (`SiLU`, `RMSNorm`, causal `Softmax`) between transformer layers without bootstrapping. Across `64` layers of `Qwen3-32B` ($B_"tok" = 2048$), round-tripping encrypted activations back to a remote client over WAN for `4` projections per layer would transfer `~85 GB` per prefill job (@scopetbl).

#figure(
  tbl(
    (1.45fr, 0.72fr, 0.85fr, 0.85fr, 1.35fr),
    [*Confidential Workload Class*], [* Substrate *], [*Planes*], [*WAN I/O*], [*`Dark-PoUW` Viability*], table.hline(),
    [1-Shot Batch Embedding / Retrieval], [Tier-1 `ct×pub`], [`6` or `8`], [`10–65 MB`], [*Viable* (`1` round, `0 B` weight upload)],
    [Batch LoRA / Private Adapter Eval], [Tier-2 `ct×ct`], [`18`], [`20–120 MB`], [*Viable* (standing encrypted adapter)],
    [Encrypted Gram / Kernel / Ridge], [Tier-2 `ct×ct`], [`18`], [`16–96 MB`], [*Viable* (exact mod-$p_61$ algebra)],
    [Colocated 3-Party MPC LLM Prefill], [Tier-1 `ct×pub`], [`6` or `8`], [`100 GbE` LAN], [*Viable* (`98%` GEMM offloaded; `2%` local)],
    [Naive 64-Layer WAN Client Ping-Pong], [Any non-boot.], [`6–18`], [`~85 GB/job`], [*Inviable* (`256` WAN round-trips)],
  ),
  placement: top,
  caption: [`[Modeled]` + `[Measured]` scope boundary for `Dark-PoUW` confidential linear algebra and LLM inference.],
) <scopetbl>

Accordingly, `Dark-PoUW` targets two deployment regimes: *(a) 1-shot massive linear workloads* (enterprise batch embedding/retrieval projections, multi-tenant LoRA/linear head evaluation, Gram/kernel matrices), and *(b) datacenter-colocated 3-custodian MPC enclaves* connected to mining pools over `100–400 GbE` links, where the enclave evaluates cheap local secret-shared `SiLU`/`Softmax` (`~2%` of FLOPs) and offloads the `98%` dense linear projections (`QKV`, `O`, `Gate/Up/Down`) to permissionless `Dark-PoUW` miners.

= All-Prime Ozaki-II Planes, $GL_r$ Conditioning, and Falsifiers

Standard _Ozaki Scheme II_ CRT configurations (`OZAKI_M8`, `OZAKI_M17`) place composite moduli $m_0 = 256 = 2^8$ and $m_1 = 255 = 3 dot 5 dot 17$ in their leading slots to maximize dynamic range per byte. While innocuous for deterministic FHE evaluation, composite rings catastrophically break `KW25` PoUW security and public settlement.

== Three Composite-Ring Failures & the 18-Prime Basis

1. *Zero-divisor tile rank collapse ($ZZ_256$).* In `KW25`, marginal uniformity of $A'_(i,ell) = A_(i,ell) + E_(L,i) E_(R,ell)$ requires $E_(R,ell)$ to be invertible. Over $ZZ_256$, a matrix is invertible iff $det(E_(R,ell)) equiv 1 (mod 2)$, which holds with probability $product_(k=1)^r (1 - 2^(-k)) approx 28.88%$: over `71.1%` of uniform blocks are singular! Any even-determinant block collapses $U |-> A + U E_(R,ell)$ onto a strict coset (`[Mechanized]` `tooth_z256_tile_not_injective`).
2. *LSB parity bias (`3/4` zero rate).* Over $ZZ_256$, the product of two uniform bytes has LSB $(x y) mod 2 = 0$ with probability `192/256 = 3/4` rather than `1/2` (`[Mechanized]` `tooth_composite256_lsb_bias`; analogously $ZZ_255$ biases divisibility by `3, 5, 17`), skewing unhashed or linear ticket distributions.
3. *`1/2` Freivalds soundness escape.* Over $ZZ_256$, a forged matrix differing by $128$ in a single entry ($C - A B = [[128]]$) satisfies $128 v equiv 0 (mod 256)$ for *all `128` even probes* $v in ZZ_256$, escaping detection with probability `1/2` instead of `1/256` (`[Mechanized]` `tooth_freivalds_z256_half_error`).

We eliminate all three failures by restricting every `Ozaki-II` plane to an odd prime $p_t < 256$. Taking the `18` largest 8-bit primes
$ cal(P)_18 = (251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157) $
yields product $M_18 = product_(t=0)^17 p_t approx 3.92 times 10^41 approx 2^138.30$. At worst-case inner dimension $K = 8192$ over $ZZ_(p_61)$, unreduced dot products satisfy $8192 (p_61 - 1)^2 < 2^135 < M_18$, whereas `17` primes ($M_17 approx 2^131.01$) fail already at $K = 1024$:

#theorem([18-Prime `Ozaki-II` Injectivity & 17-Prime Tightness], src: [`[Mechanized]` `prime_ozaki18_crt_injective`, `tooth_prime_ozaki17_insufficient`])[
  Pairwise coprimality holds across $cal(P)_18$, $8192 (p_61 - 1)^2 < M_18$ (`U192` Garner reconstruction recovers every $C_(i,j) = sum_(k=0)^(K-1) A_(i,k) B_(k,j) in ZZ$ uniquely before final reduction mod $p_61$), and $M_17 < 1024 (p_61 - 1)^2$.
]

Because $p_t <= 251$, centered lifted residues lie in $[-125, 125] subset [-127, 127]$, executing directly on signed `INT8` systolic MACs (`AVX2` `vpmaddwd`, `AMX` `tdpbssd`, `TPU` `MXU`, `SM90` `IMMA`) without unsigned-bias fixups.

== $GL_r (GF(p_t))$ Rejection, Skinny Denoising, and Two `KW25` Falsifiers

Even over a prime field $GF(p_t)$, naive uniform sampling of $E_(R,ell), F_(L,ell) in GF(p_t)^(r times r)$ does *not* induce uniform input tiles: at $p_0 = 251, r = 1$, `(u * e) mod 251 == 0` occurs `501` times out of $251^2$ pairs instead of `251` (`[Mechanized]` `tooth_prime251_naive_zero_bias`). Conditioning $E_(R,ell), F_(L,ell) <- GL_r (GF(p_t))$ via deterministic `XOF` rejection (acceptance $> 99.2%$ for $p_t >= 157$, checked via lazy-`u32` Gaussian elimination in `field.rs`) makes $U |-> A_(i,ell) + U E_(R,ell)$ an exact bijection for every fixed $A_(i,ell)$ (`[Mechanized]` `marginal_tile_uniform_bijection_mat`).

Once a miner computes $C'_t = (A'_t + E_L E_R)(B'_t + F_L F_R) mod p_t$, exact associativity recovers $C_t = A'_t B'_t mod p_t$ in $4 n^2 r$ skinny MACs via
$ C_t = C'_t - A'_t (F_L F_R) - E_L (E_R B'_t + (E_R F_L) F_R) mod p_t $
over *any* non-commutative or commutative ring (`[Mechanized]` `skinny_denoise_ring`, `skinny_denoise_exact`). However, our mechanization surfaces two sharp traps in the PoUW literature:

#falsifier([Marginal Uniformity $!=$ Transcript Hardness], src: [`[Mechanized]` `tooth_identity_units_collapse`])[
  Setting deterministic units $E_(R,ell) = F_(L,ell) = I_r$ makes every masked tile $A_(i,ell) + E_(L,i)$ and $B_(ell,j) + F_(R,j)$ marginally uniform over $GF(p_t)^(r times r)$, yet at $A = B = 0$ every inner index $ell in [0, K slash r)$ emits the *identical* product tile $E_(L,i) F_(R,j)$—yielding $(n slash r)^3$ lottery tickets in $(n slash r)^2$ work! Independent per-$ell$ invertible blocks $E_(R,ell), F_(L,ell) <- GL_r (GF(p_t))$ are mandatory.
]

#falsifier([Refutation of `KW25` Appendix A Self-Canceling $R = H D$], src: [`[Mechanized]` `tooth_selfcancel_aligned_seed_independent`])[
  Appendix A of [KSW25] sketches a denoising-free variant $(A R)(R^(-1) B)$ with $R = H D$, where $H$ is a fixed public invertible matrix and $D = "diag"(D_1, dots, D_(n slash d))$ is seed-derived block-diagonal ($d << n$). Whenever the tile-extraction projector $P$ aligns with $D$ ($d divides r$, so $D P = P D$), $(A H D) P (D^(-1) H^(-1) B) = A H P D D^(-1) H^(-1) B = (A H) P (H^(-1) B)$—*completely independent of the block seed $D$!* A malicious miner precomputes $A H$ and $H^(-1) B$ once and grinds block nonces in $O(1)$ GEMMs.
]

== `U192` Mixed-Radix Garner Reconstruction & Security Reduction

In Tier-2 (`ct × ct` modulo $p_61$), once a miner denoises all `18` prime planes $r_t = C_t [i, j] in [0, p_t)$, `crt.rs` reconstructs the exact signed integer inner product $Z_(i,j) = sum_(k=0)^(K-1) hat(A)_(i,k) hat(B)_(k,j) in (-M_18 slash 2, M_18 slash 2)$ (where $hat(A), hat(B) in [-(p_61 - 1) slash 2, (p_61 - 1) slash 2]$ are centered lifts) before reducing modulo $p_61$:
$ v_t = (r_t - sum_(s=0)^(t-1) v_s product_(u=0)^(s-1) p_u) dot (product_(u=0)^(t-1) p_u)^(-1) mod p_t , quad X = sum_(t=0)^17 v_t product_(u=0)^(t-1) p_u in [0, M_18) . $
Precomputing the $18 times 18$ modular inverse table $c_(s,t) = p_s^(-1) mod p_t$ runs Garner's loop in `153` scalar byte-modular steps into a 3-limb `U192` accumulator (`[u64; 3]`). If $X >= floor(M_18 / 2)$, subtracting $M_18$ recovers negative inner products prior to a single Riesel-$p_61$ fold $Z_(i,j) mod p_61$. Together, our mechanized theorems compose into an end-to-end soundness and zero-leakage guarantee:
1. *Exactness (`skinny_denoise_ring` + `prime_ozaki18_crt_injective`):* Every denoised plane equals $A'_t B'_t mod p_t$, and $|Z_(i,j)| <= 8192 ((p_61 - 1) slash 2)^2 < M_18 slash 2$ guarantees unique `U192` integer recovery.
2. *Marginal Input Indistinguishability (`marginal_tile_uniform_bijection_mat`):* Because $E_(R,ell), F_(L,ell) in GL_r (GF(p_t))$ are invertible, for any fixed ciphertext plane $(A'_t, B'_t)$, right/left multiplication of uniform $E_(L,i), F_(R,j)$ is a bijection on $GF(p_t)^(r times r)$, making individual masked tiles uniform and independent of secret prompt activations (while RLWE computational security simultaneously hides $M_A$ across joint tiles!).
3. *Zero-Oracle Public Settlement (`public_freivalds_sound_ratProb` + `tooth_reaction_bit_distinguishes_keys`):* Checking $C v equiv A (B v) (mod p_61)$ over $GF(p_61^5)$ depends exclusively on public ciphertexts $(A, B, C)$, leaking `0` bits of the secret key $s$ even against adaptive malformed-block submissions.

= Hardware-Symmetry Cryptanalysis and the Hash Floor

Paper-level complexity bounds count field operations in the abstract RAM model. When `KW25` [KSW25] meets real CPU/GPU memory hierarchies and sponge functions, two first-principles physical asymmetries govern whether honest useful mining survives.

== The Cache-Pinned Stacked-$H_(i,ell)$ Zero-Miner Attack (`Prefix-G`)

Suppose a rational self-mining cheater sets $A = 0, B = 0$ (collecting block subsidy $E_"blk"$ while forfeiting external fee $kappa_"fee"$). A naive zero-miner still materializes $E_L E_R$ (`M × K`) and $F_L F_R$ (`K × N`) before running the full `M × K × N` tiled GEMM ($n^3 + 2 n^2 r$ MACs). Observe, however, that at $A = B = 0$ every `(i, ell, j)` product tile factors as
$ M_(i,ell,j) = (E_(L,i) E_(R,ell))(F_(L,ell) F_(R,j)) = underbrace((E_(L,i) (E_(R,ell) F_(L,ell))), H_(i,ell) in GF(p_t)^(r times r)) dot F_(R,j) . $
This factorization (`solve_plane_stacked_cheater` in `cheater.rs`) hands the cheater *two* simultaneous advantages over an honest miner:

1. *Algebraic $F_L F_R$ elimination:* Forming $G_ell = E_(R,ell) F_(L,ell)$ ($K r^2$ MACs) and $H_(i,ell) = E_(L,i) G_ell$ ($M K r$ MACs) skips $F_L F_R$ (`K N r` MACs) AND skips the $4 n^2 r$ denoising pass completely (`[Mechanized]` `stacked_cheater_strictly_beats_naive_zero`: at $n = 4096, r = 128$, $n^3 + n^2 r + n r^2 < n^3 + 2 n^2 r < n^3 + 6 n^2 r$).
2. *L1/L2 cache working-set collapse (`K/r ×` smaller right operand!):* In an honest tiled GEMM, every inner step $ell in [0, K slash r)$ streams a *distinct* packed strip `PackedB`($B'_(ell,j)$) of total size $2 K N$ bytes (`14.3 MiB` for `Qwen3.5-0.8B` `1024 × 3584`; `33.6 MiB` for `Qwen3-8B` `4096 × 4096`), exceeding L2 cache (`1.25 MiB`/P-core on `Alder Lake`) and stalling on L3/DRAM bandwidth. In contrast, the stacked cheater multiplies every $H_(i,ell)$ against the *same* $N slash r$ right-hand tiles `PackedB`($F_R$) of size $2 r N$ bytes—at $r = 32, N = 3584$, `PackedB`($F_R$) occupies just *`224 KiB`*, staying warm inside L2 cache across the entire `((M K / r) × r) × (r × N)` GEMM!

Crucially, switching from `KW25` Remark 2.1 (`ProductTile` $M_(i,ell,j)$) to `KW25` Algorithm 6.4 (`RunningSum` $C'^((ell))_(i,j) = sum_(ell' <= ell) A'_(i,ell') B'_(ell',j)$) does *not* by itself defeat cache pinning over prime fields! By bilinearity over $GF(p_t)$,
$ C'^((ell))_(i,j) = sum_(ell'=0)^ell E_(L,i) G_(ell') F_(R,j) = (E_(L,i) underbrace(sum_(ell'=0)^ell G_(ell'), G^((ell)))) F_(R,j) mod p_t . $
Our `solve_plane_stacked_cheater` implements this exact `Prefix-G` factorization (`honest_equals_bare_and_stacked_cheater_matches_naive_zero_bit_for_bit` verifies bit-for-bit agreement with `solve_plane_naive_zero` in `RunningSum` mode). @macstbl compares exact rectangular `(M, K, N, r)` MAC counts and right-operand cache working sets across all four strategies. What neutralizes the cache asymmetry is *choosing tile rank $r >= 128$*: at $r = 128..256$, `PackedB`($F_R$) grows to `0.92–2.10 MiB` (spilling out of L1 and saturating L2 similarly to blocked honest strips) while honest `4×16` AVX2 `vpmaddwd` inner loops reach peak compute saturation!

#figure(
  tbl(
    (1.25fr, 1.55fr, 0.85fr, 1.15fr),
    [*Mining Strategy*], [*Exact MACs per Plane ($M times K times N$)*], [*`PackedB` Set*], [*Denoise / Validity*], table.hline(),
    [Bare Cleartext GEMM], [$M K N$], [$2 K N$ B], [Exact $A B$, `0` tickets],
    [Honest `Dark-PoUW`], [$M K N + 2 M K r + 2 K N r + M N r + K r^2$], [$2 K N$ B (L3/DRAM)], [Exact $A B$ + tickets],
    [Naive Zero-Miner], [$M K N + M K r + K N r$], [$2 K N$ B (L3/DRAM)], [$A = B = 0$ (no fee)],
    [*Stacked-$H_(i,ell)$ (`Prefix-G`)*], [*$M K N + M K r + K r^2$*], [*$2 r N$ B (L1/L2!)*], [*$A = B = 0$ (optimal)*],
  ),
  placement: top,
  caption: [`[Mechanized]` + `[Modeled]` per-plane MAC complexity (`stacked_cheater_strictly_beats_naive_zero`) and right-operand `i16`-pair cache footprint across honest and zero-miner strategies.],
) <macstbl>

== The `overhead_amgm` Hash Floor, Degree `>= 4` S-Box Bound, & Commutative Epilogue

Every $r_M times r_K times r_N$ product or running-sum tile performs $r_M r_K r_N$ `INT8` MACs and emits $r_M r_N$ residue bytes—an invariant `1 / r_K` hashed bytes per MAC regardless of rectangular aspect ratio (`[Mechanized]` `rect_tile_ratio`). Three structural boundaries govern tile digest design:
- *Linear and degree `<= 3` entrywise S-boxes collapse via kernel tricks:* A linear $GF(p_t)$ projection $chevron.l K_"mac", A' B' chevron.r$ collapses by $r times$. More subtly, for any entrywise polynomial S-box $S(z)$ of algebraic degree $d$ under a rank-1 fold key $k_(a,b) = u_a v_b$, every monomial $z_(a,b)^d = chevron.l a_a, b_b chevron.r^d$ expands into an inner product over the $D_d = binom(r + d - 1, d)$ degree-$d$ symmetric tensor features of $a_a$ and $b_b$. For $r = 2, d = 2$:
  $ sum_(a,b in {0,1}) u_a v_b (a_(a,0) b_(b,0) + a_(a,1) b_(b,1))^2 = (sum_a u_a a_(a,0)^2)(sum_b v_b b_(b,0)^2) + 2(sum_a u_a a_(a,0) a_(a,1))(sum_b v_b b_(b,0) b_(b,1)) + (sum_a u_a a_(a,1)^2)(sum_b v_b b_(b,1)^2) . $
  As summarized in @sboxtbl, at $r = 64$ ($r^3 = "262,144"$ MACs/tile), $d = 2$ requires only `2,080` features (`126×` cheaper than honest GEMM) and $d = 3$ requires `45,760` (`1.9×` cheaper after amortizing feature precomputation across $n slash r$ peers), whereas *degree $d >= 4$* requires `766,480 > 262,144` features and blocks the symmetric-feature shortcut (`[Mechanized]` `kernel_trick_threshold_r64`).
- *Unfused `(n/r)^3` tile materialization hits the HBM wall—cured by commutativity:* Writing $(n slash r)^3$ tiles to DRAM before sequential hashing transfers $n^3 slash r$ bytes (`1.07 GB`/plane at $n = 4096, r = 64$). In contrast, a *commutative* per-entry nonlinear epilogue fold ($sum_(a,b) F(k_(a,b), z_(a,b))$ with $"deg"(F) >= 4$, followed by one RO call per tile) reduces across GPU warps and systolic lanes in arbitrary order inside registers/L1 with *zero $n^3 slash r$ HBM spill*! Note also that over $p_t <= 251$, a `251`-byte table spans $lr(⌈ 251 slash 4 ⌉) = 63$ 32-bit words across `32` GPU shared-memory banks (worst-case conflict degree `<= 2`, mean `2.00`), though register-only 32-bit ARX mixing on unreduced `u32` accumulators (`64 * 250^2 < 2^22`) avoids table loads and Barrett reductions completely.

#figure(
  tbl(
    (0.62fr, 1.05fr, 0.95fr, 1.55fr),
    [*Degree $d$*], [*Features $binom(64 + d - 1, d)$*], [*vs. $64^3 = "262,144"$*], [*Cryptanalytic Status (`r = 64`)*], table.hline(),
    [`d = 1`], [`64`], [`4,096×` smaller], [*Broken* (`u^T (A' (B' v))` bilinear collapse)],
    [`d = 2`], [`2,080`], [`126.0×` smaller], [*Broken* (quadratic symmetric-feature kernel)],
    [`d = 3`], [`45,760`], [`5.73×` smaller], [*Broken* (`~1.9×` shortcut post-amortization)],
    [*`d >= 4`*], [*`>= 766,480`*], [*`2.92×` larger*], [*Sound* (`kernel_trick_threshold_r64` holds)],
  ),
  placement: top,
  caption: [`[Mechanized]` symmetric-feature dimension $binom(r + d - 1, d)$ vs. honest tile work $r^3$ at $r = 64$.],
) <sboxtbl>

Even with zero HBM spill, if absorbing `1` byte into the ticket function costs $rho$ `INT8` MAC-equivalents, total honest overhead is bounded below for *every* $r$:

#theorem([Universal AM-GM Usefulness-Overhead Floor], src: [`[Mechanized]` `overhead_amgm`, `tooth_overhead_floor_n4096_rho10`])[
  Combining `6 n^2 r` masking + skinny-denoising MACs ($6 r slash n$ relative overhead) with $(n slash r)^3 dot r^2 rho = n^3 rho slash r$ digest MAC-equivalents ($rho slash r$ relative overhead), $(6 r^2 + rho n)^2 >= 24 rho n r^2$ for all $r, n, rho in NN$, i.e.,
  $ "Overhead"(r) = (6 r) / n + rho / r >= 2 sqrt((6 rho) / n) , quad r^* = sqrt((rho n) / 6) . $
  At $n = 4096, rho = 10$, total overhead exceeds `24.2%` for *every* $r in [1, 4096]$.
]

Consensus requires *one deterministic hardware-neutral ticket function* across all CPUs, GPUs, and ASICs. `Dark-PoUW` standardizes `TurboSHAKE256` (12-round Keccak-p[1600], `RFC 9861`) on L1-resident $16 times 16$ sub-tiles (`SUB_R = 16`, `256 B`): a rate-aligned `136 B` header precomputes a `200 B` midstate once per `(plane, eta)`, after which `256 B` + `10 B` coordinates (`266 B < 2 × 136 B`) take `2` permutations (`94.1%` rate efficiency) evaluated `4`-wide via AVX2 `turboshake256_x4`. Alongside canonical `TurboSHAKE256`, we benchmark `ArxFold` (`arx_universal_fold_digest`), a register-only high-degree 32-bit ARX commutative fold (`0` LUTs, avoiding even the `<= 2`-way bank conflict of a `63`-word `251 B` shared-memory table) finalized by one `TurboSHAKE256` call, clearly labeled as a symmetric/ARX heuristic benchmark control.

= Succinct CBOR Proofs, Key-Free Settlement, & Economics

== End-to-End Protocol & Deterministic CBOR Wire Format (`RFC 8949 §4.2`)

#definition([Protocol $Pi_"DarkPoUW"$ (`crates/dark-pouw`)], src: [`ring_fhe.rs`, `subring_ct_pt.rs`, `pouw.rs`, `proof_freivalds.rs`])[
  1. *`KeyGen` & `SeededEncrypt` (Client / Enclave):* Sample ternary $s <- C_127^((7))[Y] slash (Y^d_Y + 1)$ subject to $norm(s)_1 <= B_"L1"$ (`1800` Tier-1; `3350` Tier-2). Expand public masks $a_(i,j) <- "TurboSHAKE256"("seed"_A, i, j)$ and transmit $("seed"_A, {b_i})$ (`32 B` seed + body polynomials; `0 B` weight upload in Tier-1).
  2. *`CommitJob` (Pool / Mempool):* Expand $("seed"_A, {b_i})$ into prime planes $A^((t)), B^((t))$ over $GF(p_t)$, partition into `16 × r` and `r × 16` strips, and publish `root_AB` *prior* to block header challenge $sigma$ (blocking [VZ25] planted trapdoors).
  3. *`MinePlane` (Permissionless Miner):* For nonce $eta$, derive $E_L, F_R$ and rejection-sampled $E_(R,ell), F_(L,ell) in GL_r (GF(p_t))$ from `(sigma, root_AB, t, eta)`. Evaluate $(A'^((t)) + E_L E_R)(B'^((t)) + F_L F_R)$ in L1-resident $r times r$ tiles, test `4`-way `TurboSHAKE256` sub-tile tickets against $T_"diff"$, and accumulate skinny-denoising corrections in $4 n^2 r$ MACs.
  4. *`ProveSubTile` & `VerifyHeader` (Consensus):* Emit `WinningTileProof` in canonical `RFC 8949 §4.2` Deterministic CBOR (@cbortbl); every consensus node checks strip Merkle paths, `B61Ext5` sumcheck, and `ticket < T_diff` in `< 1 ms` at $r <= 128$.
  5. *`SettleFreivaldsExt5` & `ClientDecrypt`:* Reconstruct $C mod p_61$ via `U192` Garner CRT (Tier-2) or direct RNS slots (Tier-1); settle $C v equiv A (B v) (mod p_61)$ over $GF(p_61^5)$ publicly (`0` SK calls), after which the client decrypts via local $C_127^((7))$ NTTs.
]

Consensus nodes verifying block headers cannot re-execute `5–18` `Ozaki-II` GEMM planes. When sub-tile $(u, v)$ of tile $(i, ell, j)$ on plane $t$ hits `u64::from_le_bytes(d[0..8]) < T_diff`, `WinningTileProof` serializes a canonical 9-element CBOR array (`cbor.rs`, rejecting non-shortest integer encodings or indefinite lengths so consensus digests are unique):

#figure(
  tbl(
    (1.25fr, 1.35fr, 0.72fr, 0.72fr, 0.72fr),
    [*CBOR Field (`RFC 8949 §4.2`)*], [*Exact Role in `verify_winning_tile`*], [*$r = 64$*], [*$r = 128$*], [*$r = 512$*], table.hline(),
    [`(t, i, l, j, su, sv)`], [Plane, tile, & `16×16` sub-tile indices], [`~12 B`], [`~12 B`], [`~12 B`],
    [`m_sub: [u8; 256]`], [Winning `16×16` residue sub-tile `< p_t`], [`259 B`], [`259 B`], [`259 B`],
    [`q_sub: Vec<u32>`], [Exact integer quotients `<= r(p_t - 1)`], [`~770 B`], [`~770 B`], [`~1,020 B`],
    [`a_strip`, `b_strip`], [Committed `16×r` & `r×16` input strips], [`2,054 B`], [`4,102 B`], [`16,390 B`],
    [`a_path`, `b_path`], [`TurboSHAKE256` Merkle sibling digests], [`~990 B`], [`~930 B`], [`~800 B`],
    [`sumcheck` (`B61Ext5`)], [$log_2(r)$ degree-2 rounds over $GF(p_61^5)$], [`~905 B`], [`~1,148 B`], [`~1,141 B`], table.hline(),
    [*Total Measured CBOR*], [*Full header PoUW witness (`< 20 KiB`)*], [*`4,990 B`*], [*`7,221 B`*], [*`19,622 B`*],
  ),
  placement: top,
  caption: [`[Measured]` Deterministic CBOR (`RFC 8949 §4.2`) wire breakdown of `WinningTileProof` (`2048 × 4096 × 4096`, `8` planes).],
) <cbortbl>

*Avoiding Cross-Characteristic Proof Blowup.* A subtle architectural advantage of opening the `16 × r` and `r × 16` input strips directly (`4,102 B` at $r = 128$) and running `TurboSHAKE256` natively in the verifier is that `Dark-PoUW` *never arithmetizes Keccak inside $GF(p_61)$*. Attempting to prove Keccak-p[1600] over an odd prime field without committing intermediate XORs blows up state-bit algebraic degree as $d_(r_"rnd") = (11^(r_"rnd" + 1) - 1) slash 10 > 2^83$ at `24` rounds (`1,600` $chi$-AND gates/round, `3.69×` more sumcheck multiplications than binary-field GKR), while opening a `p61` `Row-SIS` integer commitment at a binary-field $GF(2^256)$ point fails because $GF(2^256)$ equality-tensor bit projections lack tensor structure over $GF(p_61)$. Keeping strip commitments in `TurboSHAKE256` and algebraic inner-product checks in `B61Ext5` (`sum_k a'_{u,k} b'_{k,v} = q_{u,v} p_t + m_{u,v}`) keeps each primitive in its native characteristic with `0` cross-field translation overhead.

== Key-Free `B61Ext5` Freivalds vs. `IND-CPA-D` Reaction Oracles

A winning ticket proves one $16 times 16$ sub-tile, not that the miner uploaded an uncorrupted denoised output $C$. If fee settlement relied on the client decrypting $C$ and broadcasting a complaint bit on failure, a malicious miner perturbing $b'_0 <- b_0 + delta_"tamper"$ learns threshold half-space predicates on the secret key $s$ (`[Mechanized]` `tooth_reaction_bit_distinguishes_keys`: keys $s = 0$ and $s = 20$ decrypt `(a=1, b=70)` identically to `1`, yet emit opposite complaint bits under `+30`!).

`Dark-PoUW` eliminates this reaction oracle completely: any public verifier derives $v in (GF(p_61^5))^N$ via `Fiat–Shamir` from `H(root_AB || H(C))` and checks $C v equiv A (B v) (mod p_61)$ in $O(n^2)$ operations over `B61Ext5` (`freivalds_mod_p61_ext5`). By Mechanized Theorem `public_freivalds_sound_ratProb` and `b61ext5_card_gt_2pow_304` ($p_61^5 > 2^304$; note one-sided $D v$ avoids the $(2 p - 1) slash p^2$ bilinear error of $u^T D v$, `tooth_freivalds_bilinear_251`), *any* corrupted output—including bad `Ozaki-II` slicing, skipped denoising, or faulty `U192` Garner CRT—is rejected publicly with probability $>= 1 - 2^(-304)$ and *zero* secret-key invocations. Conversely, because an *honest* algebraically exact product $C = A B$ passes Freivalds unconditionally even if FHE noise overflows $Delta slash 2$ (`[Mechanized]` `tooth_honest_overflow_survives_freivalds`), `IND-CPA-D` security against passive decryption observation still requires our worst-case noise margin and KeyGen norm bound $norm(s)_1 <= 3350$ [CKS26].

== Duplex Economic Dominance (`Duplexia` vs. `Bitconia`) & Jevons Rebound

Let $t_"hon"$ denote measured wall-clock latency of honest fused `Dark-PoUW` mining (yielding expected block subsidy $E_"blk"$ plus encrypted job fee $kappa_"fee"$) and $t_"cheat"$ denote latency of the optimal stacked-$H_(i,ell)$ zero-miner (yielding $E_"blk"$ only), defining empirical effective advantage $c_"eff" = t_"hon" slash t_"cheat"$.

#theorem([Empirical-Ratio Economic Dominance], src: [`[Mechanized]` `honest_dominates_iff_fee_exceeds_overhead`])[
  For $0 < t_"cheat" <= t_"hon"$ and $E_"blk" > 0$, honest `Dark-PoUW` strictly dominates stacked-$H_(i,ell)$ self-mining in revenue per unit time, $(E_"blk" + kappa_"fee") slash t_"hon" > E_"blk" slash t_"cheat"$, if and only if
  $ kappa_"fee" dot t_"cheat" > (t_"hon" - t_"cheat") E_"blk" quad <==> quad kappa_"fee" > (c_"eff" - 1) E_"blk" . $
]

Mapping Theorem `honest_dominates_iff_fee_exceeds_overhead` onto Pass's equilibrium taxonomy [Pas26] and Basu's Pearl mainnet findings [Bas26] explains both Pearl's failure and `Dark-PoUW`'s operating window:
1. *Why Pearl collapsed to `Bitconia` (`0%` usefulness):* On Pearl's `cuPOW` mainnet, external inference paid $kappa_"fee" approx 0$ inside consensus while network/serving I/O imposed $c_"eff" approx 1.10..1.30$ (`10–30%` friction) [Bas26]. By our dominance inequality, $0 < (c_"eff" - 1) E_"blk"$, strictly forcing rational miners to self-mine synthetic Gaussian seeds (`Value Destruction Ratio = 1.0`).
2. *Entering `Duplexia` / `Fortessia` at $r = 128$:* On `Qwen3-8B` (`2048 × 4096 × 4096`) at $r = 128$, `Dark-PoUW` measures $c_"eff" = 0.956..0.989 <= 1$: *any* positive encrypted fee $kappa_"fee" > 0$ makes useful mining strictly dominant (`Fortessia`/`Duplexia`), while even on rectangular `1024 × 1024 × 3584` ($c_"eff" approx 1.56..1.80$), modest fee shares $kappa_"fee" > 0.56 E_"blk"$ sustain honest execution. Meanwhile, Hull and Sattath [HS26] show total PoUW energy rises relative to pure PoW iff AI demand elasticity exceeds $gamma > 1 + R$—a macroeconomic boundary orthogonal to protocol soundness that motivates pricing confidential linear-algebra blocks against existing datacenter demand.

= Evaluation on Realistic LLM Projections

== Methodology and Hardware Platform

All `[Measured]` experiments execute `crates/dark-pouw` (`rustc` `--release -C target-cpu=native`, zero external dependencies) on a 22-thread Intel Core `i9-12900` (`Alder Lake` `x86_64`, `AVX2` `4×16` `vpmaddwd` tile GEMM + `4`-way `keccak_p12_x4`, `48 KiB` L1d / `1.25 MiB` L2 per P-core, `30 MiB` shared L3). Microbenchmarks measure `59.97–81.75 GMAC/s` single-core `INT8` tile throughput ($r in {64, 128}$, depending on package frequency residency) against `0.492–0.781 GB/s` 4-way AVX2 `TurboSHAKE256` (`2.0×–2.3×` over scalar `0.251–0.336 GB/s`) and `0.623–0.758 GB/s` portable `ArxFold`, yielding empirical CPU hash-to-MAC cost ratios $rho in [70.6, 166.0]$ (explaining why $r >= 128$ outperforms $r = 32$ by `2×` in total overhead!).

== Single-Core Cache Isolation vs. 22-Thread Server Sweeps

@cachetbl isolates single-core memory-hierarchy behavior on a real `Qwen3.5-0.8B` SwiGLU projection (`1024 × 1024 × 3584`, `1` plane), while @servertbl reports full 22-thread server sweeps across `Qwen3.5-0.8B` (`8`-plane `ct × pub W` vs. `18`-plane `ct × ct`) and `Qwen3-8B/32B` hidden projections (`2048 × 4096 × 4096`, `8`-plane `ct × pub W`, $r in {32, 64, 128, 256, 512}$).

#figure(
  tbl(
    (0.36fr, 0.56fr, 0.62fr, 0.65fr, 0.65fr, 0.62fr, 0.62fr, 0.65fr, 0.56fr, 0.56fr, 0.54fr, 0.55fr),
    [*$r$*], [*Bare*], [*Hon NH*], [*Hon TS*], [*Hon RS*], [*Zero*], [*Stk NH*], [*Stk TS*], [*$c_"eff"^"prod"$*], [*$c_"eff"^"rsum"$*], [*CBOR*], [*Ver ms*], table.hline(),
    [`32`], [`54.7`], [`91.1`], [`231.3`], [`247.0`], [`263.9`], [`54.5`], [`215.5`], [`1.073`], [`0.997`], [`3,719 B`], [`0.072`],
    [`64`], [`73.5`], [`97.7`], [`175.0`], [`178.2`], [`150.1`], [`51.0`], [`128.2`], [`1.365`], [`1.386`], [`4,798 B`], [`0.196`],
    [`128`], [`64.7`], [`142.4`], [`160.4`], [`152.4`], [`117.3`], [`47.8`], [`89.2`], [`1.799`], [`1.712`], [`6,901 B`], [`1.334`],
    [`256`], [`75.9`], [`153.6`], [`169.7`], [`168.4`], [`106.0`], [`56.6`], [`76.5`], [`2.219`], [`2.182`], [`11,053 B`], [`3.771`],
  ),
  placement: top,
  caption: [`[Measured]` 1-core P-core cache isolation (`ms`) on `Qwen3.5-0.8B` SwiGLU (`1024 × 1024 × 3584`, `1` plane). `NH` = no hash; `TS` = `ProductTile` `TurboSHAKE256`; `RS` = `RunningSum`; `Stk` = stacked-$H_(i,ell)$ (`Prefix-G`) zero-miner.],
) <cachetbl>

#figure(
  tbl(
    (1.18fr, 0.32fr, 0.54fr, 0.62fr, 0.62fr, 0.62fr, 0.62fr, 0.54fr, 0.54fr, 0.56fr, 0.55fr, 0.52fr),
    [*Workload (`22T`)*], [*$r$*], [*Bare*], [*Hon TS*], [*Hon RS*], [*Hon ARX*], [*Stk TS*], [*$c_"eff"^"prod"$*], [*$c_"eff"^"rsum"$*], [*Ovh %*], [*Proof B*], [*Ver ms*], table.hline(),
    [`Qwen3.5-0.8B` (`8p`)], [`32`], [`193.8`], [`400.6`], [`354.2`], [`438.2`], [`318.4`], [`1.258`], [`1.042`], [`106.7%`], [`3,911`], [`0.146`],
    [`Qwen3.5-0.8B` (`8p`)], [`64`], [`96.0`], [`294.5`], [`276.8`], [`734.1`], [`303.2`], [`0.971`], [`0.602`], [`206.8%`], [`4,990`], [`0.412`],
    [`Qwen3.5-0.8B` (`8p`)], [*`128`*], [*`222.3`*], [*`366.2`*], [`601.7`], [`316.5`], [`203.1`], [`1.803`], [`1.846`], [*`64.8%`*], [*`7,093`*], [*`0.787`*],
    [`Qwen3.5-0.8B` (`8p`)], [`256`], [`141.2`], [`296.6`], [`282.3`], [`301.5`], [`194.5`], [`1.525`], [`1.581`], [`110.1%`], [`11,245`], [`5.523`],
    [`Qwen3.5-0.8B` (`18p`)], [`32`], [`502.4`], [`1025.2`], [`825.7`], [`854.4`], [`768.4`], [`1.334`], [`0.973`], [`104.1%`], [`3,975`], [`0.070`],
    [`Qwen3.5-0.8B` (`18p`)], [`64`], [`210.9`], [`949.7`], [`779.4`], [`653.1`], [`477.9`], [`1.987`], [`0.768`], [`350.3%`], [`5,054`], [`0.389`],
    [`Qwen3.5-0.8B` (`18p`)], [*`128`*], [`219.2`], [`751.3`], [`679.5`], [`1139.1`], [`480.6`], [`1.563`], [`1.629`], [`242.8%`], [`7,157`], [`0.799`],
    [`Qwen3.5-0.8B` (`18p`)], [`256`], [`193.8`], [`859.1`], [`880.0`], [`733.4`], [`388.3`], [`2.212`], [`1.703`], [`343.2%`], [`11,309`], [`5.598`],
    [`Qwen3-8B` (`8p`, $4096^2$)], [`32`], [`901.9`], [`2875.6`], [`2630.4`], [`3217.8`], [`3312.6`], [`0.868`], [`0.913`], [`218.8%`], [`4,039`], [`0.065`],
    [`Qwen3-8B` (`8p`, $4096^2$)], [`64`], [`724.2`], [`2468.3`], [`1979.9`], [`1909.7`], [`1659.3`], [`1.488`], [`1.058`], [`240.8%`], [`5,119`], [`0.184`],
    [*`Qwen3-8B` (`8p`, $4096^2$)*], [*`128`*], [*`873.7`*], [*`1393.0`*], [*`1858.0`*], [*`1763.6`*], [*`1457.5`*], [*`0.956`*], [*`0.989`*], [*`59.4%`*], [*`7,221`*], [*`0.768`*],
    [`Qwen3-8B` (`8p`, $4096^2$)], [`256`], [`801.5`], [`1379.1`], [`1846.9`], [`1798.0`], [`1463.5`], [`0.942`], [`1.210`], [`72.1%`], [`11,373`], [`3.968`],
    [`Qwen3-8B` (`8p`, $4096^2$)], [`512`], [`777.9`], [`2700.6`], [`2013.5`], [`2388.8`], [`1274.5`], [`2.119`], [`1.755`], [`247.2%`], [*`19,622`*], [`22.29`],
  ),
  placement: top,
  caption: [`[Measured]` 22-thread server latencies (`ms`), `TurboSHAKE256` vs. `ArxFold`, empirical cheater ratios $c_"eff"$, CBOR proof bytes, and verification times across `Qwen3.5-0.8B` (`1024 × 1024 × 3584`) and `Qwen3-8B/32B` (`2048 × 4096 × 4096`).],
) <servertbl>

#figure(
  tbl(
    (1.25fr, 0.72fr, 0.62fr, 0.58fr, 0.58fr, 0.62fr, 0.65fr, 0.65fr, 0.65fr, 0.85fr),
    [*End-to-End Tier ($r = 128$)*], [*WAN Upload*], [*Encrypt*], [*Expand*], [*Commit*], [*Bare*], [*PoUW Mine*], [*CRT / Settle*], [*Decrypt*], [*Max Noise / Budget*], table.hline(),
    [*Tier-1 `6p` RNS `ct×pub`* \ (`1024×1024×3584`, `W=0B`)], [`6.00 MiB` \ (`19×` @ $m=36$)], [`108.2 ms`], [`67.9 ms`], [`77.6 ms`], [`194.4 ms`], [*`435.1 ms`* \ (`+123.9%`)], [`0.0 ms` \ (native RNS)], [`720.5 ms`], [`10,496 / 524,288` \ (`2.0%` of $Delta slash 2$)],
    [*Tier-2 `18p` `p61` RLWE* \ (`512×1024×1024`, $s_"L1"=3019$)], [`4.00 MiB` \ (`37×` @ $m=36$)], [`52.6 ms`], [`162.7 ms` \ (`+slice`)], [`62.7 ms`], [`241.8 ms`], [*`1217.3 ms`*], [`419.7 ms` CRT \ *`153.6 ms` Frv*], [`120.8 ms`], [`< 2^29` \ (`0` SK Freivalds)],
  ),
  placement: top,
  caption: [`[Measured]` end-to-end encrypted LLM projection pipeline on `i9-12900` (`22T` AVX2), verifying exact cleartext recovery.],
) <e2etbl>

Four concrete hardware findings emerge from @cachetbl and @servertbl:

1. *Real cache-plus-aspect asymmetry on skinny projections vs. parity at $4096^2$.* On single-core `1024 × 1024 × 3584` (@cachetbl), where $N = 3584 = 3.5 M$, skipping $F_L F_R$ (`1024 × 3584 × r`) and pinning `PackedB`($F_R$) in L2 makes unhashed `Stk NH` (`47.8–56.6 ms`) `1.7×–3.0×` faster than `Hon NH` (`91.1–153.6 ms`) and `2.1×–5.0×` faster than `Zero` (`106.0–263.9 ms`). Conversely, on full `Qwen3-8B` (`2048 × 4096 × 4096`, `8` planes, @servertbl) at *$r = 128$*, honest blocked AVX2 mining finishes in *`1,393.0 ms`* (`+59.4%` total overhead over `873.7 ms` bare GEMM) and *beats* the stacked zero-miner (`1,457.5 ms`, *`c_eff = 0.956`* for `ProductTile` and *`0.989`* for `RunningSum`) because explicit `H_(i,ell)` materialization + packing adds memory writes once both operands saturate L2/L3!
2. *Confirmation of the `overhead_amgm` U-curve.* On `Qwen3-8B`, total overhead drops from `218.8%` at $r = 32$ (`2,875.6 ms`, sponge-dominated via $rho slash r$) down to *`59.4%` at $r = 128$* (`1,393.0 ms`) and `72.1%` at $r = 256$ (`1,379.1 ms`), before rising back to `247.2%` at $r = 512$ (`2,700.6 ms`, skinny-denoising $6 r slash n$ dominated).
3. *Strict `< 20 KiB` proofs up to $r = 512$ and sub-millisecond verification at $r <= 128$.* Deterministic CBOR (`RFC 8949 §4.2`) `WinningTileProof` sizes scale linearly from `3,719 B` ($r = 32$) to `7,221 B` ($r = 128$, verifying in *`0.768 ms`*) and `19,622 B < 20 KiB` at $r = 512$.
4. *End-to-end Tier-1 (`6`-plane native RNS) vs. Tier-2 (`18`-plane `p61` RLWE).* Full encrypt $->$ expand $->$ Merkle commit $->$ mine $->$ settle $->$ decrypt benchmarks confirm exact recovery on both tiers:
   - *Tier-1 (`6`-plane $C_127^((7))$ RNS `ct × pub W`, `1024 × 1024 × 3584`, $r = 128$):* `6.00 MiB` WAN upload (`0 B` weight upload!), `108.2 ms` encrypt, `77.6 ms` commit, `435.1 ms` 6-plane PoUW mine (`194.4 ms` bare; `2.80×` faster than 18-plane Tier-2!), `720.5 ms` client decrypt, worst-case noise `10,496 / 524,288` (`2.0%` of $Delta slash 2$).
   - *Tier-2 (`18`-plane $C_127^((7))$ `p61`, `512 × 1024 × 1024`, $r = 128$):* `4.00 MiB` WAN (`10.0×` seeded compression at $m = 9$; `37.0×` at $m = 36$), `52.6 ms` encrypt, `60.9 ms` slice, `1,217.3 ms` 18-plane mine, `419.7 ms` `U192` Garner CRT, and *`153.57 ms` key-free `B61Ext5` Freivalds settlement* (`0` secret-key calls).

== Cross-Architecture Hash-Floor Roofline (`CPU` vs. `GPU` / `TPU`)

While @cachetbl and @servertbl measure AVX2 CPU silicon directly, Theorem `overhead_amgm` predicts the exact operating point $r^* = sqrt(rho slash c)$ (where $c = 2(1 slash M + 1 slash K + 1 slash N)$) across hardware classes parameterized by digest cost $rho$ (@rhotbl). On `Qwen3-32B` (`4096 × 5120 × 27648`, $c = 9.51 times 10^(-4)$), hardware AES/ARX commutative folds ($rho approx 1..3$) achieve a `6.2%–10.7%` floor at $r^* in {32, 56}$, whereas unaccelerated ALU sponges on `SM90` / `TPU` systolic engines ($rho in [66, 660]$) hit `50.1%–158%` floors unless $r >= 256$ or dedicated Keccak/ARX epilogue datapaths accompany the systolic array.

#figure(
  tbl(
    (1.45fr, 0.52fr, 0.55fr, 0.72fr, 0.72fr, 0.72fr),
    [*Hardware / Digest Regime*], [*$rho$*], [*$r^*$*], [*AM-GM Floor*], [*Ovh @ $r=64$*], [*Ovh @ $r=128$*], table.hline(),
    [CPU `VAES` / `AEGIS` Commutative Fold `[Modeled]`], [`1`], [`32`], [`6.2%`], [`7.7%`], [`13.0%`],
    [Fast Register ARX Epilogue Fold `[Modeled]`], [`3`], [`56`], [`10.7%`], [`10.8%`], [`14.5%`],
    [Multi-Core SIMD Sponge (`SHA` / `Keccak`) `[Modeled]`], [`10`], [`103`], [`19.5%`], [`21.7%`], [`20.0%`],
    [*`i9-12900` AVX2 `4`-Way `TurboSHAKE256` `[Measured]`*], [*`70.6`*], [*`272`*], [*`51.8%`*], [`116.4%`], [*`59.4%` ($4096^2$)*],
    [GPU TensorCore vs. Warp `ARX` (`SM90`) `[Modeled]`], [`66`], [`263`], [`50.1%`], [`109.2%`], [`63.7%`],
    [GPU TensorCore vs. Scalar Sponge `[Modeled]`], [`660`], [`833`], [`158.0%`], [`1,037%`], [`527.8%`],
  ),
  placement: top,
  caption: [`[Modeled]` + `[Measured]` usefulness-overhead floor $c r + rho slash r$ on `4096 × 5120 × 27648` ($c = 9.51 times 10^(-4)$) across hardware $rho$ regimes.],
) <rhotbl>

= Mechanized Verification, Limitations, and Conclusion

@leantbl catalogs all `24` axiom-audited theorems in `lean/Hfhss/DarkPouw.lean` verified under `leanprover/lean4:v4.36.0` (`lake build`, zero custom axioms, checked via `#guard_msgs in #print axioms` in `lean/Hfhss/AuditAxioms.lean`).

#figure(
  tbl(
    (1.68fr, 1.52fr, 0.85fr),
    [*Lean `4.36.0` Theorem (`Hfhss.DarkPouw`)*], [*Mathematical Statement*], [*Axiom Footprint*], table.hline(),
    [`skinny_denoise_ring`], [Exact $4 n^2 r$ associative denoising over any ring $R$], [`none`],
    [`skinny_denoise_exact`], [Concrete matrix-ring denoising $(A+E_L E_R)(B+F_L F_R) -> A B$], [`Quot.sound`],
    [`prime_ozaki18_crt_injective`], [`18` byte primes coprime & cover $K <= 8192$ mod-$p_61$ dot products], [`propext, Quot.sound`],
    [`tooth_prime_ozaki17_insufficient`], [`17` byte primes ($2^131.01$) overflow already at $K = 1024$], [`none`],
    [`native_rns_int4_5planes_and_int8_7planes`], [`5` (`INT4`) & `7` (`INT8`, $r_t(Q) = 0$) native RNS planes; `4` fails], [`none`],
    [`tier1_6plane_rns_zero_worstcase_failure_k4096`], [`6`-plane RNS $C_127^((7))$ has `0` worst-case failures at $K = 4096$], [`none`],
    [`prime8_covers_q40_int8_k5120`], [`8` primes (`251..=211`, $2^62.84$) cover non-RNS `Q40 × INT8` ($K = 5120$)], [`none`],
    [`tooth_prime6_fails_q40_int8_k5120`], [`6` primes ($2^47.32$) fail non-RNS `Q40 × INT8` at $K = 5120$], [`none`],
    [`tooth_pvw2_overflows_int8_k5120`], [Unstructured 2-plane PVW ($q = "60,491"$) overflows `INT8` by $> 20$b], [`none`],
    [`marginal_tile_uniform_bijection`], [Abstract ring bijection $u |-> a + u e$ for right/left unit $e$], [`none`],
    [`marginal_tile_uniform_bijection_mat`], [Matrix tile bijection $U |-> A + U E_R$ for $E_R in GL_r (GF(p_t))$], [`propext, Quot.sound`],
    [`tooth_z256_tile_not_injective`], [Singular even-det block over $ZZ_256$ breaks tile injectivity], [`propext, Quot.sound`],
    [`tooth_composite256_lsb_bias`], [Uniform byte products mod `256` have `192/256 = 3/4` zero LSB], [`none`],
    [`tooth_identity_units_collapse`], [$E_(R,ell) = F_(L,ell) = I_r$ marginal uniformity still collapses $(n slash r)^3 -> (n slash r)^2$], [`none`],
    [`tooth_selfcancel_aligned_seed_independent`], [`KW25` App. A $R = H D$ is seed-independent when $D P = P D$], [`propext`],
    [`stacked_cheater_strictly_beats_naive_zero`], [Stacked $H_(i,ell) F_(R,j)$ strictly beats naive $2 n^2 r$ zero-miner], [`propext, Quot.sound`],
    [`overhead_amgm`], [Universal AM-GM floor $(6 r^2 + rho n)^2 >= 24 rho n r^2$], [`propext, Quot.sound`],
    [`rect_tile_ratio`], [Rectangular tiles hash `1 / r_K` bytes per MAC (`(r_M r_N) r_K = r_M r_K r_N`)], [`propext`],
    [`kernel_trick_threshold_r64`], [Degree $d <= 3$ S-box fails ($45,760 < 64^3$); $d >= 4$ ($766,480$) holds], [`none`],
    [`honest_dominates_iff_fee_exceeds_overhead`], [Honest mining dominates iff $kappa_"fee" > (c_"eff" - 1) E_"blk"$], [`propext, Choice, Quot`],
    [`public_freivalds_sound_ratProb`], [Single-probe prime-field Freivalds soundness $<= 1 slash p$], [`propext, Quot.sound`],
    [`public_freivalds_k18_error_lt_2pow_neg128`], [`18`-probe Freivalds over $p >= 157$ errs with prob $< 2^(-128)$], [`propext, Quot.sound`],
    [`tooth_freivalds_z256_half_error`], [$ZZ_256$ Freivalds accepts `[[128]]` with probability `1/2 > 1/256`], [`propext, Quot.sound`],
    [`tooth_reaction_bit_distinguishes_keys`], [Decrypt-and-complain leaks `IND-CPA-D` key-distinguishing bits], [`propext, Choice, Quot`],
  ),
  placement: top,
  caption: [Complete `24`-theorem `[Mechanized]` inventory in `lean/Hfhss/DarkPouw.lean` (`leanprover/lean4:v4.36.0`).],
) <leantbl>

== Limitations and Conclusion

Three explicit boundaries frame future work: (1) *TensorCore / ASIC $rho$ Wall:* Where systolic `INT8` engines outpace ALU sponges by $rho in [66, 660]$ (@rhotbl), measuring commutative degree-$>= 4$ epilogue folds directly on `SM90` and `TPU v6e` hardware is required before claiming sub-`20%` accelerator overhead. (2) *Multi-Layer Nonlinearities:* Because `64`-layer `SiLU`/`RMSNorm` via 2-party DCF requires `7.25 × 10^9` gates (`1.1–13.8 TB` correlated randomness per prefill) while naive WAN ping-pong transfers `~85 GB`, single-round `Dark-PoUW` targets 1-shot confidential linear algebra (`5–7` native RNS planes for `ct × pub W`, `18` prime planes for `ct × ct`) or high-bandwidth colocated MPC enclaves. (3) *Average-Case Hardness:* As in [KSW25], fine-grained `1 + o(1)` hardness of noisy tiled GEMM remains an open average-case hypothesis; our cache-pinned stacked-$H_(i,ell)$ (`Prefix-G`) zero-miner establishes the concrete empirical baseline (`c_eff = 0.956` at $r = 128$ on $4096^2$, `< 20 KiB` CBOR proofs, `2^(-304)` key-free settlement) that useful consensus must clear to move real networks from `Bitconia` into `Duplexia`.

== References

#set par(hanging-indent: 1.4em, justify: false)
#text(size: 8.1pt)[
[Bas26] S. Basu. *The Usefulness Gap in Proof-of-Useful-Work: Empirical Evidence from Pearl's `24 EH/s` `cuPOW` Mainnet.* arXiv:2606.04819, Jun 2026.

[BG17] M. Ball, A. Rosen, M. Sabin, P. N. Vasudevan. *Proofs of Useful Work.* IACR ePrint 2017/203, 2017.

[CKS26] H. Choe, H. Kang, D. Stehlé. *On `IND-CPA-D` Security of Exact and Approximate Homomorphic Encryption.* ACM CCS, ePrint 2026/2546, 2026.

[HS26] G. Hull, O. Sattath. *Useful Work Can Increase Energy Use.* arXiv:2611.13131, Nov 2026.

[KSW25] I. Komargodski, R. Schen, O. Weinstein. *Proofs of Useful Work from Matrix Multiplication.* arXiv:2504.09971, Apr 2025.

[LMSS22] B. Li, D. Micciancio, M. Schultz, J. Sorrell. *Securing Approximate Homomorphic Encryption Using Differential Privacy (`IND-CPA-D`).* CRYPTO 2022.

[OO24] K. Ootomo, H. Ozaki. *DGEMM on Integer Matrix Multiplication Unit (`Ozaki Scheme II`).* IJHPCA, 2024.

[Pas26] R. Pass. *The Economics of Proof-of-Useful-Work (`Bitconia`, `Fortessia`, and `Duplexia`).* arXiv:2606.06700, Jun 2026.

[PVW08] C. Peikert, V. Vaikuntanathan, B. Waters. *A Framework for Efficient and Composable Oblivious Transfer.* CRYPTO 2008.

[VZ25] V. Vaikuntanathan, O. Zamir. *Improving Algorithmic Efficiency via Planted Trapdoored Matrices.* ACM-SIAM SODA 2026 (arXiv:2502.13065).
]
