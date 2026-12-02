#import "_theme.typ": *

#show: poster-setup.with(title: "dreggference — Off-Chain Cryptography That Makes It Real (No Hardware TEEs)")

#poster-backdrop(glow-left: c-cyan, glow-right: c-emerald)

// Helper for column header banner (w = 492pt, h = 62pt)
#let layer-hdr(x, num, title, trust-pill, sub, accent: c-cyan) = {
  place(top + left, dx: x, dy: 142pt,
    box(
      width: 492pt, height: 62pt,
      radius: 10pt,
      fill: accent.transparentize(86%),
      stroke: 1.3pt + accent.transparentize(35%),
      clip: true,
      {
        place(top + left, rect(width: 492pt, height: 3.2pt, fill: accent))
        pad(left: 13pt, right: 13pt, top: 9pt, bottom: 8pt, {
          grid(
            columns: (auto, 1fr, auto),
            column-gutter: 8pt,
            align: (left + horizon, left + horizon, right + horizon),
            badge(num, accent: accent, size: 8.6pt),
            text(size: 12.6pt, weight: "bold", fill: c-ink, title),
            role-pill(trust-pill, accent: accent),
          )
          v(4pt)
          text(size: 9.4pt, fill: c-dim, sub)
        })
      }
    )
  )
}

// Compact crisp bullet helper tuned for dense cryptographic posters
#let crypto-body(body) = {
  set text(size: 10pt, fill: c-body)
  set par(leading: 0.48em, spacing: 0.42em)
  show raw: set text(font: font-mono, size: 8.7pt, fill: c-ink)
  body
}

// ===========================================================================
// MASTHEAD
// ===========================================================================
#masthead(
  poster-num: "03 / 03",
  accent: c-cyan,
  pills: (
    badge("ZERO HARDWARE TEEs", accent: c-emerald),
    badge("VERIFY BEFORE DECRYPTION", accent: c-violet),
    badge("STANDARD128 DEFAULT", accent: c-amber),
    badge("LEAN 4 MECHANIZED", accent: c-cyan),
  ),
  title: [Private Custody, Masked Work and Related Protocols],
  subtitle: [The marketplace runs private custody and masked matrix jobs. Dark-PoUW and Matrix-FHE use separate protocols.],
  right-box: box(
    width: 470pt, height: 90pt,
    radius: 10pt,
    fill: c-cyan-bg,
    stroke: 1.1pt + c-cyan.transparentize(42%),
    inset: (x: 13pt, y: 9pt),
    {
      grid(
        columns: (1fr, auto),
        align: (left + horizon, right + horizon),
        text(font: font-mono, size: 9pt, weight: "bold", fill: c-cyan-hi, "SHARED ALGEBRAIC SUBSTRATES"),
        badge("EXACT ARITHMETIC", accent: c-cyan, size: 8.2pt),
      )
      v(6pt)
      grid(
        columns: (1fr, 1fr),
        row-gutter: 5pt,
        column-gutter: 8pt,
        text(size: 9.2pt, fill: c-body, [#mono("p61 = 2^61-2^54+1", size: 8.6pt, fill: c-cyan-hi) · wire-reduced]),
        text(size: 9.2pt, fill: c-body, [#mono("M31 = 2^31-1", size: 8.6pt, fill: c-emerald-hi) · exact zero-noise LPN]),
        text(size: 9.2pt, fill: c-body, [#mono("B61Ext5", size: 8.6pt, fill: c-amber-hi) · 304-bit SPDZ MACs]),
        text(size: 9.2pt, fill: c-body, [#mono("C127^(7) + PTQ1_0", size: 8.6pt, fill: c-violet-hi) · ternary & FHE]),
      )
    }
  ),
)

// ===========================================================================
// COLUMN 1 (x: 40..532, w = 492pt): LAYER 1 — 0-TRUST UNTRUSTED GPU MINING
// ===========================================================================
#layer-hdr(
  40pt,
  "LAYER 1",
  "0-Trust Untrusted GPU Mining",
  "0-OF-1 WORKER TRUST",
  [Dark-PoUW Compact-MLWE & Single-Plane Exact `M31` `LPN-PoUW` over `PTQ1_0` ternary weights.],
  accent: c-cyan,
)

// L1 Stage 1 (y: 214..398pt, h = 184pt)
#card(
  x: 40pt, y: 214pt, w: 492pt, h: 184pt,
  title: "Ternary Weights & Linear-Only Outsourcing",
  tag: "PTQ1_0  ·  DPW_NONLIN=0",
  accent: c-cyan,
  pad-y: 9pt,
  crypto-body({
    bullet-item(accent: c-cyan, lead: [Ternary `PTQ1_0` (`{-1, 0, +1}`):])[
      Tight weight norms keep ciphertext noise compact across 27B-class models, running integer GPU GEMM natively on consumer GPUs.
    ]
    v(4pt)
    bullet-item(accent: c-cyan, lead: [Dual Outsourced Linear Substrates:])[
      #strong[Compact-MLWE (`Dark-PoUW`)] across 4–6 RNS planes, AND #strong[Single-Plane Exact `M31` `LPN-PoUW`] over `GF(2^31 - 1)` with exact sparse-noise cancellation.
    ]
    v(4pt)
    bullet-item(accent: c-emerald, lead: [`DPW_NONLIN=0` Thin-Client & Delay-Tolerant WAN:])[
      `Standard128` (`d = 2560`) `TCH1` + split RLWE pads (`15 us` online add; server pre-evals `ct_mask = CT_S ⊙ H_hat`); 4-tier `DelayTolerantEngine` + `LookaheadNgramDrafter` sustain `> 99.6%` GPU util at `2,000 ms` RTT!
    ]
  })
)

// L1 Stage 2 (y: 414..612pt, h = 198pt)
#card(
  x: 40pt, y: 414pt, w: 492pt, h: 198pt,
  title: "Verify-Before-Decrypt Protocols",
  tag: "SETTLED FREIVALDS",
  accent: c-emerald,
  bg: c-emerald-bg,
  pad-y: 9pt,
  crypto-body({
    bullet-item(accent: c-emerald, lead: [Exact Quotient-Lift Check Before Key Touch:])[
      Verifies #mono("B_c W = Y_c + Q Z_wrap", size: 8.6pt, fill: c-emerald-hi) via hard range bounds + Fiat-Shamir Freivalds (`p61 * M61`, `<= 2^-182` under `Standard128`) #strong[before] decryption ever touches a secret key.
    ]
    v(4pt)
    bullet-item(accent: c-cyan, lead: [Zero-Noise `M31` `LPN-PoUW`:])[
      Exact finite-field arithmetic has #strong[zero lattice noise & zero rounding boundary] to probe; pair-coheld pre-unmask settlement (`>= 1 - 2^-123`) + permanent fail-closed key retirement on first rejection.
    ]
    v(4pt)
    bullet-item(accent: c-amber, lead: [Kills Active CCA & Li–Micciancio `IND-CPA^D`:])[
      Deterministic Cauchy–Schwarz / Hölder input bounds (zero heuristic `bern_m` on activations) + exact integer recovery close both crafted-noise reaction oracles and approximate CKKS key leaks.
    ]
  })
)

// L1 Stage 3 (y: 628..764pt, h = 136pt)
#card(
  x: 40pt, y: 628pt, w: 492pt, h: 136pt,
  title: "Honest Trust Boundary — Untrusted Worker",
  tag: "0-TRUST WORKER",
  accent: c-coral,
  bg: c-coral-bg,
  pad-y: 8pt,
  crypto-body({
    bullet-item(accent: c-emerald, lead: [Guaranteed:])[
      The worker receives masked rows. All three signing custodians are accountable to the PTJ1 column court. The owner retains the unmasking pad.
    ]
    v(4pt)
    bullet-item(accent: c-coral, lead: [Outside Cryptography:])[
      Worker observes sequence lengths, decode counts & timing unless fixed-bucket padding is enabled. `Standard128` is default; `Everyday80` is strictly opt-in.
    ]
  })
)

#arrow-v(286pt, 399pt, 413pt, c-cyan, sz: 6pt)
#arrow-v(286pt, 613pt, 627pt, c-coral, sz: 6pt)

// ===========================================================================
// COLUMN 2 (x: 554..1046, w = 492pt): LAYER 2 — $DREGG 3-CUSTODIAN LAYER
// ===========================================================================
#layer-hdr(
  554pt,
  "LAYER 2",
  "3-Custodian $DREGG Layer",
  "TWO HONEST MEMBERS",
  [Thin-client hints, active-malicious `Ext2`/`Ext5` 3PC, smudging-free MPC rounding & attested `ErasureReceipt`.],
  accent: c-amber,
)

// L2 Stage 1 (y: 214..398pt, h = 184pt)
#card(
  x: 554pt, y: 214pt, w: 492pt, h: 184pt,
  title: "Thin-Client Hints & Active-Malicious 3PC",
  tag: "EXT2 < 2^-122 · EXT5 < 2^-304",
  accent: c-amber,
  pad-y: 9pt,
  crypto-body({
    bullet-item(accent: c-amber, lead: [Mod-`Q` & `M31` Precomputed Weight Hints (`U = S W`):])[
      Owner holds `Standard128` (`d = 2560`) `TCH1` (`0 B` weights online; experimental `M31` `LPN` prototype `n1 = 1024, t = 437`); custodians check `0 B`-weight `CPV1` Freivalds probes (`< 2^-133`) with durable `fsync` retirement.
    ]
    v(4pt)
    bullet-item(accent: c-amber, lead: [Active-Malicious `Ext2` / `Ext5` 3PC:])[
      Two-plane `Zm` MACs (`< 2^-122` active soundness) execute nonlinearities (`RMSNorm`, guard-bucket `spline_v2`, wrap-free `trunc_rns`, Dark-Attention, Gated-DeltaNet); `B61Ext5` (`< 2^-304`) clears Dark FBA.
    ]
    v(4pt)
    bullet-item(accent: c-cyan, lead: [Zero-`Delta`-Leak Wire Auth:])[
      `RHOS` pair-seeded client input masking + `MAC2` output authentication abort cleanly on any single deviating custodian.
    ]
  })
)

// L2 Stage 2 (y: 414..612pt, h = 198pt)
#card(
  x: 554pt, y: 414pt, w: 492pt, h: 198pt,
  title: "Smudging-Free MPC-Rounded Decrypt & Erasure",
  tag: "1,072 B ATTESTED",
  accent: c-emerald,
  bg: c-emerald-bg,
  pad-y: 9pt,
  crypto-body({
    bullet-item(accent: c-emerald, lead: [Smudging-Free MPC-Rounded Decryption:])[
      Strips lattice noise #strong[inside MPC] via divisible-modulus carry-extracted rounding before opening — defeating `BKS`/`2026/485` `1/4`-rate wrap failures & remainder half-space leaks without giant smudging (in-process reference in `hfhss`; networked `Ext2` runtime separate).
    ]
    v(4pt)
    bullet-item(accent: c-amber, lead: [`1,072 B` Chained 3-Custodian `ErasureReceipt`:])[
      Each engine retires its share, refreshes surviving shares over authenticated channels, and signs the same transition core with the previous and new heads.
    ]
    v(4pt)
    bullet-item(accent: c-violet, lead: [Anti-Lazy-Custodian Live Consistency:])[
      The program checks the live-state MAC. Each member can prove participation on-chain using its own engine signature. An operator’s private RAM snapshots remain unobservable.
    ]
  })
)

// L2 Stage 3 (y: 628..764pt, h = 136pt)
#card(
  x: 554pt, y: 628pt, w: 492pt, h: 136pt,
  title: "Honest Trust Boundary — 3 Custodians & RAM",
  tag: "1-OF-3 HONEST WIPE (2-CORRUPT)",
  accent: c-coral,
  bg: c-coral-bg,
  pad-y: 8pt,
  crypto-body({
    bullet-item(accent: c-emerald, lead: [Up to 2 Colluding Snapshots (3-of-3 Additive):])[
      Under 3-of-3 additive sharing, if even #strong[1 of 3 custodians] honestly deletes & refreshes, any 2 pre-erasure RAM snapshots remain statistically independent of the erased episode.
    ]
    v(4pt)
    bullet-item(accent: c-coral, lead: [3-of-3 Collusion / Out-of-Band Copies:])[
      If #strong[all 3 custodians] collude and snapshot RAM before wiping, offline reconstruction is possible — or use #strong[Zero-Custodian] RLWE mode for 0 committee collusion surface.
    ]
  })
)

#arrow-v(800pt, 399pt, 413pt, c-amber, sz: 6pt)
#arrow-v(800pt, 613pt, 627pt, c-coral, sz: 6pt)

// ===========================================================================
// COLUMN 3 (x: 1068..1560, w = 492pt): LAYER 3 — SINGLE-SERVER 0-COMMITTEE FHE
// ===========================================================================
#layer-hdr(
  1068pt,
  "LAYER 3",
  "Single-Server 0-Committee FHE",
  "0-COMMITTEE SOVEREIGN",
  [`C127^(7)` 30-bit Leveled RNS Matrix-FHE for non-interactive Private-LoRA & bilinear blocks.],
  accent: c-violet,
)

// L3 Stage 1 (y: 214..398pt, h = 184pt)
#card(
  x: 1068pt, y: 214pt, w: 492pt, h: 184pt,
  title: "C127^(7) 30-Bit Leveled RNS & Private-LoRA",
  tag: "NO CUSTODIAN QUORUM",
  accent: c-violet,
  pad-y: 9pt,
  crypto-body({
    bullet-item(accent: c-violet, lead: [Gaussian-Period Subring `C127^(7)` (`Z[zeta_127]^H`):])[
      Odd-conductor fixed subring (degree 18; avoids power-of-two cyclotomic factoring breaks) packing native `ct x ct` Gentry–Lee matrix products with hybrid key switching & Galois trace.
    ]
    v(4pt)
    bullet-item(accent: c-cyan, lead: [Non-Interactive Encrypted Private-LoRA:])[
      Runs encrypted creator finetunes (`X A B`) and multi-layer bilinear FHE blocks on a #strong[single untrusted GPU server] with zero interactive custodian rounds!
    ]
    v(4pt)
    bullet-item(accent: c-amber, lead: [30-Bit Leveled RNS + `ModDown` Rescaling:])[
      Compact 30-bit RNS primes run bit-identically on CPU and Vulkan GPU int8/int32 datapaths with leveled `ModDown` rescaling across matrix hops.
    ]
  })
)

// L3 Stage 2 (y: 414..612pt, h = 198pt)
#card(
  x: 1068pt, y: 414pt, w: 492pt, h: 198pt,
  title: "Exact CRT Decoding & IND-CPA^D Hardening",
  tag: "MODDOWN + TVD FLOOD",
  accent: c-emerald,
  bg: c-emerald-bg,
  pad-y: 9pt,
  crypto-body({
    bullet-item(accent: c-emerald, lead: [Exact Integer CRT Decoding (Zero CKKS Leak):])[
      Private-LoRA recovers the #strong[exact integer] `X A B` across CRT moduli with `>= 26 bits` of verified noise headroom — exposing zero raw approximate error `e` to observers.
    ]
    v(4pt)
    bullet-item(accent: c-violet, lead: [`IND-CPA^D`-Safe Rounding & TVD Flooding:])[
      Where approximate or threshold outputs must open externally, mechanized total-variation-distance (TVD) noise flooding + `ModDown` rounding suppress key-recovery linear relations.
    ]
    v(4pt)
    bullet-item(accent: c-cyan, lead: [Ephemeral Session Keys & `RowLedger` Caps:])[
      Mandatory per-session key rotation, hard per-key sample caps (`<= 2^25`), and pre-decrypt `settle_gemm_mod_p61` checks prevent adaptive oracle reuse.
    ]
  })
)

// L3 Stage 3 (y: 628..764pt, h = 136pt)
#card(
  x: 1068pt, y: 628pt, w: 492pt, h: 136pt,
  title: "Honest Trust Boundary — Single-Server FHE",
  tag: "0-COMMITTEE TRADE-OFF",
  accent: c-coral,
  bg: c-coral-bg,
  pad-y: 8pt,
  crypto-body({
    bullet-item(accent: c-emerald, lead: [Zero Collusion Surface:])[
      Client alone holds the `C127^(7)` secret key (`Standard128` `>= 225b` qu / `249b` cl for 30-bit LoRA) — #strong[zero committee trust] and zero custodian rounds.
    ]
    v(4pt)
    bullet-item(accent: c-coral, lead: [Honest Scope & Compute Envelope:])[
      Heavier per-layer compute than `Dark-PoUW` / `M31` LPN; best suited for non-interactive Private-LoRA & bilinear blocks while `Tr_Z`-packed Ozaki-II schedules mature.
    ]
  })
)

#arrow-v(1314pt, 399pt, 413pt, c-violet, sz: 6pt)
#arrow-v(1314pt, 613pt, 627pt, c-coral, sz: 6pt)

// ===========================================================================
// BOTTOM ROW (y: 778..948pt, h = 170pt):
//   LEFT: Ballpark Modeled Performance Strip (w = 984pt)
//   RIGHT: Client Privacy Hygiene Box (w = 516pt)
// ===========================================================================
#card(
  x: 40pt, y: 778pt, w: 984pt, h: 170pt,
  title: "Ballpark Modeled Performance Envelope",
  tag: "MODELED / BALLPARK — CONSTRUCTIONS ACTIVELY IMPROVING",
  accent: c-cyan,
  bg: c-lane,
  pad-y: 9pt,
  {
    grid(
      columns: (1.28fr, 1.04fr, 0.88fr),
      column-gutter: 10pt,
      box(width: 100%, height: 74pt, inset: (x: 10pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-cyan.transparentize(42%), {
        text(font: font-mono, size: 8.5pt, weight: "bold", fill: c-cyan-hi, "SINGLE-USER 27B CONFIDENTIAL INFERENCE")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [\~several tok/min → \~1–2 s/tok])
        v(2pt)
        text(size: 8.7pt, fill: c-dim, [Consumer GPUs today; climbing toward \~1–2 s/tok via single-plane `M31` `LPN-PoUW`.])
      }),
      box(width: 100%, height: 74pt, inset: (x: 10pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-violet.transparentize(42%), {
        text(font: font-mono, size: 8.5pt, weight: "bold", fill: c-violet-hi, "BATCHED NETWORK GPU THROUGHPUT")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [\~1.5×–7× of plaintext GEMM])
        v(2pt)
        text(size: 8.7pt, fill: c-dim, [Amortized across batched `PTQ1_0` + `M31` LPN / Compact-MLWE mining.])
      }),
      box(width: 100%, height: 74pt, inset: (x: 10pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-emerald.transparentize(42%), {
        text(font: font-mono, size: 8.5pt, weight: "bold", fill: c-emerald-hi, "END-TO-END REQUEST COST")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [\~pennies / request])
        v(2pt)
        text(size: 8.7pt, fill: c-dim, [GPU compute + 3-custodian MPC + optimistic Solana settle.])
      }),
    )
    v(7pt)
    box(
      width: 100%,
      inset: (x: 10pt, y: 5pt),
      radius: 5pt,
      fill: c-bg,
      stroke: 0.7pt + c-border-h,
      text(size: 9pt, fill: c-dim, [
        #strong[Security Profile Policy:] `Standard128` (`>= 149.5b` cl / `>= 134.8b` qu Core-SVP) is the #strong[default everywhere] · `Everyday80` (`>= 88.8b` cl / `>= 80.2b` qu) is strictly opt-in for ephemeral low-latency sessions · All figures are ballpark modeled ranges as constructions actively improve.
      ])
    )
  }
)

// Bottom-right Client Privacy Hygiene Box
#card(
  x: 1044pt, y: 778pt, w: 516pt, h: 170pt,
  title: "Client Privacy Hygiene (Browser & Edge)",
  tag: "PAD 128 / 256 / 512 B",
  accent: c-emerald,
  bg: c-lane,
  pad-y: 9pt,
  crypto-body({
    bullet-item(accent: c-cyan, lead: [Ephemeral Per-Prompt Keys:])[
      The CLI seals text with a fresh XChaCha20-Poly1305 key and nonce. Private response envelopes bind X25519 key agreement to the deployment and job.
    ]
    v(4pt)
    bullet-item(accent: c-emerald, lead: [Configurable Fixed-Bucket Padding:])[
      Pads inline browser envelopes (`128 / 256 / 512 B`) AND commits to fixed public prompt/output token buckets (`T_prompt`, `T_out`) to mask `<eos>` stop-token length.
    ]
    v(4pt)
    bullet-item(accent: c-coral, lead: [Honest Metadata Boundary:])[
      Encryption hides #strong[content], not unpadded byte/token lengths or wall-clock timing — enable fixed buckets for length-sensitive queries.
    ]
  })
)

#colophon(
  "dreggference · Poster 03/03: Off-Chain Cryptography That Makes It Real (No Hardware TEEs) · Source: posters/03-offchain-crypto.typ",
  "Dual-Licensed Apache-2.0 / MIT · hfhss + dsig-v2 + dreggference · Modeled Ranges Actively Improving"
)
