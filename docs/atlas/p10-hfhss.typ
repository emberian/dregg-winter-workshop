#import "style.typ": *

#let status(s, c) = box(fill: c, inset: (x: 6pt, y: 3pt), radius: 3pt, text(fill: white, size: 11.5pt, weight: "bold", s))
#let colh(name, sub, st, c, dash: false) = box(width: 100%, height: 92pt, fill: tint(c, a: 85%), stroke: (paint: c, thickness: 2pt, dash: if dash { "dashed" } else { none }), radius: 4pt, inset: 8pt,
  stack(spacing: 5pt, text(size: 17pt, weight: "bold", fill: c.darken(20%), name), text(size: 12pt, fill: muted, sub), st))
#let rowh(s) = align(right + horizon, text(size: 13pt, weight: "bold", fill: muted, upper(s)))
#let cell(body, hl: none) = box(width: 100%, height: 100%, fill: if hl == none { white } else { tint(hl, a: 90%) }, stroke: 0.8pt + faint, radius: 3pt, inset: 8pt,
  text(size: 13.5pt, body))

#let p10 = [
  #header(10, "The confidential-compute family (hfhss)", "What each construction hides, from whom, under which assumption, at what cost; and whether dreggference-node actually uses it.")
  #grid(columns: (95pt, 1fr, 1fr, 1fr, 1fr, 1fr), rows: (96pt, 88pt, 92pt, 110pt, 96pt, 100pt), column-gutter: 6pt, row-gutter: 6pt,
    [],
    colh("StreamReinsPIRe", "zero custodian, RLWE", status("serving path", c-ok), c-hf),
    colh("3-custodian threshold", "Matrix-LWE + MPC decrypt", status("standalone binaries", c-warn), c-hf, dash: true),
    colh("Malicious 3PC", [`dark-3pc-core`], status("bins; node: tests only", c-warn), c-hf, dash: true),
    colh("Single-server FHE", "C127⁽⁷⁾ RNS-CKKS", status("restored 12-08; no node caller", c-warn), c-hf, dash: true),
    colh("LPN-PoUW", "exact M31 masking", status("dark-pouw + C++ kernels", c-warn), c-hf, dash: true),

    rowh("hides"),
    cell[activations X and X·W from the worker. Weights are public.],
    cell[plaintext and shares from the miner and owner. Custodians learn the released plaintext.],
    cell[activations and weights; lost if 2 of 3 collude],
    cell[inputs and activations from one server; outputs flooded (constant-time) or grid-rounded],
    cell[activations, masked mod M31, from the GPU miner],

    rowh("trusts"),
    cell(hl: c-ok)[RLWE only. No custodians, no committee.],
    cell[≤ 1 of 3 custodians corrupt; security with abort; no UC proof; custom unreviewed handshake],
    cell[honest majority: ≤ 1 of 3 corrupt],
    cell[one server, 0 custodians and 0 online RTT after keys; GEMM/tensor stages get a 4-probe ring-Freivalds pre-check (miss ≤ 2⁻¹¹²) before decrypt, key switching unchecked],
    cell[custodian pair keys; the reference verifier host sees Y and the probes],

    rowh("params"),
    cell[q = 2⁵⁸ − 9·2²⁸ + 1, n = 2,048 (E80) / 4,096 (S128); error CBD η = 512 / 256; secret CBD 8; epoch-rotated CRS from `--cluster-genesis` + `--crs-epoch` (epoch 0 is the legacy shared A)],
    cell[Q5 = 251·241·239·233·229 ≈ 2³⁹·⁴⁹, d\_LWE = 2,560; 64 MiB frame cap],
    cell[P61 = 2⁶¹ − 2⁵⁴ + 1; Ext2 MACs; `TcpMesh`: mutually authenticated hybrid ML-KEM-768 + X25519 key establishment, ChaCha20-Poly1305 traffic, pinned Ed25519 + ML-DSA-44 seats],
    cell[`C_127^(7)` RNS-CKKS; N = 18n; ≤ 11 30-bit primes at n = 1,024 (`Standard128Compact`), ≤ 21 at n = 2,048 (`Standard128Deep`); 4-layer `partial_uplift`; wrap strip P₁₂ (K = 12)],
    cell[M31 = 2³¹ − 1; 4 probes; `X_ABS_MAX` = 128; profiles n₁ = 256 / 512],

    rowh("security"),
    cell(hl: c-bad)[E80 (code default): *84.2* q / 96.3 c bits. S128: 212.7 q. Sketch 2⁻¹¹⁶.],
    cell[Q5, D = 2,560: ≥ 164.8 q / 186.0 c (doc). Beaver sacrifice ≤ 2⁻¹²¹·⁹⁷],
    cell[MAC < 2⁻¹²¹·⁹⁷ per plane; truncation 70-bit statistical; nonlinear masks 40-bit],
    cell(hl: c-ok)[130.8 q (n = 1,024) / 139.8 q (n = 2,048); 13-prime chain refused outside tests],
    cell[dual 130 c; Prange 155.6 / 151.9; false accept M31⁻⁴ < 2⁻¹²³],

    rowh("cost"),
    cell[0 B server hints; online 6.5 / 8.5 ms; verify 0.05 ms / row; Galois key 116 / 232 KiB per row],
    cell[21.6 s for 8 rows of 5,120 × 17,408 on loopback],
    cell[109-179 rounds / layer; 3.19 GB online and 64.8 s for 27B layer 0],
    cell[0.69-1.51 ms / token over 9,216 tokens (historical runs); constant-time B-spline joint flooding before output],
    cell[(README) 99.8 ms, 9.92×; hints 3.72 / 7.44 / 14.88 GiB],
  )
  #v(14pt)
  #grid(columns: (1fr, 1fr), column-gutter: 12pt,
    box(width: 100%, stroke: 2pt + c-hf, radius: 5pt, inset: 10pt, fill: white)[
      #text(size: 16pt, weight: "bold", fill: c-hf)[DPWT PoUW checkpoint spine] #h(6pt) #status("wired via panzk-spined", c-ok)
      #v(4pt)
      #text(size: 12.5pt)[`dark-pouw/src/chain.rs`: TurboSHAKE256 block templates, ASERT cumulative-work fork choice, `BondedWorkerSet`, `BurnGovernor`, and DPWT checkpoints signed Ed448 + ML-DSA-44. `panzk-zkvm` `layerless_spine.rs` verifies checkpoint blocks; `panzk-spined` applies them. The deleted `bounty_pool.rs` escrow/EIP-1559 experiment is gone rather than documented as a live rail.]],
    box(width: 100%, stroke: (paint: c-warn, thickness: 2pt, dash: "dashed"), radius: 5pt, inset: 10pt, fill: white)[
      #text(size: 16pt, weight: "bold", fill: c-warn)[Node → spine settlement] #h(6pt) #status("library seam", c-warn)
      #v(4pt)
      #text(size: 12.5pt)[`dreggference-node/src/settlement.rs` defines `SpinedSettlementBackend`, an RPC client to `panzk-spined`. It remains an optional library seam unless a serving configuration selects it; LPN mining outside `dark-pouw` appears only under `#[cfg(test)]`.]],
  )
  #footer("hfhss/crates/dark-pouw/src (stream_reinspire.rs:88-142, threshold_decrypt.rs, compact_mlwe.rs, lpn_mask.rs, chain.rs, single_server_fhe.rs, partial_uplift.rs, c127_bootstrap.rs); dark-3pc-core mpc/ring.rs; hfhss/README.md, docs/SECURITY_MODEL.md, SINGLE_SERVER_FHE.md. Single-server FHE modules restored from 1399fed7^ on 12-08.")
]
