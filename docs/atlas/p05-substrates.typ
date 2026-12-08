#import "style.typ": *

#let colh(name, sub, tag, c, dash: none) = box(width: 100%, height: 84pt, fill: tint(c, a: 86%), stroke: (paint: c, thickness: 2pt, dash: dash), radius: 4pt, inset: 9pt,
  stack(spacing: 6pt, text(size: 17pt, weight: "bold", fill: c.darken(22%), name), text(size: 12pt, fill: muted, sub), tag))
#let rowh(s) = align(right + horizon, text(size: 12pt, weight: "bold", fill: muted, tracking: 0.4pt, upper(s)))
#let cell(body, hl: none) = box(width: 100%, height: 100%, fill: if hl == none { white } else { tint(hl, a: 91%) }, stroke: 0.8pt + faint, radius: 3pt, inset: 8pt, text(size: 13pt, body))
#let car(l, how) = {
  let (c, s) = if how == "s" { (c-ok, "on the server") } else if how == "o" { (c-warn, "owner round trip") } else { (c-bad, "unsupported") }
  (text(size: 12.5pt, weight: "bold", l), box(fill: tint(c, a: 84%), radius: 3pt, inset: (x: 5pt, y: 2.5pt), text(size: 11.5pt, fill: c.darken(20%), weight: "bold", s)))
}
#let carries(a, b, c, note: none) = cell(stack(spacing: 6pt,
  grid(columns: (88pt, 1fr), row-gutter: 5pt, ..car("linear", a), ..car("degree ≤ 2", b), ..car("exact", c)),
  ..if note != none { (text(size: 11.5pt, fill: muted, note),) } else { () }))

#let p05 = [
  #header(5, "Confidential compute: no substrate dominates", [A `Locus` says who can read a sealed region; the substrate says what a server can compute on it alone. What it cannot becomes a `suspend` / `resume` cut back to the owner.], part: "II · Confidential compute")
  #grid(columns: (86pt, 1fr, 1fr, 1fr, 1fr, 1fr), rows: (84pt, 62pt, 88pt, 76pt, 104pt, 112pt, 84pt), column-gutter: 6pt, row-gutter: 6pt,
    [],
    colh("StreamReinsPIRe", "zero custodians · RLWE · 1 RTT per linear block", [#live #h(3pt) #text(size: 11.5pt, fill: muted)[the serving path]], c-hf),
    colh([C₁₂₇⁽⁷⁾ Matrix-FHE], "single / half server · 30-bit RNS-CKKS", [#landed #h(3pt) #text(size: 11.5pt, fill: muted)[restored and elevated 12-08]], c-hf),
    colh("Malicious 3PC", [`dark-3pc-core` + `dark-nonlin`], [#landed #h(3pt) #text(size: 11.5pt, fill: muted)[binaries; node: tests only]], c-kg),
    colh("Zero-custodian PoUW", [`zero_custodian_pouw` · Wasm / RLWE], [#landed #h(3pt) #text(size: 11.5pt, fill: muted)[the shipped browser path]], c-hf),
    colh("Threshold and LPN-PoUW", "3 custodians · exact M31 masking", [#landed #h(3pt) #text(size: 11.5pt, fill: muted)[standalone binaries, C++ kernels]], c-misc, dash: "dashed"),

    rowh("locus · trust"),
    cell(hl: c-ok)[`fhe owner`. RLWE only: no custodians, no committee, 0 B of server hints.],
    cell(hl: c-ok)[`fhe owner`. One untrusted server, 0 custodians, 0 online round trips once keys are up.],
    cell[`mpc 2 [a, b, c]`. At most 1 of 3 corrupt, security with abort; lost if 2 collude.],
    cell[`fhe owner`. One client, one untrusted miner, no committee, no client-side hint.],
    cell[Threshold: ≤ 1 of 3 custodians corrupt. LPN: custodian pair keys; the verifier host sees Y.],

    rowh("the server alone carries"),
    carries("s", "o", "o", note: [`cutsNeeded` = the number of nonlinear blocks]),
    carries("s", "s", "x", note: [as many polynomial blocks as it has levels]),
    carries("s", "s", "s", note: [no cut, ever; 109–179 rounds per layer]),
    carries("s", "o", "o", note: [one slotwise matrix product; no key switching]),
    carries("s", "o", "o", note: [nonlinearities by threshold decrypt or the owner]),

    rowh("hides"),
    cell[activations X and X·W from the worker. Weights are public (`w_mat_root` pins them).],
    cell[inputs, activations, and with `c127_ctct_lora` a ciphertext adapter; outputs are flooded before release.],
    cell[activations and weights, from any one custodian.],
    cell[the client's ephemeral secret S and activation X; the hint H = A·W is public.],
    cell[plaintext and shares from miner and owner; custodians learn the released plaintext.],

    rowh("checked before decrypt"),
    cell[2 private sketch probes per response, miss ≤ 2⁻¹¹⁶, reading no secret; one failure retires the sketch entry. `SketchBank`: HMAC keyfile or PIR fetch.],
    cell[`verify_before_indcpad_decrypt`: exact shape, canonical residues, 4-probe ring-Freivalds on GEMM stages (< 2⁻¹¹²); tensor stages recomputed. Key switching stays unchecked.],
    cell[Ext2 SPDZ MACs abort before any corrupted wire opens (< 2⁻¹²¹·⁹⁷ per plane).],
    cell[the mask relation does not involve X: it is evaluated and settled by the Q5-lift check before the query exists.],
    cell[Beaver sacrifice ≤ 2⁻¹²¹·⁹⁷; LPN false accept < 2⁻¹²³ over 4 probes.],

    rowh("parameters · floor"),
    cell(hl: c-warn)[q = 2⁵⁸ − 9·2²⁸ + 1. Everyday80 (n = 2,048, the code default): *84.2 q*. Standard128 (n = 4,096): 212.7 q. CRS rotates per `--crs-epoch`, bound to the cluster genesis.],
    cell(hl: c-ok)[`Standard128Compact` n = 1,024, ≤ 11 primes: *130.8 q*. `Standard128Deep` n = 2,048, ≤ 21 primes: *139.8 q*. Sparse ingress pinned at (n, h) = (2,048, 264): *128.2 q*. Anything below is refused outside tests.],
    cell[P61 = 2⁶¹ − 2⁵⁴ + 1 with Ext2 MACs. `TcpMesh`: hybrid ML-KEM-768 + X25519, ChaCha20-Poly1305, seats pinned by Ed25519 + ML-DSA-44; a roster with a shared operator or key is refused.],
    cell[Q5 = 251·241·239·233·229 ≈ 2³⁹·⁴⁹; each scalar of S is a constant polynomial of R_q, so no automorphism is needed. Rate: one ring element per gadget digit.],
    cell[Q5, d = 2,560: ≥ 164.8 q (doc). LPN over M31: dual 130 c, Prange 155.6.],

    rowh("cost regime"),
    cell[fastest single sequence: online 6.5 / 8.5 ms per projection, verify 0.05 ms per row, one 116 / 232 KiB Galois key per row.],
    cell[batched throughput: 0.69–1.51 ms per token over 9,216 packed tokens (CPU, historical runs); single-token latency equals batch latency.],
    cell[full depth with no client work: 3.19 GB online and 64.8 s for 27B layer 0.],
    cell[runs in a browser tab; pads precompute ahead of the query, so encryption is one vector add.],
    cell[threshold: 21.6 s for 8 rows of 5,120 × 17,408. LPN: 99.8 ms, 9.92× (README).],
  )
  #v(10pt)
  #grid(columns: (1fr, 1fr), column-gutter: 12pt,
    panel([`tooth_no_substrate_dominates`], c-vat, tag: live, ht: 136pt,
      text(size: 13.3pt)[For the program `[linear, polynomial 2, exact]`: single-server FHE with 8 levels *does not support it* (it supports the first two blocks, and with 0 levels not even those); StreamReinsPIRe runs it with *2 cuts* back to the owner; the committee runs it with *0 cuts* and is readable at 2 of 3. The two FHE substrates share a locus; the committee's differs. Each substrate is the best at something the others cannot do.]),
    panel("What is still moving", c-warn, tag: flight, ht: 136pt,
      text(size: 13.3pt)[Server-side `EvalMod` refresh and a whole `[GDN, RMSNorm, GDN]` block on the GPU (page 6); 3PC round batching with vector openings; a node caller for C₁₂₇ and 3PC (today only StreamReinsPIRe is served by `dreggference-node`). The spec does not yet encode which substrates hide weights or adapters, and the ideal `fheGraded` grade is static.]))
  #footer("panzk/lean/PanZk/Bushel/RefinementContract.lean section 5; hfhss/docs/SINGLE_SERVER_FHE.md section 4, SECURITY_MODEL.md; dark-pouw stream_reinspire.rs, single_server_fhe.rs, partial_uplift.rs, zero_custodian_pouw.rs, threshold_decrypt.rs, lpn_mask.rs; dark-3pc-core net/tcp.rs, mpc/ring.rs; dreggference-node dsketch.rs.")
]
