#import "style.typ": *

// (label, quantum bits or none, classical bits or none, colour, note, derived?)
#let rows = (
  ("Ed448 identity + receipts", 0, 224, c-id, "Shor; derived", true),
  ("WHIR, Everyday80", 80, 104, c-dsig, "QROM at 2⁴⁰ queries", false),
  ("VOLE-itH, Everyday80", 80, 128, c-pz, "QROM at 2⁴⁰ queries", false),
  ("aikwua telemetry, E80", 80, 104, c-misc, "", false),
  ("Compact-MLWE E80 rows (doc)", 80.5, 90.2, c-hf, "SECURITY_MODEL only", false),
  ("On-chain verifier (SolanaKeccakSlab)", 81.29, 109.99, c-dsig, "", false),
  ("StreamReinsPIRe Everyday80 · default", 84.2, 96.3, c-hf, "hybrid; floor 83", false),
  ("Ring71 lattice PCS, E80", 86.1, 97.8, c-dsig, "", false),
  ("BinPcs ZK Ligero, E80 · default", 91, 179, c-dsig, "QROM at 2⁴⁰", false),
  ("WHIR, Standard128", 128, 200, c-dsig, "QROM at 2⁶⁴", false),
  ("BinPcs ZK Ligero, S128", 128.1, none, c-dsig, "", false),
  ("Ring71 lattice PCS, S128", 128.2, 145.7, c-dsig, "", false),
  ("onion stamps (Standard128)", 128, none, c-net, "", false),
  ("PayWord (Keccak-256 preimage)", 128, 256, c-id, "derived", true),
  ("C127 sparse ingress, (n, h) = (2,048, 264)", 128.2, none, c-hf, "dual hybrid; pinned floor", false),
  ("C127 FHE Standard128Compact, n = 1,024", 130.8, none, c-hf, "≤ 11 primes", false),
  ("LPN-PoUW (dual attack)", none, 130, c-hf, "Prange 155.6", false),
  ("C127 FHE Standard128Deep, n = 2,048", 139.8, none, c-hf, "≤ 21 primes", false),
  ("Compact-MLWE Q5, D = 2,560 (doc)", 164.8, 186.0, c-hf, "", false),
  ("StreamReinsPIRe Standard128", 212.7, 242.3, c-hf, "", false),
)
#let S = 2.25pt  // per bit
#let LW = 330pt
#let bar-row(r) = {
  let (name, q, c, col, note, derived) = r
  let weak = q != none and q < 90
  box(width: 100%, height: 35.4pt, {
    place(left + horizon, box(width: LW - 10pt, align(right, text(size: 14pt, weight: if weak { "bold" } else { "regular" }, fill: if weak { c-bad } else { ink }, name))))
    if c != none { place(left + horizon, dx: LW, box(width: c * S, height: 25pt, stroke: (paint: col, thickness: 1.4pt, dash: if derived { "dashed" } else { none }), fill: tint(col, a: 88%), radius: 2pt)) }
    if q != none and q > 0 { place(left + horizon, dx: LW, box(width: q * S, height: 13pt, fill: if derived { col.lighten(40%) } else { col }, radius: 2pt)) }
    let tip = calc.max(if q == none { 0 } else { q }, if c == none { 0 } else { c })
    place(left + horizon, dx: LW + tip * S + 6pt, text(size: 13pt)[
      #if q != none [#text(weight: "bold")[#q q]] #if q != none and c != none [ \/ ] #if c != none [#c c] #text(fill: muted)[#h(4pt) #note]])
  })
}

#let errs = (
  ("ErasureReceipt (B61Ext5)", 304), ("qsag SoftSpokenOT", 241), ("VOLE-itH E80, per round", 169), ("WHIR E80, ε_RBR", 168),
  ("Ring71 S128, per round", 131.69), ("VOLE-itH Classical, per round", 127), ("LPN-PoUW false accept", 123),
  ("3PC Ext2 MAC / Beaver", 121.97), ("vDPF splines", 120.9), ("StreamReinsPIRe sketch, τ = 2", 116),
  ("dragons-breath engine", 116), ("C127 GEMM Freivalds, 4 probes", 112), ("rns_trunc privacy (stat.)", 70), ("Shamir truncation open", 67),
  ("dark-nonlin masks (stat.)", 40), ("qsag triple combine (stat.)", 40),
)
#let E = 0.55pt
#let sup(x) = str(x).clusters().map(ch => ("0": "⁰", "1": "¹", "2": "²", "3": "³", "4": "⁴", "5": "⁵", "6": "⁶", "7": "⁷", "8": "⁸", "9": "⁹", ".": "·").at(ch, default: ch)).join()
#let err-row(e) = {
  let (name, b) = e
  let weak = b < 80
  box(width: 100%, height: 40pt, {
    place(left + horizon, box(width: 190pt, align(right, text(size: 13pt, fill: if weak { c-bad } else { ink }, weight: if weak { "bold" } else { "regular" }, name))))
    place(left + horizon, dx: 198pt, box(width: b * E, height: 13pt, fill: if weak { c-bad.lighten(30%) } else { muted.lighten(40%) }, radius: 2pt))
    place(left + horizon, dx: 203pt + b * E, text(size: 13pt)[2⁻#sup(b)])
  })
}

#let p16 = [
  #header(16, "Security levels side by side", [Stated bits per component (thin dark bar: quantum; wide light bar: classical) and stated errors. Red marks a lighter tier: under 90 quantum bits, or under 80 bits of error.], part: "V · Proof and assurance")
  #grid(columns: (1040pt, 1fr), column-gutter: 20pt,
    box(width: 100%, {
      // gridlines
      for b in (64, 80, 128, 192, 256) {
        place(top + left, dx: LW + b * S, dy: 0pt, line(length: 35.4pt * rows.len() + 26pt, angle: 90deg, stroke: (paint: if b == 128 or b == 80 { c-warn } else { faint }, thickness: 1pt, dash: "dashed")))
        place(top + left, dx: LW + b * S - 12pt, dy: 35.4pt * rows.len() + 28pt, text(size: 12pt, fill: muted, str(b)))
      }
      stack(spacing: 0pt, ..rows.map(bar-row))
      v(18pt)
    }),
    box(width: 100%, stroke: 1pt + faint, radius: 5pt, inset: 10pt, fill: white, stack(spacing: 4pt,
      text(size: 16pt, weight: "bold")[Soundness and statistical errors],
      text(size: 12pt, fill: muted)[−log₂ of the stated error, 2⁻ᵇ],
      v(4pt),
      ..errs.map(err-row))),
  )
  #place(bottom + left, dy: -26pt, box(width: 1040pt, stroke: 1.5pt + c-warn, radius: 4pt, inset: 8pt, fill: white, text(size: 12.5pt)[
    #text(weight: "bold", fill: c-warn)[Tiers are explicit.] `Everyday80` is the serving default of StreamReinsPIRe in code; `Standard128` is a separate parameter set, and a proof, sketch, CRS epoch or lattice estimate holds only under its declared tier. ML-DSA-44 (category 2) and ML-KEM-768 (category 3) carry no bit constant in code; hybrid transports are not one bar. The tree has no ML-KEM-1024 or ML-DSA-87 yet: a CNSA 2.0 profile, and moving zkTLS off classical P-256, are #flight. Dashed bars are derived rather than stated in code.]))
  #footer("stream_reinspire.rs:102-131; dsig-whir params.rs:7-46; dsig-lattice-pcs ring71.rs:1104-1111; dsig-binfield zk_ligero.rs:11-15; dsig-solana-wire pcs.rs:5-22; panzk-voleith lib.rs:121-133; dregg-onion stamps.rs:105; lpn_mask.rs:86-90; hfhss SECURITY_MODEL.md, SINGLE_SERVER_FHE.md, single_server_fhe.rs PqSecurityClass; qsag-core preprocessing; aikwua README.")
]
